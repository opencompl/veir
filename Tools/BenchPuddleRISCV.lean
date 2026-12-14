module
import all BenchOriginal
import Veir.Input
import Veir.Printer
import Veir.PatternRewriter.Puddle.Execution.Rewrite
import Veir.PatternRewriter.Puddle.Execution.Optimized
import Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode
import all Veir.Passes.RISCVCombines.Combine
open Veir Veir.Puddle Puddle.Scoped

/-! Native full rewrites with prepared rules. See Tools/benchmark-puddle-riscv
for the temporary pre-migration module, corpus selection and statistics. -/

private def body (op : OperationPtr) (ctx : IRContext OpCode) : OperationPtr :=
  (((op.getRegion! ctx 0).getFirstBlock! ctx).get!.getFirstOp! ctx).get!

abbrev Entry := RewritePattern OpCode
abbrev Runners := List (String × Entry)

-- Materialize compiled data before selecting .run. Mapping a function
-- returning Entry directly can defer compilation until each application.
private def greedy (ps : Array (Puddle.CompiledPattern OpCode)) : Puddle.CompiledPattern OpCode :=
  Puddle.CompiledPattern.greedy ps

@[noinline] private def scopedGroup (g : List PatternDef) : Puddle.CompiledPattern OpCode :=
  match g with
  | [p] => p.compile
  | _ => greedy (g.toArray.map PatternDef.compile)

private def sequential := greedy (RISCV.combinePatterns.map scopedGroup)
private def optimized := Optimized.compile RISCV.combineRules
private def tree := Many.compileMany RISCV.combineRules {strategy := .tree, minRows := 5}
private def bytecode := Bytecode.compile RISCV.combineRules {stage := .fused, precompileCreation := true}

/-- Keep the same nested greedy groups as the pre-migration pass. -/
private def allRules : Runners := [
  ("original", (greedy RISCV.Original.combinePatterns).run),
  ("scoped", sequential.run),
  ("dag", RISCV.combineIndex.run),
  ("optimized", optimized.run)]

abbrev PassFn := WfIRContext OpCode → OperationPtr → Option (WfIRContext OpCode)

-- Use the native entry points so each backend benefits from its usual
-- specialization of the worklist driver, including the deployed combine pass.
private def passes : List (String × PassFn) := [
  ("original", RISCV.Original.Combine.run),
  ("scoped", fun ctx op => RewritePattern.applyInContext sequential.run ctx op),
  ("dag", RISCV.Combine.run),
  ("optimized", fun ctx op => optimized.applyInContext ctx op),
  ("tree", fun ctx op => tree.applyInContext ctx op),
  ("bytecode", fun ctx op => bytecode.applyInContext ctx op)]

private def parse (bytes : ByteArray) : IO (WfIRContext OpCode × OperationPtr) := do
  let .ok (ctx, root, _) := Input.parseSourceString bytes | throw (IO.userError "parse failed")
  return (ctx, root)

private def render (ctx : WfIRContext OpCode) (root : OperationPtr) : IO String := do
  let (s, _) ← IO.FS.withIsolatedStreams do
    Printer.printModule ctx.raw root {printGenericOpForm := true}
  return s

-- Every root starts with the same immutable IR. Count hits to make success
-- observable and check the entire printed result once outside the timer.
@[noinline] private def batch (pat : Entry) (rw : PatternRewriter OpCode) (op : OperationPtr)
    (h : op.InBounds rw.ctx.raw) (hit : Bool) (count : Nat) : IO Nat := do
  let mut hits := 0
  let start ← IO.monoNanosNow
  for _ in [:count] do
    let some out := pat rw op h | throw (IO.userError "failed rewrite")
    if out.hasDoneAction then hits := hits + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless hits == (if hit then count else 0) do throw (IO.userError "wrong hit count")
  return elapsed

private def micro (name file : String) (offset : Nat) (hit : Bool)
    (old : Puddle.CompiledPattern OpCode) (ps : List PatternDef) : IO (Nat → IO Unit) := do
  let [p] := ps | throw (IO.userError "expected a singleton group")
  let (ctx, root) ← parse (← IO.FS.readBinFile s!"Test/Passes/RISCVCombines/{file}.mlir")
  let first := body (body root ctx.raw) ctx.raw
  let op := Nat.repeat (fun x : OperationPtr => (x.getNextOp! ctx.raw).get!) offset first
  let rw : PatternRewriter OpCode := ⟨ctx, false, default⟩
  let isolated : Runners := [("original", old.run), ("scoped", p.compile.run),
    ("dag", (Many.compileMany ps RISCV.combineConfig).run), ("optimized", (Optimized.compile ps).run)]
  if h : op.InBounds rw.ctx.raw then
    let some ref := old.run rw op h | throw (IO.userError name)
    let expected ← render ref.ctx root
    let modes := [("isolated", isolated), ("all", allRules)]
    for (mode, runners) in modes do
      for (label, pat) in runners do
        let some out := pat rw op h | throw (IO.userError name)
        unless out.hasDoneAction == hit && (← render out.ctx root) == expected do
          throw (IO.userError s!"different result for {name} {mode} {label}")
    let count := if hit then 3000 else 6000
    return fun i => do
      for (mode, runners) in (if (i / 2) % 2 == 0 then modes else modes.reverse) do
        for (label, pat) in (if i % 2 == 0 then runners else runners.reverse) do
          let ns ← batch pat rw op h hit count
          if i > 0 then IO.println s!"{mode} {name} {label} {ns} {count}"
  else throw (IO.userError name)

-- Fresh parse per pass, with exclusive ownership of the IR. Exclude parsing,
-- output validation, rule preparation and the final context's destruction.
@[noinline] private def runPass (pat : PassFn) (bytes : ByteArray) (check : Bool) :
    IO (Nat × String) := do
  let (ctx, root) ← parse bytes
  let start ← IO.monoNanosNow
  let some out := pat ctx root | throw (IO.userError "failed pass")
  let elapsed := (← IO.monoNanosNow) - start
  if check then return (elapsed, ← render out root)
  return (elapsed, "")

private def corpus (rounds : Nat) (name : String) (paths : List String) : IO Unit := do
  let inputs ← paths.mapM fun (path : String) => do return (path, ← IO.FS.readBinFile path)
  let runners := passes
  for (path, bytes) in inputs do
    let mut expected := none
    for (label, pat) in runners do
      let (_, ir) ← runPass pat bytes true
      if let some prev := expected then
        unless prev == ir do throw (IO.userError s!"different output for {path} {label}")
      else expected := some ir
  for i in [:rounds + 1] do
    for (label, pat) in (if i % 2 == 0 then runners else runners.reverse) do
      let mut ns := 0
      for (_, bytes) in inputs do
        ns := ns + (← runPass pat bytes false).1
      if i > 0 then IO.println s!"macro {name} {label} {ns} 1"

open RISCV in
public def main (args : List String) : IO Unit := do
  unless combinePatterns.size == Original.combinePatterns.size && combineRules.length == 193 do
    throw (IO.userError "update the benchmark for the changed rule set")
  let n :: mode :: paths := args | throw (IO.userError "expected rounds and mode")
  let rounds := n.toNat!
  if mode != "micro" then
    corpus rounds mode paths
    return
  -- Interleave cases so frequency changes on the host affect all cases.
  let cases ← List.mapM id [
    micro "addi" "add_li_to_addi" 1 true Original.add_li_to_addi add_li_to_addi,
    micro "packLow" "packh_low_bytes" 3 true Original.packh_low_bytes packh_low_bytes,
    micro "packHigh" "packh_high_bytes" 4 true Original.packh_high_bytes packh_high_bytes,
    micro "zextw" "zextw_zextw" 1 true Original.zextw_zextw zextw_zextw,
    micro "sextwLw" "sextw_on_sign_extended" 5 true Original.sextw_lw sextw_lw,
    micro "liZero" "li_zero_to_x0" 0 true Original.li_zero_to_x0 li_zero_to_x0,
    micro "addiMiss" "add_li_to_addi" 5 false Original.add_li_to_addi add_li_to_addi,
    micro "packMiss" "packh_high_bytes" 9 false Original.packh_high_bytes packh_high_bytes,
    micro "opcodeMiss" "packh_high_bytes" 0 false Original.packh_high_bytes packh_high_bytes]
  for i in [:rounds + 1] do
    for test in cases do test i
