import UnitTest.Puddle.Execution.Direct

open Veir Veir.Puddle Veir.Puddle.Scoped ScopedExecutionTest
open ScopedInputs (packSample highSample)

/-- Time the compiled rewrite, including creating operations, rewiring and erasing.
Each run starts from the same immutable input. Exclude parsing and compilation. -/
@[noinline] def timeRule (label : String) (pattern : CompiledPattern OpCode)
    (ctx : WfIRContext OpCode) (ops : Array OperationPtr) (count : Nat) (expected : Option Nat := none) : IO Unit := do
  let rw : PatternRewriter OpCode := { ctx, hasDoneAction := false, worklist := .empty }
  let mut hits := 0
  let start ← IO.monoNanosNow
  for i in [:count] do
    let op := ops[i % ops.size]!
    if h : op.InBounds ctx.raw then
      let some after := pattern.run rw op h | throw (IO.userError "rewrite failed")
      if after.hasDoneAction then hits := hits + 1
    else throw (IO.userError "invalid operation")
  let stop ← IO.monoNanosNow
  if let some n := expected then
    unless n == hits do throw (IO.userError s!"{label} expected {n} hits, got {hits}")
  IO.println s!"{label} {hits}/{count} hits, {(stop - start) / count} ns/op"

/-- Force fresh preparation each iteration. Get the input through an opaque function
to prevent loop hoisting and retain the last closure to keep the work observable. -/
@[noinline, nospecialize] def timeCompile {α : Type u} (label : String)
    (compile : α → CompiledPattern OpCode) (input : Nat → α) (count : Nat := 3000) : IO Unit := do
  let output ← IO.mkRef (compile (input 0))
  let start ← IO.monoNanosNow
  for i in [:count] do
    output.set (compile (input i))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{label} {count} preparations, {elapsed / count} ns/op"

def sample := r#""builtin.module"() ({
  %x = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %zero = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
  %a = "riscv.add"(%x, %zero) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %b = "riscv.add"(%a, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %s = "riscv.srli"(%x) <{value = 63 : i64}> : (!riscv.reg) -> !riscv.reg
  %m = "riscv.andi"(%s) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %u = "riscv.zextw"(%x) : (!riscv.reg) -> !riscv.reg
  %v = "riscv.zextw"(%u) : (!riscv.reg) -> !riscv.reg
  "test.test"(%a, %b, %m, %v) : (!riscv.reg, !riscv.reg, !riscv.reg, !riscv.reg) -> ()
}) : () -> ()"#

def compare (name input : String) (offset : Nat)
    (p : PatternDef) (late : Option Nat := none) : IO Unit := do
  let some (ctx, mod, _) := (Input.parseSourceString input.toUTF8).toOption
    | throw (IO.userError "parse failed")
  let first := mod.body! ctx.raw
  let nth := fun (i : Nat) => Nat.repeat (fun op : OperationPtr => op.next! ctx.raw) i first
  let compiled := p.compile
  timeCompile s!"{name}/prepare" PatternDef.compile (fun _ => p)
  let scenarios := [("hit", nth offset, 30000), ("opcode", first, 0)] ++
    late.toList.map (fun i => ("late", nth i, 0))
  for (kind, op, hits) in scenarios do
    timeRule s!"{name}/{kind}" compiled ctx #[op] 30000 (some hits)
  let mixed := #[nth offset, (late.map nth).getD first, first, first]
  timeRule s!"{name}/mixed" compiled ctx mixed 30000 (some 7500)

def run : IO Unit := do
  compare "addZero" sample 2 ScopedFrontends.Do.addZero (some 3)
  compare "addi" sample 3 ScopedFrontends.Do.addi (some 2)
  compare "mask" sample 5 ScopedFrontends.Do.mask
  compare "extend" sample 7 ScopedFrontends.Do.extend (some 6)
  compare "packLow" packSample 4 packLow
  compare "packHigh" highSample 5 packHigh

namespace Dag
open Veir.Puddle.Frontend

/-- Both branches use the previous result and the original leaf. Only
the final SSA value escapes, regardless of the number of diamonds. -/
def diamonds (leaf : Value) : Nat → Value → MatchM Value
  | 0, x => pure x
  | n + 1, x => do
    let a ← operation (.riscv .add) [x, leaf] [← typeOf RegisterType]
    let b ← operation (.riscv .xor) [x, leaf] [← typeOf RegisterType]
    let y ← operation (.riscv .or) [a.res 0, b.res 0] [← typeOf RegisterType]
    diamonds leaf n (y.res 0)

def graph (n : Nat) : MatchM Value := do
  let leaf ← operation (.riscv .li) [] [← typeOf RegisterType] (fun p => p.value == 42)
  diamonds (leaf.res 0) n (leaf.res 0)

def rule (n : Nat) (helper : Bool) : Option PatternDef := do
  let q := graph n
  let body ← if helper then do
    let some m := buildMatcher (do return (← q, Var.unit)) | none
    pure (useMatcher m)
  else pure q
  reify do
    let v ← body
    let user := root (.test .test) [v] []
    rewriteRoot user do
      let _ ← createOp (.test .test) [v] [] user.properties
      replace []

def input (n immediate : Nat) : String := Id.run do
  let mut s := "\"builtin.module\"() ({\n  %v0 = \"riscv.li\"() <{value = " ++
    toString immediate ++ " : i64}> : () -> !riscv.reg\n"
  let ty := " : (!riscv.reg, !riscv.reg) -> !riscv.reg\n"
  for i in [:n] do
    s := s ++ s!"  %a{i} = \"riscv.add\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %b{i} = \"riscv.xor\"(%v{i}, %v0){ty}"
    s := s ++ s!"  %v{i+1} = \"riscv.or\"(%a{i}, %b{i}){ty}"
  return s ++ s!"  \"test.test\"(%v{n}) : (!riscv.reg) -> ()\n}) : () -> ()"

def run : IO Unit := do
  for n in [1, 4, 16, 64] do
    let count := max 1000 (30000 / n)
    for helper in [true, false] do
      let name := s!"{if helper then "helper" else "inline"}/{3 * n + 1}"
      let some p := rule n helper | throw (IO.userError s!"{name} invalid graph")
      let compiled := p.compile
      timeCompile s!"{name}/prepare" PatternDef.compile (fun _ => p) (max 10 (1000 / n))
      for (kind, imm, hits) in [("hit", 42, count), ("late", 43, 0)] do
        let some (ctx, mod, _) := (Input.parseSourceString (input n imm).toUTF8).toOption
          | throw (IO.userError s!"{name} parse failed")
        let op := Nat.repeat (fun o : OperationPtr => o.next! ctx.raw) (3 * n + 1) (mod.body! ctx.raw)
        timeRule s!"{name}/{kind}" compiled ctx #[op] count (some hits)
end Dag

def main (args : List String) : IO Unit :=
  if args.contains "--dag" then Dag.run else run
