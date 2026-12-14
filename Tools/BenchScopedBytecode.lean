module

import Veir.PatternRewriter.Puddle.Execution.Optimized.Dispatch
import Veir.PatternRewriter.Puddle.Execution.Optimized.Creation
import Veir.PatternRewriter.Puddle.Execution.Optimized.Apply
import Veir.PatternRewriter.Puddle.Execution.Optimized
import Veir.PatternRewriter.Puddle.Execution.Optimized.Forward
import Veir.Input
import Veir.Printer
import Veir.PatternRewriter.Puddle.Conversion.ScopedToBytecode
import all Veir.PatternRewriter.Puddle.Frontend.Builders
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Code
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.Passes.RISCVCombines.Combine
import all Veir.OpCode

open Veir Veir.Puddle Puddle.Scoped
namespace BenchBytecode

-- The two whole-pass runners are interchangeable with the deployed pass
-- for every input, independently of the differential benchmark samples.
theorem optimized_combine_eq (ctx : WfIRContext OpCode) (o : OperationPtr) :
    (Optimized.compile RISCV.combineRules).applyInContext ctx o = RISCV.Combine.run ctx o := by
  rw [Optimized.apply_eq, RISCV.Combine.run_eq]

theorem bytecode_combine_eq (cfg : Bytecode.Config) (ctx : WfIRContext OpCode) (o : OperationPtr) :
    (Bytecode.compile RISCV.combineRules cfg).applyInContext ctx o = RISCV.Combine.run ctx o := by
  rw [Bytecode.apply_eq, RISCV.Combine.run_eq]

inductive Runner where
  | scalar (t : Optimized.Forward.Plan)
  | optimized (t : Optimized.Plan)
  | commit (t : Optimized.Apply.Plan)
  | creation (t : Optimized.Creation.Plan)
  | dispatch (t : Optimized.Dispatch.Plan)
  | index (t : Many.Index)
  | bytecode (c : Bytecode.Code)

def Runner.run (r : Runner) (ctx : WfIRContext OpCode) (op : OperationPtr) :=
  match r with
  | .dispatch t => Optimized.Dispatch.Plan.applyInContext t ctx op
  | .creation t => Optimized.Creation.Plan.applyInContext t ctx op
  | .commit t => Optimized.Apply.Plan.applyInContext t ctx op
  | .optimized t => Optimized.Plan.applyInContext t ctx op
  | .scalar t => Optimized.Forward.Plan.applyInContext t ctx op
  | .index t => t.applyInContext ctx op
  | .bytecode c => c.applyInContext ctx op

-- Synthetic overlap. Check all four producers before a contextual guard
-- rejects the first N rules. The final rule is the real high-byte pack.
open Veir.Puddle.Frontend in
private def rejectPack := pattern do
  let a ← useMatcher RISCV.matchLbu
  let b ← useMatcher RISCV.matchLbu
  let lo ← operation (.riscv .slli) [a.fst] [← typeOf RegisterType] (fun p => p.value == 16)
  let hi ← operation (.riscv .slli) [b.fst] [← typeOf RegisterType] (fun p => p.value == 24)
  matchNative lo.properties (fun p => p.value == 17)
  let combine := root (.riscv .or) [lo.res 0, hi.res 0] [← typeOf RegisterType]
  rewriteRoot combine do
    replace [a.fst]

def rules (overlap : Nat) : List PatternDef :=
  if overlap == 0 then RISCV.combineRules
  else List.replicate overlap rejectPack ++ RISCV.packh_high_bytes

def stage? : String → Option Bytecode.Stage
  | "flat" => some .flat
  | "registers" => some .registers
  | "fused" => some .fused
  | "hybrid" => some .hybrid
  | _ => none

def config : String → Many.Config
  | "production" => RISCV.combineConfig
  | "dag" => {}
  | "tree" => { strategy := .tree }
  | "explicit" => { strategy := .explicit }
  | "shared" => { strategy := .shared }
  | _ => {}

@[noinline] def prepare (ps : List PatternDef) (name : String) : Runner :=
  match name with
  | "dispatch" => .dispatch (Optimized.Dispatch.compile ps)
  | "creation" => .creation (Optimized.Creation.compile ps)
  | "commit" => .commit (Optimized.Apply.compile ps)
  | "scalar" => .scalar (Optimized.Forward.compile ps)
  | "optimized" => .optimized (Optimized.compile ps)
  | "fused-build" => .bytecode (Bytecode.compile ps {stage := .fused, precompileCreation := true})
  | _ =>
    if let some stage := stage? name then
      .bytecode (Bytecode.compile ps {stage})
    else
      .index (Many.compileMany ps (config name))

def stats (ps : List PatternDef) (stage : Bytecode.Stage) : IO Unit := do
  let c := Bytecode.compile ps {stage}
  let mut switches := 0
  let mut checks := 0
  let mut cached := 0
  let mut probes := 0
  let mut deeper := 0
  for instr in c.instructions do
    match instr with
    | .switch addr .. | .test addr .. =>
      switches := switches + 1
      if addr.base != 0 then deeper := deeper + 1
    | .probe .. => probes := probes + 1
    | .block attempt _ =>
      probes := probes + 1
      for op in attempt.checks do
        match op with
        | .cached .. => cached := cached + 1
        | .step .. => checks := checks + 1
    | _ => pure ()
  let trees := c.roots.values.countP fun d => match d with | .tree _ => true | _ => false
  IO.println s!"{repr stage} trees={trees} size={c.size} switches={switches} viaRegister={deeper} candidates={probes} reused={cached} otherChecks={checks}"

@[noinline] def timePass (run : Runner) (path : String) (bytes : ByteArray) (dump : Bool) : IO Nat := do
  let .ok (ctx, op, _) := Input.parseSourceString bytes path
    | throw (IO.userError s!"cannot parse {path}")
  let start ← IO.monoNanosNow
  let some out := run.run ctx op | throw (IO.userError s!"rewrite failed on {path}")
  let stop ← IO.monoNanosNow
  if dump then Printer.printModule out.raw op { printGenericOpForm := true }
  return stop - start

@[noinline] def timePrepare (ps : List PatternDef) (name : String) : IO Nat := do
  let start ← IO.monoNanosNow
  let n := match prepare ps name with
    | .index t => t.size
    | .bytecode t => t.size
    | .dispatch t => t.size
    | .creation t => t.size
    | .commit t => t.size
    | .optimized t => t.size
    | .scalar t => t.size
  let stop ← IO.monoNanosNow
  if n == 0 then throw (IO.userError "empty index")
  return stop - start

end BenchBytecode
open BenchBytecode

public def main (args : List String) : IO Unit := do
  let name :: overlap :: mode :: paths := args | throw (IO.userError "expected plan, overlap, mode")
  let ps := rules overlap.toNat!
  if mode == "stats" then
    for stage in [Bytecode.Stage.flat, .registers, .fused, .hybrid] do stats ps stage
    return
  if mode == "prepare" then
    for i in [:202] do
      let ns ← timePrepare ps name
      if i > 0 then IO.println s!"{ns}"
    return
  let run := prepare ps name
  let inputs ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readBinFile p)
  let dump := mode == "dump"
  for i in [:(if dump then 1 else mode.toNat! + 1)] do
    let mut elapsed := 0
    for (path, bytes) in inputs do elapsed := elapsed + (← timePass run path bytes dump)
    if i > 0 then IO.println s!"{elapsed}"
