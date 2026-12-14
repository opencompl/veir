module

import Veir.Input
import Veir.PatternRewriter.Puddle.Execution.Rewrite
import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.Passes.RISCVCombines.Combine

/-! Time the entire greedy pass on fresh modules. Parsing is outside the timed
region and each input is consumed once so that the IR stays unshared. -/

open Veir

@[noinline] def timePass (path : String) (input : ByteArray) : IO Nat := do
  let .ok (ctx, op, _) := Input.parseSourceString input path
    | throw (IO.userError s!"failed to parse {path}")
  let start ← IO.monoNanosNow
  let some _ := RISCV.Combine.run ctx op | throw (IO.userError s!"failed to rewrite {path}")
  return (← IO.monoNanosNow) - start

open Puddle.Scoped

/-- Time preparation from already closed rules. Keep the list and config as
parameters so the compiler cannot lift the entire index into a constant. -/
@[noinline] def timePrepare (ps : List PatternDef) (cfg : Option Many.Config) : IO Nat := do
  let start ← IO.monoNanosNow
  let count := match cfg with
    | none => (ps.map PatternDef.compile).length
    | some c => (Many.compileMany ps c).size
  let stop ← IO.monoNanosNow
  if count == 0 then throw (IO.userError "empty rule list")
  return stop - start

private def plans : List (String × Many.Config) :=
  [("dag", {}), ("production", RISCV.combineConfig), ("tree", {strategy := .tree, minRows := 5}),
   ("tree2", {strategy := .tree}), ("tree1", {strategy := .tree, minRows := 1}),
   ("explicit", {strategy := .explicit}), ("shared", {strategy := .shared}),
   ("explicit5", {strategy := .explicit, minRows := 5}),
   ("shared5", {strategy := .shared, minRows := 5}),
   ("shallow", {strategy := .tree, budget := 1})]

private structure Stats where
  switches : Nat := 0
  choices : Nat := 0
  entries : Nat := 0
  probes : Nat := 0
  deriving Repr, Inhabited

private def Stats.combine (a b : Stats) : Stats :=
  ⟨a.switches + b.switches, a.choices + b.choices, a.entries + b.entries, max a.probes b.probes⟩

private partial def packedStats : Many.Packed → Stats
  | .leaf rs => { entries := rs.length, probes := rs.length }
  | .test _ _ yes other => ({ switches := 1 } : Stats).combine
      ((packedStats yes).combine (packedStats other))
  | .table _ _ children other =>
    children.foldl (fun acc d => acc.combine (packedStats d))
      (({ switches := 1 } : Stats).combine (packedStats other))

private def stats : Many.Decision → Stats
  | .leaf rs => { entries := rs.length, probes := rs.length }
  | .packed t => packedStats t
  | .choice a b =>
    let x := stats a
    let y := stats b
    { x.combine y with choices := x.choices + y.choices + 1, probes := x.probes + y.probes }
  | .switch _ keys branch =>
    keys.foldl (fun acc k => acc.combine (stats (branch k))) { switches := 1 }

-- Benchmark only. Count distinct live objects across the whole index,
-- including common suffixes of residual lists. Addresses never affect dispatch.
private structure Seen where
  switches : Std.HashSet USize := {}
  leaves : Std.HashSet USize := {}
  empty : Std.HashSet USize := {}
  cells : Std.HashSet USize := {}

private unsafe def countCells (s : Seen) : List Many.Residual → Seen
  | [] => s
  | l@(_ :: rest) => countCells {s with cells := s.cells.insert (ptrAddrUnsafe l)} rest

private unsafe def countPacked (s : Seen) : Many.Packed → Seen
  | d@(.leaf []) => {s with empty := s.empty.insert (ptrAddrUnsafe d)}
  | d@(.leaf rs) => countCells {s with leaves := s.leaves.insert (ptrAddrUnsafe d)} rs
  | d@(.test _ _ yes other) =>
    countPacked (countPacked {s with switches := s.switches.insert (ptrAddrUnsafe d)} yes) other
  | d@(.table _ _ children other) =>
    children.foldl countPacked (countPacked {s with switches := s.switches.insert (ptrAddrUnsafe d)} other)

private unsafe def reportSharing (name : String) (t : Many.Index) : IO Unit := do
  let c := t.values.foldl (fun acc d => match d with
    | .packed tree => countPacked acc tree
    | _ => acc) ({} : Seen)
  if !c.switches.isEmpty then
    IO.println s!"{name} unique switches={c.switches.size} leaves={c.leaves.size} empty={c.empty.size} cells={c.cells.size}"

-- A positive control for subtree sharing. Both first-operand cases can
-- fail on the second test and rejoin the same pair of wildcard rules.
-- The synthetic facts exercise index construction only.
private unsafe def reportRejoin : IO Unit := do
  let rows := (RISCV.combineRules.map Many.prepare).filter (fun r => r.exec.code == .riscv .sextw)
  let a :: b :: c :: d :: _ := rows
    | throw (IO.userError "expected four rules")
  let li : Many.Shape := ⟨.riscv .li, 1, 0⟩
  let add : Many.Shape := ⟨.riscv .add, 1, 2⟩
  let rows : List Many.Row := [
    { a with facts := [([(0, 0)], li), ([(1, 0)], add)] },
    { b with facts := [([(0, 0)], add), ([(1, 0)], li)] },
    { c with facts := [([(2, 0)], li)] },
    { d with facts := [([(2, 0)], add)] }]
  for strategy in [Many.Strategy.explicit, .shared] do
    let idx := Many.index { strategy, extraCopies := 16 } rows
    reportSharing s!"rejoin {repr strategy}" idx

public unsafe def main (args : List String) : IO Unit := do
  if args == ["--stats"] then
    for (name, cfg) in plans do
      let t := Many.compileMany RISCV.combineRules cfg
      let all := t.values.foldl (fun acc d => acc.combine (stats d)) ({} : Stats)
      IO.println s!"{name} {repr all}"
      reportSharing name t
      if let some d := t[OpCode.riscv .sextw]? then
        IO.println s!"{name} sextw {repr (stats d)}"
    reportRejoin
    return
  if let ["--prepare", runs] := args then
    let cases := [("linear", none), ("root", some {budget := 0}), ("one", some {budget := 1})] ++
      plans.map fun (name, cfg) => (name, some cfg)
    for (name, cfg) in cases do
      for i in [:runs.toNat! + 1] do
        let ns ← timePrepare RISCV.combineRules cfg
        if i > 0 then IO.println s!"{name} {ns}"
    return
  let runs :: paths := args | throw (IO.userError "expected a repetition count and input paths")
  let inputs ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readBinFile p)
  if inputs.isEmpty then throw (IO.userError "empty input corpus")
  for i in [:runs.toNat! + 1] do
    let mut elapsed := 0
    for (path, bytes) in inputs do
      elapsed := elapsed + (← timePass path bytes)
    if i > 0 then IO.println s!"{elapsed}"
