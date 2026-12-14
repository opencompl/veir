import UnitTest.Puddle.IR.Scoped.Basic

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace ScopedProgramTest

/-- The inspector can reject a match. Its metadata has to pass a separate guard
before a proof can use any relationship with the input. -/
def inspectUser (reject : Bool) : Scoped.Pattern (.pair .value .type) (.pair .value (.prop (.test .test))) where
  graph :=
    .letIn (MatchProg.type (fun _ => true)) fun t _ =>
    .letIn (MatchProg.value t) fun x lift =>
    let t := lift t
    .ret (.pair x t)
  root := { code := .test .test, operands := [.fst .input], resultTypes := [] }
  checks :=
    .letIn (MatchProg.ret .input) fun args _ =>
    .letIn (MatchProg.inspect (O := Ty × Li) args.fst.fst (fun ctx root => do
      guard (!reject)
      return ((root.getOperand! ctx 0).getType! ctx, .mk 42))) fun md lift =>
    let args := lift args
    .letIn (MatchProg.guard (I := Ty × Ty × Li) (.pair args.snd.snd md)
      (fun (t, t', p) => t == t' && p.value == 42)) fun _ok lift =>
    let args := lift args
    .ret (.pair args.snd.fst args.fst.snd)
  create := .op (.test .test) [.fst .input] [] (.snd .input)

/-- A native computation may return multiple results. Failure during creation
invalidates execution, unlike an ordinary guard rejecting a candidate. -/
def rebuild (reject : Bool) : Scoped.Pattern .type (.pair .type (.prop (.riscv .li))) where
  graph := .typeOf RegisterType
  root := { code := .riscv .li, operands := [], resultTypes := [.input] }
  checks := .ret (.pair (.snd .input) (.snd (.fst .input)))
  create :=
    .letIn (BuildProg.native (I := Ty × Li) (O := Ty × Li) .input
      (fun data => if reject then none else some data)) fun md _ =>
    .letIn (BuildProg.op (.riscv .li) [] [md.fst] md.snd) fun c _ =>
    .ret (c)

-- Only the second result anchors the producer. Both results are available.
abbrev PairInputs := Shape.pair (.pair .value .value) (.pair .type .type)

def pairInputs : Scoped.MatchProg .structural .unit PairInputs :=
  .letIn (MatchProg.typeOf IntegerType) fun t _ =>
  .letIn (MatchProg.typeOf IntegerType) fun flag lift =>
  let t := lift t
  .letIn (MatchProg.value t) fun x lift =>
  let t := lift t
  let flag := lift flag
  .letIn (MatchProg.value t) fun y lift =>
  let t := lift t
  let flag := lift flag
  let x := lift x
  .ret (.pair (.pair x y) (.pair t flag))

def pairRule : Scoped.Pattern PairInputs PairInputs where
  graph := pairInputs
  root := {
    code := .arith .addui_extended
    operands := [.fst (.fst .input), .snd (.fst .input)]
    resultTypes := [.fst (.snd .input), .snd (.snd .input)]
  }
  checks := .ret (.snd .input)
  create :=
    .letIn (BuildProg.ret .input) fun a _ =>
    .letIn (BuildProg.prop (.arith .addui_extended) default) fun p lift =>
    let a := lift a
    .letIn (BuildProg.op (.arith .addui_extended) [a.fst.snd, a.fst.fst] [a.snd.fst, a.snd.snd] p) fun sum _ =>
    .ret (sum)

def viaFlag : Scoped.Pattern (.pair (many 2) .type) (many 2) where
  graph :=
    .letIn (pairInputs) fun a _ =>
    .letIn (MatchProg.op {
      code := .arith .addui_extended, operands := [a.fst.fst, a.fst.snd],
      resultTypes := [a.snd.fst, a.snd.snd] }) fun sum lift =>
    let a := lift a
    .ret (.pair sum.snd a.snd.snd)
  root := {
    code := .arith .andi
    operands := [.get (.fst .input) ⟨1, by decide⟩, .get (.fst .input) ⟨1, by decide⟩]
    resultTypes := [.snd .input]
  }
  checks := .ret (.fst (.snd .input))
  create := .ret (.pair (.get .input ⟨1, by decide⟩) .unit)

end ScopedProgramTest
