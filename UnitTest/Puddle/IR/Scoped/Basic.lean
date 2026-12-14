import Veir.PatternRewriter.Puddle.IR.Scoped.Basic

open Veir Veir.Puddle Veir.Puddle.Scoped

namespace Veir.Puddle.Scoped

/-! ## Helpers -/

/-- Like `MatchProg.bind`, but pass `body` a reference to the new binding and a function
for adapting existing references to the extended scope. -/
@[inline]
def MatchProg.letIn (first : MatchProg g Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → MatchProg g (.pair α Γ) β) :
    MatchProg g Γ β := .bind first (body (.fst .input) Ref.weaken)

@[inline]
def BuildProg.letIn (first : BuildProg Γ α)
    (body : Ref (.pair α Γ) α → (∀ {δ}, Ref Γ δ → Ref (.pair α Γ) δ) → BuildProg (.pair α Γ) β) :
    BuildProg Γ β := .bind first (body (.fst .input) Ref.weaken)

end Veir.Puddle.Scoped

namespace ScopedProgramTest

/-!
## References

Some proofs/tests about references and their behavior.
-/

-- Weakening a pair projects both components from the previous scope.
example (a : Ref Γ α) (b : Ref Γ β) :
    (Ref.pair a b).weaken (β := δ) = .pair a.weaken b.weaken := by rfl

example : (.fst .input : Ref (.pair α Γ) α).weaken (β := β) = .fst (.snd .input) := by rfl

example (xs : Ref Γ (many 2)) : xs.get ⟨1, by decide⟩ = xs.snd.fst := by rfl

/-! ## Pattern examples -/

/-- Check that a RISCV immediate property is in the expected range. -/
def fits (p : RISCVImmediateProperties) : Bool :=
  p.value != 0#64 && -2048 ≤ p.value.toInt && p.value.toInt ≤ 2047

abbrev Li := Handle OpCode (.prop (.riscv .li))
abbrev Addi := Handle OpCode (.prop (.riscv .addi))
abbrev Ty := Handle OpCode .type
abbrev Constant := Shape.pair .value (.prop (.riscv .li))

/-- Match a `riscv.li` whose result has a register type and whose properties satisfy `test`.
Expose the SSA result during graph matching and the immediate after checks. -/
def matchLi (test : PropertyMatcher (OpCode.riscv .li)) :
    Matcher .unit .value (.prop (.riscv .li)) where
  locals := .prop (.riscv .li)
  graph :=
    .letIn (MatchProg.typeOf RegisterType) fun liTy _ =>
    .letIn (MatchProg.op {
      code := .riscv .li, operands := [], resultTypes := [liTy], propPred := test }) fun li _ =>
    .ret (.pair li.snd.fst li.fst.snd)
  checks := .ret .input

abbrev Inputs := Shape.pair (.pair .value .type) (.pair .value (matchLi fits).locals)
abbrev Exports := Shape.pair (.pair .value .type) (.prop (.riscv .li))

/-- Fold `add x, (li imm)` or its commuted form into `addi x, imm`. -/
def foldAdd (commuted : Bool) : Scoped.Pattern Inputs Exports where
  graph :=
    .letIn ((matchLi fits).start .unit) fun c _ =>
    .letIn (MatchProg.typeOf RegisterType (fun ty => ty.index.isNone)) fun t lift =>
    let c := lift c
    .letIn (MatchProg.value t) fun x lift =>
    .ret (.pair (.pair x (lift t)) (lift c))
  root := {
    code := .riscv .add
    operands := if commuted then [.fst (.snd .input), .fst (.fst .input)]
      else [.fst (.fst .input), .fst (.snd .input)]
    resultTypes := [.snd (.fst .input)]
  }
  checks :=
    .letIn ((matchLi fits).finish (.snd (.snd (.snd .input)))) fun p lift =>
    .ret (.pair (lift (.fst (.snd .input))) p)
  create :=
    .letIn (BuildProg.ret .input) fun args _ =>
    .letIn (BuildProg.native (I := Li) (O := Addi) args.snd (fun p => some p)) fun p lift =>
    let args := lift args
    .letIn (BuildProg.op (.riscv .addi) [args.fst.fst] [args.fst.snd] p) fun result _ =>
    .ret (result)

end ScopedProgramTest
