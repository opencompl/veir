module
import all Veir.Passes.InstCombine.InstructionSimplify
import all Veir.IR.Attribute
import all Veir.GlobalOpInfo
import all Veir.IR.OpCode
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.LLVM.Interpreter
import all Veir.Dialects.LLVM.Properties
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Data.LLVM.Int.Basic
import Veir.PatternRewriter.Puddle.CTreeValidityTactics
public meta import Lean

/-!
Validity proofs for the `InstructionSimplify` rules, using the same
`Puddle.CTree.Pattern.Valid` contract as the RV64 passes. Each theorem
quantifies over every operand orientation.
-/

namespace Veir.InstructionSimplify.CTreeProofs

open Puddle
open _root_.CTree

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! ## Commutative operand orientations

Rules over commutative nodes are compiled once per operand orientation, selected by the bits of
a `swaps` parameter through `orient`. Rather than proving each orientation separately, the
validity proof keeps the bits symbolic: `orient_eq` selects each operand with an `if`, the
structural checks split on the bits, and the semantic obligation is normalized once, with the
lemmas below showing the commutative operations ignore the orientation.
-/

theorem orient_eq (swaps index : Nat) (a b : Handle OpCode .value) :
    orient swaps index a b =
      #[if swaps.testBit index then b else a, if swaps.testBit index then a else b] := by
  unfold orient; split <;> simp_all

open Lean Elab Tactic Meta in
/-- Generalize each `Nat.testBit` in the goal to a fresh Boolean pattern choice, then run
`simpPuddleValid`, splitting on those choices for the structural obligations. -/
elab "simpPuddleValidSwapBits" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let bitsRef ← IO.mkRef (#[] : Array Expr)
  target.forEachWhere (fun e => e.isAppOfArity ``Nat.testBit 2 && !e.hasLooseBVars) fun e =>
    bitsRef.modify fun bits => if bits.contains e then bits else bits.push e
  let bits ← bitsRef.get
  let args := bits.mapIdx fun i e => { expr := e, xName? := some (.mkSimple s!"swap{i}") }
  let (_, goal) ← (← getMainGoal).generalize args
  replaceMainGoal [goal]
  let choices := args.map fun arg => mkIdent arg.xName?.get!
  evalTactic (← `(tactic| simpPuddleValid (split := [$choices,*])))

private theorem int_xor_comm {w : Nat} (x y : Data.LLVM.Int w) : x.xor y = y.xor x := by
  cases x <;> cases y <;> simp [Data.LLVM.Int.xor, BitVec.xor_comm, Id.run]

theorem interpretOp'_xor_ite (properties : propertiesOf (OpCode.llvm .xor))
    (resultTypes : Array TypeAttr) (c : Prop) [Decidable c] (a b : RuntimeValue)
    (blockOperands : Array BlockPtr) (memory : MemoryState) :
    Veir.CTree.interpretOp' (.llvm .xor) properties resultTypes
        #[if c then b else a, if c then a else b] blockOperands memory =
      Veir.CTree.interpretOp' (.llvm .xor) properties resultTypes #[a, b] blockOperands memory := by
  split
  · simp only [Veir.CTree.interpretOp', Llvm.interpretOpCTree, Llvm.interpretOp']
    cases a <;> cases b <;> simp
    rename_i w x w' y
    by_cases h : w' = w
    · subst h; simp [int_xor_comm]
    · simp [h, Ne.symm h]
  · rfl

theorem canInterpretTo_xor_ite (properties : propertiesOf (OpCode.llvm .xor))
    (resultTypes : Array TypeAttr) (c : Prop) [Decidable c] (a b : RuntimeValue)
    (results : Interp (Array RuntimeValue)) :
    CTree.CanInterpretTo (.llvm .xor) properties resultTypes
        #[if c then b else a, if c then a else b] results =
      CTree.CanInterpretTo (.llvm .xor) properties resultTypes #[a, b] results := by
  simp only [CTree.CanInterpretTo, interpretOp'_xor_ite]

/-- Undo symbolic operand orientations of commutative operations. -/
macro "rewriteCommutedOperands" : tactic => `(tactic|
  simp -failIfUnchanged only [interpretOp'_xor_ite, canInterpretTo_xor_ite])

/-- Normalize a rule, keeping any commutative orientations selected by `swaps` bits symbolic. -/
macro "normalizeInstructionSimplify" : tactic => `(tactic| (
  simpPuddleValidSwapBits
  rewriteCommutedOperands
  simp [puddle, OperationResult.isRefinedBy, Veir.CTree.interpretOp',
    Llvm.interpretOpCTree, Llvm.interpretOp', CTree.CanInterpretTo,
    RuntimeValue.isRefinedBy]))

theorem xor_pair_common_operand_cancel_valid (swaps : Nat) :
    Puddle.CTree.Pattern.Valid (xor_pair_common_operand_cancel_pattern swaps) := by
  simp only [xor_pair_common_operand_cancel_pattern, orient_eq]
  normalizeInstructionSimplify
  intros
  veir_bv_normalize
  simp only [implies_true, and_true, true_and]
  intros
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  bv_decide

end Veir.InstructionSimplify.CTreeProofs
