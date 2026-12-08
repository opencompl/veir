import Veir.Interpreter.RuntimeValue.Conforms

open Veir Veir.Data

/-! # Vector runtime values -/

private def i32 : Attribute := .integerType (IntegerType.signless 32)

private def fixed4 : TypeAttr := VectorType.mk #[4] i32 #[]
private def scalable4 : TypeAttr := VectorType.mk #[4] i32 #[true]

private def vec (lanes : Nat) : RuntimeValue :=
  .vec 32 (Array.replicate lanes (LLVM.Int.val 1))

/-! A fixed-size vector holds exactly as many lanes as its length. -/
#guard (vec 4).Conforms fixed4
#guard ¬ (vec 3).Conforms fixed4
#guard ¬ (vec 8).Conforms fixed4

/-! A scalable vector holds a positive multiple of its length. -/
#guard (vec 4).Conforms scalable4
#guard (vec 8).Conforms scalable4
#guard ¬ (vec 6).Conforms scalable4
#guard ¬ (vec 0).Conforms scalable4

/-! The lane width must match, and a scalar is not a vector. -/
#guard ¬ (RuntimeValue.vec 8 (Array.replicate 4 (LLVM.Int.val 1))).Conforms fixed4
#guard ¬ (RuntimeValue.int 32 (LLVM.Int.val 1)).Conforms fixed4
#guard ¬ (vec 4).Conforms (IntegerType.signless 32 : TypeAttr)

/-! The poison of a fixed-size vector is poison in every lane. -/
#guard RuntimeValue.getPoisonForType fixed4 = some (.vec 32 (Array.replicate 4 .poison))
#guard ((RuntimeValue.getPoisonForType fixed4).map (·.isPoison)) = some true
#guard ((RuntimeValue.getPoisonForType fixed4).map (·.Conforms fixed4 : _ → Bool)) = some true
#guard ¬ (vec 4).isPoison
#guard ¬ (RuntimeValue.vec 32 #[.poison, LLVM.Int.val 1]).isPoison
/-! The lane count of a scalable vector is not known without `vscale`. -/
#guard RuntimeValue.getPoisonForType scalable4 = none
#guard RuntimeValue.vectorLanes? (VectorType.mk #[4] i32 #[true]) 2 = some (32, 8)
#guard RuntimeValue.vectorLanes? (VectorType.mk #[4] i32 #[]) 2 = some (32, 4)
