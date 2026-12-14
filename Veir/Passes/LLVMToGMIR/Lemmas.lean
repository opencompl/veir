module

import all Veir.Passes.LLVMToGMIR
import all Veir.IR.Attribute
import all Veir.DataLayout.RISCV64
import all Veir.Passes.InstructionSelection.Common
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.Dialects.LLVM.OpInfo

/-!
# Lemmas about the helpers of the LLVM to gMIR translation

What the native predicates and functions of the `llvm-to-gmir` patterns accept and return.
-/

namespace Veir

/-- The integer type of a byte type. -/
theorem TypeAttr.intOfByte?_of (b : LLVM.ByteType) :
    (TypeAttr.of LLVM.ByteType b).intOfByte? = some (IntegerType.signless b.bitwidth) := by
  simp [TypeAttr.intOfByte?, TypeAttr.cast?, Attribute.cast?, TypeAttr.of, Attribute.of, IsAttr.inject,
    IsAttr.project,
    -Attribute.integerType_eq_of]

/-- The int/byte round trip: an integer type and a byte type of the same nonzero width. -/
theorem isIntToByteRoundTrip_iff (a b : TypeAttr) :
    isIntToByteRoundTrip a b = true ↔
      ∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ i.bitwidth = bt.bitwidth ∧
        0 < i.bitwidth := by
  rcases a with ⟨a, _⟩
  rcases b with ⟨b, _⟩
  simp only [isIntToByteRoundTrip]
  split
  · simp [-Attribute.integerType_eq_of, -Attribute.byteType_eq_of]
  · rename_i h
    refine ⟨fun hf => by simp at hf, ?_⟩
    rintro ⟨i, hi, bt, hb, -⟩
    exact absurd hb (h i bt hi)

/-- A byte and an integer type of the same nonzero width, in either order. -/
theorem isByteIntBitcast_iff (a b : TypeAttr) :
    isByteIntBitcast a b = true ↔
      (∃ bt, a.val = .byteType bt ∧ ∃ i, b.val = .integerType i ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) ∨
      (∃ i, a.val = .integerType i ∧ ∃ bt, b.val = .byteType bt ∧ bt.bitwidth = i.bitwidth ∧
        0 < bt.bitwidth) := by
  simp only [isByteIntBitcast]
  split <;> simp_all [-Attribute.integerType_eq_of,
    -Attribute.byteType_eq_of] <;> grind

/-- What `loadMemOperand?` accepts, and the memory operand it builds. -/
theorem loadMemOperand?_some {type : TypeAttr} {props : LoadProperties} {mmo : MachineMemOperand}
    (h : loadMemOperand? type props = some mmo) :
    mmo.alignment.toNat = Llvm.accessAlignment .riscv64 props.alignment type.val % 2 ^ 64 ∧
    ((∃ s, type.val = .integerType ⟨1, s⟩ ∧ mmo.size.toNat = 1) ∨
     (∃ s, type.val = .integerType ⟨8, s⟩ ∧ mmo.size.toNat = 8) ∨
     (∃ s, type.val = .integerType ⟨16, s⟩ ∧ mmo.size.toNat = 16) ∨
     (∃ s, type.val = .integerType ⟨32, s⟩ ∧ mmo.size.toNat = 32) ∨
     (∃ s, type.val = .integerType ⟨64, s⟩ ∧ mmo.size.toNat = 64) ∨
     (∃ p, type.val = .llvmPointerType p ∧ mmo.size.toNat = 64)) := by
  obtain ⟨t, ht⟩ := type
  simp only [loadMemOperand?, memOperand?, memAccessWidth?] at h
  cases t
  case integerType it =>
    obtain ⟨w, sg⟩ := it
    by_cases h1 : w = 1
    · subst h1
      simp [Option.bind_eq_some_iff, DataLayout.riscv64,
        DataLayout.queryRISCV64, DataLayout.scalarInfo, DataLayout.rv64IntegerAlignment,
        Llvm.accessAlignment, DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
        -Attribute.llvmPointerType_eq_of] at h ⊢
      split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind
    · split at h
      · rename_i heq
        cases heq
        exact absurd rfl h1
      · simp [Option.bind_eq_some_iff, DataLayout.getTypeSize, DataLayout.riscv64,
          DataLayout.queryRISCV64, DataLayout.scalarInfo, DataLayout.rv64IntegerAlignment,
          Llvm.accessAlignment, DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
          -Attribute.llvmPointerType_eq_of] at h ⊢
        obtain ⟨a, b, ⟨hw8, sz, ⟨_, ⟨hw0, rfl⟩, rfl⟩, hsz, rfl, rfl⟩, -, h⟩ := h
        simp [guard, failure] at hw8 hsz
        have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by omega
        rcases hw with rfl | rfl | rfl | rfl <;>
          (split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind)
  case llvmPointerType pt =>
    simp [Option.bind_eq_some_iff, DataLayout.getTypeSize, DataLayout.riscv64,
      DataLayout.queryRISCV64, DataLayout.scalarInfo, Llvm.accessAlignment,
      DataLayout.getTypeABIAlignment, -Attribute.integerType_eq_of,
      -Attribute.llvmPointerType_eq_of] at h ⊢
    obtain ⟨a, b, ⟨-, rfl, rfl⟩, -, h⟩ := h
    split at h <;> simp [guard, failure, Option.bind_eq_some_iff] at h <;> grind
  all_goals (simp at h)

end Veir
