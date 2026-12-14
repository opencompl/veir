module

public import Veir.Interpreter.Memory
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.ForLean
import Std.Tactic.BVDecide

/-!
# Memory lemmas

`MemoryState.llvmLoad` of an `i1`, `i8`, `i16`, `i32`, `i64` or pointer in terms of
`MemoryState.intLoad` and `MemoryState.loadByte`: both are poison when any loaded bit is, and read
the bytes little-endian.
-/

namespace Veir

public section

/-- The loop of `hasPoison` finds a nonzero byte among the last `i`. -/
private theorem MemoryState.forIn_loop_poison (as : ByteArray) (i : Nat) (h : i ≤ as.size) :
    ByteArray.forIn.loop (m := Interp) as
        (fun b s => if b ≠ 0 then pure (.done true) else pure (.yield s)) i h false
      = pure ((as.data.toList.drop (as.size - i)).any (· != 0)) := by
  induction i with
  | zero =>
    simp [ByteArray.forIn.loop, List.drop_of_length_le]
  | succ i ih =>
    rw [ByteArray.forIn.loop]
    have hlt : as.size - 1 - i < as.data.toList.length := by simp; omega
    rw [show as.size - (i + 1) = as.size - 1 - i by omega, List.drop_eq_getElem_cons hlt,
      show as.size - 1 - i + 1 = as.size - i by omega]
    simp only [List.any_cons, Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
    split
    · simp_all
    · simp only [pure_bind]
      rw [ih]
      simp_all

/-- `hasPoison` reads the poison bytes and tests whether any is nonzero. -/
theorem MemoryState.hasPoison_eq (mem : MemoryState) (p : Data.Pointer) (n : UInt64) :
    mem.hasPoison p n = (mem.loadPoison p n >>= fun pb => pure (pb.data.toList.any (· != 0))) := by
  simp only [MemoryState.hasPoison, forIn, ByteArray.forIn]
  congr 1
  funext pb
  rw [MemoryState.forIn_loop_poison]
  simp

/-- An access check succeeds or is undefined behavior. -/
theorem MemoryState.checkAccess_cases (mem : MemoryState) (p : Data.Pointer) (s : UInt64) :
    mem.checkAccess p s = .ok () ∨ mem.checkAccess p s = .ub none := by
  simp only [MemoryState.checkAccess]
  by_cases h0 : s = 0
  · simp [h0]
  · by_cases hany : mem.objects.any (·.holds p.address s.toNat)
    · simp [h0, hany]
    · simp [h0, hany]

/-- `llvm.load` of an `i1` is the `g_load` of 1 bit. -/
theorem MemoryState.llvmLoad_i1 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨1, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 1 >>= fun v => pure (RuntimeValue.int 1 v)) := by
  simp only [MemoryState.llvmLoad, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp, MemoryState.intLoad]
  · simp [hp]

/-- `llvm.load` of an `i8` is the `g_load` of 8 bits. -/
theorem MemoryState.llvmLoad_i8 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨8, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 8 >>= fun v => pure (RuntimeValue.int 8 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (8 / 8).toUInt64 = (1 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceDIte]
  rcases MemoryState.checkAccess_cases mem p 1 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  rw [getElem!_pos _ _ (by simp only [ByteArray.size, Array.size_ofFn]; decide)]
  simp [ByteArray.toBitVecLE_eq_foldr, List.ofFn_succ, Data.LLVM.Byte.toInt,
    ByteArray.getElem_eq_getElem_data]
  by_cases hz : (mem.byte p.address).poison = 0
  · simp [hz]
    bv_decide
  · have hz' : (mem.byte p.address).poison.toBitVec ≠ 0#8 := fun e => hz (UInt8.toBitVec_inj.mp e)
    simp [hz, hz']

/-- `llvm.load` of an `i16` is the `g_load` of 16 bits. -/
theorem MemoryState.llvmLoad_i16 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨16, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 16 >>= fun v => pure (RuntimeValue.int 16 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (16 / 8).toUInt64 = (2 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceDIte]
  rcases MemoryState.checkAccess_cases mem p 2 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt]
  have key := ByteArray.foldr_eq_zero_iff_2 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of an `i32` is the `g_load` of 32 bits. -/
theorem MemoryState.llvmLoad_i32 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨32, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 32 >>= fun v => pure (RuntimeValue.int 32 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (32 / 8).toUInt64 = (4 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceDIte]
  rcases MemoryState.checkAccess_cases mem p 4 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt]
  have key := ByteArray.foldr_eq_zero_iff_4 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of an `i64` is the `g_load` of 64 bits. -/
theorem MemoryState.llvmLoad_i64 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨64, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 64 >>= fun v => pure (RuntimeValue.int 64 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  have e1 : (64 / 8).toUInt64 = (8 : UInt64) := rfl
  simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison_eq, e1,
    Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceDIte]
  rcases MemoryState.checkAccess_cases mem p 8 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
  simp only [ByteArray.toBitVecLE_eq_foldr, Array.toList_ofFn, Data.LLVM.Byte.toInt, ByteArray.toUInt64LE_eq_foldr]
  have key := ByteArray.foldr_eq_zero_iff_8 (fun i => (mem.byte (p.address + (i : Nat).toUInt64)).poison)
  split <;> rename_i hany <;> simp_all
  all_goals bv_decide

/-- `llvm.load` of a pointer, which `g_load` reads the same way. -/
theorem MemoryState.llvmLoad_ptr (mem : MemoryState) (p : Data.Pointer) (type : TypeAttr)
    (pt : LLVM.PointerType) (h : type.val = .llvmPointerType pt) :
    mem.llvmLoad p type =
      (if p = .null then .ub none
        else mem.loadByte p 64 >>= fun b => pure (.addr (mem.ptrOfByte b))) := by
  simp only [MemoryState.llvmLoad, h]

/-- A load from the null pointer is undefined behavior. -/
theorem MemoryState.llvmLoad_null (mem : MemoryState) (type : TypeAttr) :
    mem.llvmLoad .null type = .ub none := by
  simp [MemoryState.llvmLoad]

/-- An alignment of `2 ^ 64` or more only accepts the null pointer. -/
theorem Data.Pointer.checkAlignment_of_le {p : Data.Pointer} {A : Nat} (hA : 2 ^ 64 ≤ A) :
    p.checkAlignment A = if p = .null then .ok () else .ub none := by
  simp only [Data.Pointer.checkAlignment]
  have hlt : p.address.toNat < A := by
    have := UInt64.toNat_lt_size p.address
    simp only [UInt64.size] at this
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rcases p with ⟨a⟩
  by_cases ha : a = 0
  · subst ha
    simp [Data.Pointer.null]
  · have hne : a.toNat ≠ 0 := by
      intro h0
      apply ha
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
    simp [Data.Pointer.null, show A ≠ 0 by omega, hne, ha]

end

end Veir
