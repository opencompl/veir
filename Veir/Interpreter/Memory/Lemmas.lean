module

public import Veir.Interpreter.Memory
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.ForLean
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra
meta import Veir.Meta.Tactic.BVDecide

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
    have hlt : as.size - 1 - i < as.data.toList.length := by simp; omega
    simp [ByteArray.forIn.loop, show as.size - (i + 1) = as.size - 1 - i by omega, List.drop_eq_getElem_cons hlt,
      show as.size - 1 - i + 1 = as.size - i by omega, List.any_cons, Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data]
    grind

/-- `hasPoison` reads the poison bytes and tests whether any is nonzero. -/
theorem MemoryState.hasPoison_eq (mem : MemoryState) (p : Data.Pointer) (n : UInt64) :
    mem.hasPoison p n = (mem.loadPoison p n >>= fun pb => pure (pb.data.toList.any (· != 0))) := by
  simp only [MemoryState.hasPoison, forIn, ByteArray.forIn, MemoryState.forIn_loop_poison]
  grind

/-- An access check succeeds or is undefined behavior. -/
theorem MemoryState.checkAccess_cases (mem : MemoryState) (p : Data.Pointer) (s : UInt64) :
    mem.checkAccess p s = .ok () ∨ mem.checkAccess p s = .ub none := by
  simp only [MemoryState.checkAccess]
  by_cases h0 : s = 0
  · simp [h0]
  · grind

/-- `llvm.load` of an `i1` is `intLoad` of 1 bit, which is what `g_load` reads. -/
theorem MemoryState.llvmLoad_i1 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨1, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 1 >>= fun v => pure (RuntimeValue.int 1 v)) := by
  simp only [MemoryState.llvmLoad, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp, MemoryState.intLoad]
  · simp [hp]

/-- `llvm.load` of an `i8` is `intLoad` of 8 bits, which is what `g_load` reads. -/
theorem MemoryState.llvmLoad_i8 (mem : MemoryState) (p : Data.Pointer) (s : IntegerType.Signedness)
    (type : TypeAttr) (h : type.val = .integerType ⟨8, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p 8 >>= fun v => pure (RuntimeValue.int 8 v)) := by
  simp only [MemoryState.llvmLoad, MemoryState.intLoad, MemoryState.loadByte, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp]
  · have e1 : (8 / 8).toUInt64 = (1 : UInt64) := rfl
    simp only [hp, ite_false, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison_eq, e1,
      Nat.reduceMod, ne_eq, not_true_eq_false, ↓reduceDIte]
    rcases MemoryState.checkAccess_cases mem p 1 with hacc | hacc <;>
    simp only [hacc, Interp.bind_ok, Interp.bind_ub, Interp.pure_eq]
    rw [getElem!_pos _ _ (by simp only [ByteArray.size, Array.size_ofFn]; decide)]
    simp [ByteArray.toBitVecLE_eq_foldr, List.ofFn_succ, Data.LLVM.Byte.toInt,
      ByteArray.getElem_eq_getElem_data]
    grind

/-- `llvm.load` of an `i16` is `intLoad` of 16 bits, which is what `g_load` reads. -/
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
  grind

/-- `llvm.load` of an `i32` is `intLoad` of 32 bits, which is what `g_load` reads. -/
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
  grind

/-- `llvm.load` of an `i64` is `intLoad` of 64 bits, which is what `g_load` reads. -/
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
  grind

/-- `llvm.load` of an integer of any width is `intLoad` of that many bits, which is what
  `g_load` reads. -/
theorem MemoryState.llvmLoad_integerType (mem : MemoryState) (p : Data.Pointer) (type : TypeAttr)
    (w : Nat) (s : IntegerType.Signedness) (h : type.val = .integerType ⟨w, s⟩) :
    mem.llvmLoad p type = (mem.intLoad p w >>= fun v => pure (RuntimeValue.int w v)) := by
  by_cases h8 : w = 8
  · subst h8; exact mem.llvmLoad_i8 p s type h
  by_cases h16 : w = 16
  · subst h16; exact mem.llvmLoad_i16 p s type h
  by_cases h32 : w = 32
  · subst h32; exact mem.llvmLoad_i32 p s type h
  by_cases h64 : w = 64
  · subst h64; exact mem.llvmLoad_i64 p s type h
  simp only [MemoryState.llvmLoad, h]
  by_cases hp : p = Data.Pointer.null
  · simp [hp, MemoryState.intLoad]
  · simp [hp]

/-- Only a load of an integer type of `w` bits reads an integer of `w` bits. -/
theorem MemoryState.llvmLoad_eq_ok_int {mem : MemoryState} {p : Data.Pointer} {type : TypeAttr}
    {w : Nat} {x : Data.LLVM.Int w} (h : mem.llvmLoad p type = .ok (.int w x)) :
    ∃ s, type.val = .integerType ⟨w, s⟩ := by
  cases ht : type.val
  case integerType it =>
    obtain ⟨w', s⟩ := it
    rw [mem.llvmLoad_integerType p type w' s ht] at h
    grind
  all_goals
    simp only [MemoryState.llvmLoad, ht] at h
    grind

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

/-- An alignment check succeeds or is undefined behavior. -/
theorem Data.Pointer.checkAlignment_cases (p : Data.Pointer) (A : Nat) :
    p.checkAlignment A = .ok () ∨ p.checkAlignment A = .ub none := by
  simp only [Data.Pointer.checkAlignment]
  grind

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
  grind [Data.Pointer.null]

/-- A pointer aligned to `A` is aligned to `A` truncated to 64 bits. A memory operand stores its
  alignment in 64 bits, so its check accepts every pointer the check of the full alignment does. -/
theorem Data.Pointer.checkAlignment_mod_of_ok {p : Data.Pointer} {A : Nat}
    (h : p.checkAlignment A = .ok ()) : p.checkAlignment (A % 2 ^ 64) = .ok () := by
  by_cases hA : A < 2 ^ 64
  · rwa [Nat.mod_eq_of_lt hA]
  · rw [Data.Pointer.checkAlignment_of_le (Nat.le_of_not_lt hA)] at h
    have hp : p = .null := by grind
    subst hp
    simp [Data.Pointer.checkAlignment, Data.Pointer.null]

/-! ## Byte arrays read from memory -/

theorem byteArray_eq_singleton (bytes : ByteArray) (h : bytes.size = 1) :
    bytes = ⟨#[bytes[0]!]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · exact h
  · intro i hi hj
    have : i = 0 := by simpa using hj
    subst i
    simp [getElem!_pos, ByteArray.getElem_eq_getElem_data, h]

private theorem pack8_eq (b : UInt8) : (ByteArray.mk #[b]).toBitVecLE 8 = b.toBitVec := by
  simp [ByteArray.toBitVecLE, ByteSlice.foldr, ByteSlice.foldrM, ByteSlice.foldrM.loop,
    ByteArray.toByteSlice, ByteSlice.size, ByteSlice.start, ByteSlice.stop, ByteArray.size]
  rfl

@[simp] theorem byteArray_toBitVecLE8 (bytes : ByteArray) (h : bytes.size = 1) :
    bytes.toBitVecLE 8 = bytes[0]!.toBitVec := by
  rw [byteArray_eq_singleton bytes h]
  exact pack8_eq _

theorem byteArray_eq_eight (bytes : ByteArray) (h : bytes.size = 8) :
    bytes = ⟨#[bytes[0]!, bytes[1]!, bytes[2]!, bytes[3]!,
      bytes[4]!, bytes[5]!, bytes[6]!, bytes[7]!]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · exact h
  · intro i hi hj
    have hi8 : i < 8 := by simpa using hj
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [getElem!_pos, ByteArray.getElem_eq_getElem_data, h]

private theorem pack64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
 (ByteArray.mk #[b0,b1,b2,b3,b4,b5,b6,b7]).toBitVecLE 64 =
 BitVec.ofNat 64 (ByteArray.mk #[b0,b1,b2,b3,b4,b5,b6,b7]).toUInt64LE!.toNat := by
 conv => lhs; simp [ByteArray.toBitVecLE, ByteSlice.foldr, ByteSlice.foldrM, ByteSlice.foldrM.loop,
  ByteArray.toByteSlice, ByteSlice.size, ByteSlice.start, ByteSlice.stop, ByteArray.size]
 simp only [BitVec.ofNat_uInt64ToNat]
 change ((((((((((((((b7.toBitVec.setWidth 64) <<< 8 ||| b6.toBitVec.setWidth 64)) <<< 8 ||| b5.toBitVec.setWidth 64)) <<< 8 ||| b4.toBitVec.setWidth 64)) <<< 8 ||| b3.toBitVec.setWidth 64)) <<< 8 ||| b2.toBitVec.setWidth 64)) <<< 8 ||| b1.toBitVec.setWidth 64)) <<< 8 ||| b0.toBitVec.setWidth 64) = ((b7.toUInt64 <<< 56) ||| (b6.toUInt64 <<< 48) ||| (b5.toUInt64 <<< 40) ||| (b4.toUInt64 <<< 32) ||| (b3.toUInt64 <<< 24) ||| (b2.toUInt64 <<< 16) ||| (b1.toUInt64 <<< 8) ||| b0.toUInt64).toBitVec
 veir_bv_decide

@[simp] theorem byteArray_toBitVecLE64 (bytes : ByteArray) (h : bytes.size = 8) :
    bytes.toBitVecLE 64 = BitVec.ofNat 64 bytes.toUInt64LE!.toNat := by
  rw [byteArray_eq_eight bytes h]
  exact pack64_eq _ _ _ _ _ _ _ _

/-- Successful raw reads have exactly the requested number of bytes. -/
theorem MemoryState.load_size {memory : MemoryState} {p : Data.Pointer} {size : UInt64}
    {bytes : ByteArray} (h : memory.load p size = .ok bytes) : bytes.size = size.toNat := by
  unfold MemoryState.load at h
  cases hc : memory.checkAccess p size <;> simp [hc] at h
  subst bytes
  simp [ByteArray.size]

end

end Veir
