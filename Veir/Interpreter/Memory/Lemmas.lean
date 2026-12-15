module

public import Veir.Interpreter.Memory
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic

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

/-!
# Loads after a store

After a successful `store`, `load` reads back the bytes and `loadPoison` reads
back their poison masks. Both operations give the same result as before the
store on a disjoint range, even if the access is out of bounds.
-/

namespace MemoryState
open Veir.Data

variable {mem result : MemoryState} {p q : Pointer} {values poison : ByteArray}
    {sizes : poison.size = values.size} {n : UInt64}

/-- It is fine to just check each write to `addr`, or the original byte if there are none. -/
private theorem getD_foldl_insert {α : Type} (indices : List α)
    (key : α → UInt64) (value : α → MemoryByte) (bytes : Std.ExtHashMap UInt64 MemoryByte)
    (addr : UInt64) (b : MemoryByte)
    (hit : ∀ i ∈ indices, key i = addr → value i = b)
    (miss : (∀ i ∈ indices, key i ≠ addr) → bytes.getD addr .poisoned = b) :
    (indices.foldl (fun m i => m.insert (key i) (value i)) bytes).getD addr .poisoned = b := by
  induction indices generalizing bytes with
  | nil => exact miss (by simp)
  | cons i indices ih => apply ih _ (by grind) (by grind)

private theorem store_eq_ok_iff :
    mem.store p values poison sizes = .ok result ↔
    mem.checkAccess p values.size.toUInt64 = .ok () ∧
    result = { mem with
      bytes := (List.range' 0 values.size).attach.foldl
        (fun bytes i => bytes.insert (p.address + i.val.toUInt64)
          ⟨values[i.val]'(by grind), poison[i.val]'(by grind)⟩)
        mem.bytes } := by
  simp only [store, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn'_pure_yield_eq_foldl]
  cases mem.checkAccess p values.size.toUInt64 <;> grind

/-- With at most `2 ^ 64` bytes, no two offsets map to the same address. -/
theorem byte_store (stored : mem.store p values poison sizes = .ok result)
    (small : values.size ≤ 2 ^ 64) {i : Nat} (hi : i < values.size) :
    result.byte (p.address + i.toUInt64) = ⟨values[i], poison[i]'(by grind)⟩ := by
  obtain ⟨_, rfl⟩ := store_eq_ok_iff.mp stored
  apply getD_foldl_insert
  · grind
  · intro miss
    exact (miss ⟨i, by grind⟩ (by simp) rfl).elim

grind_pattern byte_store =>
  mem.store p values poison sizes, result.byte (p.address + i.toUInt64) where
    guard mem.store p values poison sizes = .ok result
    guard i < values.size

theorem byte_store_of_outside (stored : mem.store p values poison sizes = .ok result)
    {addr : UInt64} (outside : ∀ i < values.size, addr ≠ p.address + i.toUInt64) :
    result.byte addr = mem.byte addr := by
  obtain ⟨_, rfl⟩ := store_eq_ok_iff.mp stored
  apply getD_foldl_insert
  · grind
  · exact fun _ => rfl

theorem objects_store (stored : mem.store p values poison sizes = .ok result) :
    result.objects = mem.objects := by
  obtain ⟨_, rfl⟩ := store_eq_ok_iff.mp stored
  rfl

grind_pattern objects_store =>
  mem.store p values poison sizes, result.objects where
    guard mem.store p values poison sizes = .ok result

theorem globals_store (stored : mem.store p values poison sizes = .ok result) :
    result.globals = mem.globals := by
  obtain ⟨_, rfl⟩ := store_eq_ok_iff.mp stored
  rfl

grind_pattern globals_store =>
  mem.store p values poison sizes, result.globals where
    guard mem.store p values poison sizes = .ok result

theorem checkAccess_store (stored : mem.store p values poison sizes = .ok result) :
    result.checkAccess q n = mem.checkAccess q n := by
  grind [checkAccess]

grind_pattern checkAccess_store =>
  mem.store p values poison sizes, result.checkAccess q n where
    guard mem.store p values poison sizes = .ok result

@[grind →]
theorem checkAccess_of_store (stored : mem.store p values poison sizes = .ok result) :
    mem.checkAccess p values.size.toUInt64 = .ok () :=
  (store_eq_ok_iff.mp stored).1

private theorem read_store (stored : mem.store p values poison sizes = .ok result)
    (small : values.size < 2 ^ 64) (proj : MemoryByte → UInt8) (expected : ByteArray)
    (size : expected.size = values.size)
    (get : ∀ i (hi : i < values.size),
      proj ⟨values[i], poison[i]'(by grind)⟩ = expected[i]'(by grind)) :
    (do
      result.checkAccess p values.size.toUInt64
      return (⟨Array.ofFn fun i : Fin values.size.toUInt64.toNat =>
        proj (result.byte (p.address + i.val.toUInt64))⟩ : ByteArray)) = Interp.ok expected := by
  have allowed : result.checkAccess p values.size.toUInt64 = .ok () := by grind
  rw [allowed]
  simp only [Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq]
  have size_eq : values.size.toUInt64.toNat = values.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt small]
  apply ByteArray.ext
  apply Array.ext
  · simp only [Array.size_ofFn, ByteArray.size_data, size_eq, size]
  · intro i hi _
    have hi' : i < values.size := by simpa only [Array.size_ofFn, size_eq] using hi
    rw [Array.getElem_ofFn, byte_store stored (Nat.le_of_lt small) hi']
    exact get i hi'

/-- The size passed to `load` must fit in a `UInt64`, since `ByteArray.size` is a `Nat`. -/
theorem load_store (stored : mem.store p values poison sizes = .ok result)
    (small : values.size < 2 ^ 64) :
    result.load p values.size.toUInt64 = .ok values :=
  read_store stored small MemoryByte.value values rfl (fun _ _ => rfl)

grind_pattern load_store =>
  mem.store p values poison sizes, result.load p values.size.toUInt64 where
    guard mem.store p values poison sizes = .ok result

theorem loadPoison_store (stored : mem.store p values poison sizes = .ok result)
    (small : values.size < 2 ^ 64) :
    result.loadPoison p values.size.toUInt64 = .ok poison :=
  read_store stored small MemoryByte.poison poison sizes (fun _ _ => rfl)

grind_pattern loadPoison_store =>
  mem.store p values poison sizes, result.loadPoison p values.size.toUInt64 where
    guard mem.store p values poison sizes = .ok result

-- Compare addresses after addition since pointer arithmetic wraps at 64 bits.
private theorem read_store_of_disjoint (stored : mem.store p values poison sizes = .ok result)
    (disjoint : ∀ i < values.size, ∀ j < n.toNat, q.address + j.toUInt64 ≠ p.address + i.toUInt64)
    (proj : MemoryByte → UInt8) :
    (fun i : Fin n.toNat => proj (result.byte (q.address + i.val.toUInt64))) =
    (fun i : Fin n.toNat => proj (mem.byte (q.address + i.val.toUInt64))) := by
  funext i
  rw [byte_store_of_outside stored (fun j hj => disjoint j hj i.val i.isLt)]

theorem load_store_of_disjoint (stored : mem.store p values poison sizes = .ok result)
    (disjoint : ∀ i < values.size, ∀ j < n.toNat, q.address + j.toUInt64 ≠ p.address + i.toUInt64) :
    result.load q n = mem.load q n := by
  unfold load
  rw [checkAccess_store stored, read_store_of_disjoint stored disjoint MemoryByte.value]

theorem loadPoison_store_of_disjoint (stored : mem.store p values poison sizes = .ok result)
    (disjoint : ∀ i < values.size, ∀ j < n.toNat, q.address + j.toUInt64 ≠ p.address + i.toUInt64) :
    result.loadPoison q n = mem.loadPoison q n := by
  unfold loadPoison
  rw [checkAccess_store stored, read_store_of_disjoint stored disjoint MemoryByte.poison]

end MemoryState

end


end Veir
