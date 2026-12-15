module

public import Veir.Interpreter.Memory
import all Veir.Interpreter.Memory

/-!
# Loads after a store

After a successful `store`, `load` reads back the bytes and `loadPoison` reads
back their poison masks. Both operations give the same result as before the
store on a disjoint range, even if the access is out of bounds.
-/

public section

namespace Veir.MemoryState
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

end Veir.MemoryState
