module

public import Veir.Interpreter.Memory
public import Veir.Dialects.RISCV.OpInfo
public import Veir.Dialects.RISCV_Stack.OpInfo

meta import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect

import all Std.Data.ByteSlice
import all Veir.ForLean
import all Veir.Interpreter.Memory
import all Veir.Dialects.RISCV.OpInfo

public section

namespace Veir

/-!
  # Register spilling: memory facts

  The spilling pass saves a value with `riscv.sd` to a stack slot and brings it back with
  `riscv.ld`. This file proves, against the interpreter, that this pair returns the value
  that was saved (`sd_ld_roundtrip`), and that a store to other addresses does not change
  what a load returns (`MemoryState.load_store_disjoint`).
-/

/-- A fold of inserts leaves every key it does not insert unchanged. -/
theorem foldl_insert_getD_of_not_mem (l : List Nat) (init : Std.ExtHashMap UInt64 MemoryByte)
    (k : Nat → UInt64) (b : Nat → MemoryByte) (a : UInt64) (d : MemoryByte)
    (h : ∀ i ∈ l, k i ≠ a) :
    (l.foldl (fun s i => s.insert (k i) (b i)) init).getD a d = init.getD a d := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    simp [Std.ExtHashMap.getD_insert, h x (List.mem_cons_self)]

/-- A fold of inserts with distinct keys maps each inserted key to its value. -/
theorem foldl_insert_getD_of_mem (l : List Nat) (init : Std.ExtHashMap UInt64 MemoryByte)
    (k : Nat → UInt64) (b : Nat → MemoryByte) (i : Nat) (d : MemoryByte)
    (hi : i ∈ l) (hinj : ∀ j ∈ l, k j = k i → j = i) :
    (l.foldl (fun s i => s.insert (k i) (b i)) init).getD (k i) d = b i := by
  induction l generalizing init with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : i ∈ xs
    · exact ih _ hx (fun j hj => hinj j (List.mem_cons_of_mem _ hj))
    · have hix : i = x := by simpa [hx] using hi
      subst hix
      rw [foldl_insert_getD_of_not_mem]
      · simp
      · intro j hj hk
        exact hx (hinj j (List.mem_cons_of_mem _ hj) hk ▸ hj)

/-- A loop in `Interp` whose body always continues is a fold. -/
theorem Interp.forIn_ok_yield {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    forIn l init (fun a b => (Interp.ok (ForInStep.yield (f b a)) : Interp (ForInStep β))) =
      Interp.ok (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Indexing a `ByteArray` in bounds, as a total function of the index. -/
theorem ByteArray.getElem_eq_getD_data (a : ByteArray) (i : Nat) (hi : i < a.size) :
    a[i] = a.data.getD i 0 := by
  simp [ByteArray.getElem_eq_getElem_data, Array.getD_eq_getD_getElem?, hi]

/-- `store` checks the access and then inserts the bytes one address at a time. -/
theorem MemoryState.store_eq (mem : MemoryState) (p : Data.Pointer) (val poison : ByteArray)
    (h : poison.size = val.size) :
    mem.store p val poison h = (do
      mem.checkAccess p val.size.toUInt64
      pure { mem with bytes := (List.foldl
        (fun s i => s.insert (p.address + i.toUInt64)
          { value := val.data.getD i 0, poison := poison.data.getD i 0 })
        mem.bytes (List.range' 0 val.size)) }) := by

  simp only [MemoryState.store,
   ByteArray.getElem_eq_getD_data]
  simp [Interp.forIn_ok_yield]



/-- Adding distinct in-range offsets to an address gives distinct addresses. -/
theorem UInt64.add_ofNat_inj (a : UInt64) (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : a + UInt64.ofNat i = a + UInt64.ofNat j) : i = j := by
  have h' : UInt64.ofNat i = UInt64.ofNat j := by
    have := congrArg (fun x => x - a) h
    simpa using this
  have := congrArg UInt64.toNat h'
  simp at this
  omega

/-- Whether an access is allowed depends only on the objects, not on the bytes. -/
theorem MemoryState.checkAccess_congr (mem mem' : MemoryState) (p : Data.Pointer) (n : UInt64)
    (h : mem'.objects = mem.objects) : mem'.checkAccess p n = mem.checkAccess p n := by
  simp [MemoryState.checkAccess, MemoryState.getObject?, h]

/-- What a successful `store` did: the access was allowed, and only the bytes changed. -/
theorem MemoryState.store_ok (mem mem' : MemoryState) (p : Data.Pointer) (val poison : ByteArray)
    (hp : poison.size = val.size) (h : mem.store p val poison hp = .ok mem') :
    mem.checkAccess p val.size.toUInt64 = .ok () ∧ mem'.objects = mem.objects ∧
    mem'.globals = mem.globals ∧
    mem'.bytes = (List.foldl
      (fun s i => s.insert (p.address + i.toUInt64)
        { value := val.data.getD i 0, poison := poison.data.getD i 0 })
      mem.bytes (List.range' 0 val.size)) := by
  rw [MemoryState.store_eq] at h
  cases hc : mem.checkAccess p val.size.toUInt64 with
  | fail op => simp [hc] at h
  | ub op => simp [hc] at h
  | ok u =>
    simp only [hc, Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Loading right after a store returns exactly the bytes that were stored. -/
theorem MemoryState.load_store (mem mem' : MemoryState) (p : Data.Pointer) (val : ByteArray)
    (hsize : val.size < 2 ^ 64) (h : mem.store p val = .ok mem') :
    mem'.load p val.size.toUInt64 = .ok val := by
  obtain ⟨hc, hobj, -, hbytes⟩ := MemoryState.store_ok mem mem' p val _ _ h
  simp only [MemoryState.load]
  rw [MemoryState.checkAccess_congr mem mem' p _ hobj, hc]
  simp only [Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq]
  apply ByteArray.ext
  apply Array.ext
  · simp
    omega
  · intro i h1 h2
    have hi : i < val.size := h2
    have hmem : i ∈ List.range' 0 val.size := by simp [List.mem_range'_1, hi]
    have hstored := foldl_insert_getD_of_mem (List.range' 0 val.size) mem.bytes
      (fun i => p.address + i.toUInt64)
      (fun i => { value := val.data.getD i 0,
                  poison := (ByteArray.replicate val.size 0).data.getD i 0 })
      i MemoryByte.poisoned hmem (by
        intro j hj hk
        have hj' : j < val.size := by simpa [List.mem_range'_1] using hj
        exact UInt64.add_ofNat_inj p.address j i (by omega) (by omega) hk)
    simp only [MemoryState.byte, hbytes, Array.getElem_ofFn]
    rw [hstored]
    simp [Array.getElem?_eq_getElem h2]

/-- A store leaves a load from addresses it does not write unchanged. -/
theorem MemoryState.load_store_disjoint (mem mem' : MemoryState) (p q : Data.Pointer)
    (val : ByteArray) (n : UInt64)
    (hdisj : ∀ i < val.size, ∀ j < n.toNat, q.address + i.toUInt64 ≠ p.address + j.toUInt64)
    (h : mem.store q val = .ok mem') :
    mem'.load p n = mem.load p n := by
  obtain ⟨-, hobj, -, hbytes⟩ := MemoryState.store_ok mem mem' q val _ _ h
  have hfun : (fun i : Fin n.toNat => (mem'.byte (p.address + i.val.toUInt64)).value) =
      (fun i : Fin n.toNat => (mem.byte (p.address + i.val.toUInt64)).value) := by
    funext j
    simp only [MemoryState.byte, hbytes]
    rw [foldl_insert_getD_of_not_mem (k := fun i => q.address + i.toUInt64)]
    intro i hi
    have hi' : i < val.size := by simpa [List.mem_range'_1] using hi
    exact hdisj i hi' j.val j.isLt
  simp only [MemoryState.load, MemoryState.checkAccess_congr mem mem' p _ hobj, hfun]

/-- Indexing a `ByteSlice` in bounds, as a total function on the underlying array. -/
theorem ByteSlice.getElem_eq_getD_data (s : ByteSlice) (i : Nat) (h : i < s.size) :
    s[i] = s.byteArray.data.getD (s.start + i) 0 := by
  have hb : s.start + i < s.byteArray.size := by
    have := s.stop_le_size_byteArray
    simp only [ByteSlice.size] at h
    omega
  exact ByteArray.getElem_eq_getD_data s.byteArray (s.start + i) hb

/-- `ByteSlice.foldr` combines the bytes from the last one to the first. -/
theorem ByteSlice.foldr_eq_foldr_range {β : Type} (f : UInt8 → β → β) (init : β) (s : ByteSlice) :
    s.foldr f init =
      (List.range s.size).foldr
        (fun j acc => f (s.byteArray.data.getD (s.start + j) 0) acc) init := by
  have hloop : ∀ (k i : Nat) (acc : β), s.size - i = k →
      ByteSlice.foldrM.loop (m := Id) (fun a b => pure (f a b)) s i acc =
        (List.range (s.size - i)).foldr
          (fun j acc => f (s.byteArray.data.getD (s.start + j) 0) acc) acc := by
    intro k
    induction k with
    | zero =>
      intro i acc hk
      rw [ByteSlice.foldrM.loop]
      have hge : ¬ i < s.size := by omega
      simp only [hge, ↓reduceDIte, hk, List.range_zero, List.foldr_nil]
      rfl
    | succ k ih =>
      intro i acc hk
      rw [ByteSlice.foldrM.loop]
      have hlt : i < s.size := by omega
      have hsucc : s.size - i = (s.size - (i + 1)) + 1 := by omega
      have hidx : s.size - 1 - i = s.size - (i + 1) := by omega
      simp only [hlt, ↓reduceDIte, pure_bind]
      rw [ih (i + 1) _ (by omega), hsucc, List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, ByteSlice.getElem_eq_getD_data, hidx]
  simp only [ByteSlice.foldr, ByteSlice.foldrM]
  exact hloop s.size 0 init (by omega)

/-- The slice of a whole `ByteArray` is that array, from its first byte to its last. -/
theorem ByteArray.toByteSlice_whole (ba : ByteArray) :
    ba.toByteSlice.byteArray = ba ∧ ba.toByteSlice.start = 0 ∧ ba.toByteSlice.size = ba.size := by
  simp [ByteArray.toByteSlice, ByteSlice.byteArray, ByteSlice.start, ByteSlice.size,
    ByteSlice.stop]

/-- Reading the eight little-endian bytes of a `UInt64` back gives the same bits. -/
theorem UInt64.toBitVecLE_toByteArrayLE (u : UInt64) :
    u.toByteArrayLE.toBitVecLE 64 = u.toBitVec := by
  obtain ⟨hba, hstart, hsz⟩ := ByteArray.toByteSlice_whole u.toByteArrayLE
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [ByteArray.toBitVecLE, ByteSlice.foldr_eq_foldr_range, hba, hstart, hsz]
  simp only [UInt64.toByteArrayLE_size, hrange, List.foldr_cons, List.foldr_nil, Nat.zero_add]
  simp [UInt64.toByteArrayLE]
  generalize u.toBitVec = x
  bv_decide

/-- Which pointer an address denotes depends only on the objects, not on the bytes. -/
theorem MemoryState.decode_congr (mem mem' : MemoryState) (a : UInt64)
    (h : mem'.objects = mem.objects) : mem'.decode a = mem.decode a := by
  simp [MemoryState.decode, MemoryState.objectOfAddress, h]

/--
A value stored with `riscv.sd` is read back unchanged by a `riscv.ld` from the same address.
This is the pair of operations the spilling pass inserts to spill and reload a value.
-/
theorem sd_ld_roundtrip (mem mem' : MemoryState) (value slot : Data.RISCV.Reg)
    (props : RISCVMemProperties) (sdTypes ldTypes : Array TypeAttr)
    (sdBlocks ldBlocks : Array BlockPtr)
    (h : Riscv.interpretOp' .sd props sdTypes #[.reg value, .reg slot] sdBlocks mem =
      .ok (#[], mem', none)) :
    Riscv.interpretOp' .ld props ldTypes #[.reg slot] ldBlocks mem' =
      .ok (#[.reg value], mem', none) := by
  simp only [Riscv.interpretOp'] at h ⊢
  generalize hp : mem.decode { toBitVec := riscvEffectiveAddr slot.val props.imm12 } = p at h
  generalize hs : mem.store p _ _ _ = r at h
  cases r with
  | fail op => simp at h
  | ub op => simp at h
  | ok m =>
    simp only [Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq, true_and,
      and_true] at h
    subst h
    obtain ⟨-, hobj, -, -⟩ := MemoryState.store_ok _ _ _ _ _ _ hs
    have hload := MemoryState.load_store mem m p _ (by simp) hs
    rw [UInt64.toByteArrayLE_size] at hload
    simp only [riscvLoad, MemoryState.decode_congr mem m _ hobj, hp]
    rw [hload]
    simp [UInt64.toBitVecLE_toByteArrayLE]

end Veir
