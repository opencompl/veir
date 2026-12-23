module

import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra
import Std.Tactic.BVDecide

public import Std.Data.ExtHashSet
public import Veir.Meta.Tactic.BVNormalizeSimp
import all Init.Data.Array.Basic -- unfold [Array.popWhile] in Array.getElem?_popWhile_of_false
public section

/--
  We compare `ByteArray`s by with lexicographic ordering.
-/
instance : Ord ByteArray where
  compare ba1 ba2 := compare ba1.data ba2.data

/-- Checks if a UInt8 character is an alphabetic character or underscore in UTF-8. -/
@[inline]
def UInt8.isAlphaOrUnderscore (c : UInt8) : Bool :=
  (c >= 'a'.toUInt8 && c <= 'z'.toUInt8) || (c >= 'A'.toUInt8 && c <= 'Z'.toUInt8) || (c == '_'.toUInt8)

/-- Checks if a UInt8 character is representing a digit in UTF-8. -/
@[inline]
def UInt8.isDigit (c : UInt8) : Bool :=
  c >= '0'.toUInt8 && c <= '9'.toUInt8

@[inline]
def UInt8.isHexDigit (c : UInt8) : Bool :=
  c.isDigit || (c >= 'a'.toUInt8 && c <= 'f'.toUInt8) || (c >= 'A'.toUInt8 && c <= 'F'.toUInt8)

/--
  The value of a hexadecimal digit. Lean has `Char.isHexDigit`, but the
  conversion to a value is `private` in `Init.Meta`.
-/
@[inline]
def Char.hexDigit? (c : Char) : Option UInt8 :=
  if c.isDigit then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

/-- The hexadecimal digit of a value below 16, in upper case. -/
@[inline]
def UInt8.toHexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (n.toNat + '0'.toNat)
  else Char.ofNat (n.toNat - 10 + 'A'.toNat)

def UInt16.toByteArrayLE (u : UInt16) : ByteArray :=
  ByteArray.mk (Array.mk [
    u.toUInt8,
    (u >>> 0x08).toUInt8,
  ])

def UInt32.toByteArrayLE (u : UInt32) : ByteArray :=
  ByteArray.mk (Array.mk [
    u.toUInt8,
    (u >>> 0x08).toUInt8,
    (u >>> 0x10).toUInt8,
    (u >>> 0x18).toUInt8,
  ])

def UInt64.toByteArrayLE (u : UInt64) : ByteArray :=
  ByteArray.mk (Array.mk [
    u.toUInt8,
    (u >>> 0x08).toUInt8,
    (u >>> 0x10).toUInt8,
    (u >>> 0x18).toUInt8,
    (u >>> 0x20).toUInt8,
    (u >>> 0x28).toUInt8,
    (u >>> 0x30).toUInt8,
    (u >>> 0x38).toUInt8,
  ])

@[simp, grind =]
theorem UInt64.toByteArrayLE_size (u : UInt64) :
    u.toByteArrayLE.size = 8 := by
  simp [toByteArrayLE, ByteArray.size]

namespace ByteArray

@[simp, grind =]
theorem size_emptyWithCapacity (n : Nat) :
    (ByteArray.emptyWithCapacity n).size = 0 := by constructor

def extend (ba : ByteArray) (n : Nat) (val : UInt8) : ByteArray :=
  n.fold (init := ba) fun _ _ ba => ba.push val

@[simp, grind =]
theorem extend_zero (ba : ByteArray) (val : UInt8) :
    ba.extend 0 val = ba := by
  simp [extend]

@[simp, grind =]
theorem extend_size (ba : ByteArray) (n : Nat) (val : UInt8) :
    (ba.extend n val).size = ba.size + n := by
  induction n
  case zero => simp
  case succ n h =>
    grind [Nat.fold_succ, size_push, extend]

@[simp, grind =]
theorem replicate_size (n : Nat) (v : UInt8) :
    (ByteArray.replicate n v).size = n := by
  simp [ByteArray.replicate, ByteArray.size]

@[inline]
def getD (ba : ByteArray) (i : Nat) (default : UInt8) : UInt8 :=
  if h : i < ba.size then ba[i] else default

/-- Interpret the bytes of a little-endian `ByteArray`
    as a `BitVec w` (byte 0 is the least significant). The width is in bits, so that
    a read of a known size has a literal width, which `bv_decide` requires. -/
def toBitVecLE (ba : ByteArray) (w : Nat) : BitVec w :=
  ba.toByteSlice.foldr (fun b acc => acc <<< 8 ||| b.toBitVec.setWidth w) 0

/-- The slice fold of a whole byte array stops at its end. -/
private theorem foldrM_loop_end {β : Type} (f : UInt8 → β → β) (ba : ByteArray) (i : Nat) (acc : β)
    (hi : ¬ i < ba.size) :
    ByteSlice.foldrM.loop (m := Id) (fun a b => pure (f a b)) ba.toByteSlice i acc = pure acc := by
  rw [ByteSlice.foldrM.loop]
  simp [ByteArray.toByteSlice, ByteSlice.size, ByteSlice.stop, ByteSlice.start, hi]

/-- One step of the slice fold of a whole byte array. -/
private theorem foldrM_loop_succ {β : Type} (f : UInt8 → β → β) (ba : ByteArray) (i : Nat) (acc : β)
    (hi : i < ba.size) :
    ByteSlice.foldrM.loop (m := Id) (fun a b => pure (f a b)) ba.toByteSlice i acc =
      ByteSlice.foldrM.loop (m := Id) (fun a b => pure (f a b)) ba.toByteSlice (i + 1)
        (f (ba[ba.size - 1 - i]'(by omega)) acc) := by
  rw [ByteSlice.foldrM.loop]
  simp [ByteArray.toByteSlice, ByteSlice.size, ByteSlice.stop, ByteSlice.start, hi,
    ByteSlice.instGetElemNatUInt8LtSize, ByteSlice.get, ByteSlice.byteArray]

/-- The slice fold of a whole byte array, from index `i` on, as the fold of a list. -/
private theorem foldrM_loop_toByteSlice {β : Type} (f : UInt8 → β → β) (ba : ByteArray) :
    ∀ (k i : Nat) (acc : β), ba.size - i = k →
    ByteSlice.foldrM.loop (m := Id) (fun a b => pure (f a b)) ba.toByteSlice i acc =
      (ba.data.toList.take k).foldr f acc := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    simp [foldrM_loop_end f ba i acc (by omega)]
    rfl
  | succ k ih =>
    intro i acc hk
    have hlt : k < ba.data.toList.length := by simp; omega
    rw [foldrM_loop_succ f ba i acc (by omega), ih (i + 1) _ (by omega),
      List.take_add_one, List.getElem?_eq_getElem hlt, List.foldr_append, Array.getElem_toList,
      ByteArray.getElem_eq_getElem_data]
    congr
    omega

/-- `toBitVecLE` is a fold over the bytes, from the most significant one. -/
theorem toBitVecLE_eq_foldr (ba : ByteArray) (w : Nat) :
    ba.toBitVecLE w =
      ba.data.toList.foldr (fun (b : UInt8) (acc : BitVec w) => acc <<< 8 ||| b.toBitVec.setWidth w)
        (0 : BitVec w) := by
  rw [ByteArray.toBitVecLE, ByteSlice.foldr, ByteSlice.foldrM, foldrM_loop_toByteSlice _ ba ba.size 0 0 (by omega)]
  simp [List.take_of_length_le]
  rfl

/-- The little-endian value of two bytes is zero iff both are. -/
theorem foldr_eq_zero_iff_2 (g : Fin 2 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 16) => acc <<< 8 ||| b.toBitVec.setWidth 16) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [Fin.succ_zero_eq_one, UInt8.toBitVec_ofNat]
  bv_decide

/-- The little-endian value of four bytes is zero iff all are. -/
theorem foldr_eq_zero_iff_4 (g : Fin 4 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 32) => acc <<< 8 ||| b.toBitVec.setWidth 32) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [UInt8.toBitVec_ofNat]
  bv_decide

/-- The little-endian value of eight bytes is zero iff all are. -/
theorem foldr_eq_zero_iff_8 (g : Fin 8 → UInt8) :
    (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 64) => acc <<< 8 ||| b.toBitVec.setWidth 64) 0
        = 0 ↔
      (List.ofFn g).any (· != 0) = false := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← UInt8.toBitVec_inj]
  simp only [UInt8.toBitVec_ofNat]
  bv_decide

/-- `toUInt64LE!` reads the same little-endian value as `toBitVecLE`. -/
theorem toUInt64LE_eq_foldr (g : Fin 8 → UInt8) :
    BitVec.ofNat 64 (ByteArray.mk (Array.ofFn g)).toUInt64LE!.toNat =
      (List.ofFn g).foldr (fun (b : UInt8) (acc : BitVec 64) => acc <<< 8 ||| b.toBitVec.setWidth 64)
        0 := by
  have hs : (ByteArray.mk (Array.ofFn g)).size = 8 := by simp only [ByteArray.size, Array.size_ofFn]
  simp only [ByteArray.toUInt64LE!, ByteArray.get!, hs, beq_self_eq_true, ite_true, List.ofFn_succ,
    List.ofFn_zero, List.foldr_cons, List.foldr_nil]
  simp only [getElem!_pos, Array.size_ofFn, Array.getElem_ofFn, Nat.reduceLT, Fin.reduceSucc,
    Fin.isValue, Fin.zero_eta,
    show (⟨1, by decide⟩ : Fin 8) = 1 from rfl, show (⟨2, by decide⟩ : Fin 8) = 2 from rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 from rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 from rfl, show (⟨5, by decide⟩ : Fin 8) = 5 from rfl,
    show (⟨6, by decide⟩ : Fin 8) = 6 from rfl, show (⟨7, by decide⟩ : Fin 8) = 7 from rfl]
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_ofNat]
  bv_decide

end ByteArray

/--
  Convert a hexadecimal digit character to its Nat value.
-/
def Char.hexValue? (c : Char) : Option Nat :=
  match c with
  | '0' => some 0
  | '1' => some 1
  | '2' => some 2
  | '3' => some 3
  | '4' => some 4
  | '5' => some 5
  | '6' => some 6
  | '7' => some 7
  | '8' => some 8
  | '9' => some 9
  | 'a' | 'A' => some 0xA
  | 'b' | 'B' => some 0xB
  | 'c' | 'C' => some 0xC
  | 'd' | 'D' => some 0xD
  | 'e' | 'E' => some 0xE
  | 'f' | 'F' => some 0xF
  | _ => none

/--
  Parse a sequence of hexadecimal digit characters into a Nat.
-/
def ByteArray.hexToNat? (str : ByteArray) : Option Nat := Id.run do
  let mut res := 0
  for h: i in 2...(str.size) do
    let hexValue := (Char.ofUInt8 (str[i]'(by simp [Membership.mem] at h; grind))).hexValue?
    if let some value := hexValue then
      res := value + (res <<< 4)
    else
      return none
  some res

private theorem List.dropWhile_head_false (p : α → Bool) (l : List α)
    (hl : List.dropWhile p l ≠ []) : p ((List.dropWhile p l).head hl) = false := by
  induction l <;> grind [List.dropWhile]

private theorem List.reverse_toArray_back {l : List α} (hl : l ≠ []) (h : 0 < l.reverse.toArray.size) :
    l.reverse.toArray.back h = l.head hl := by
  have hLen : 0 < l.length := List.ne_nil_iff_length_pos.mp hl
  grind

@[grind .]
theorem Array.back_popWhile {as : Array α} {p : α → Bool} (h : 0 < (as.popWhile p).size) :
    p ((as.popWhile p).back h) = false := by
  rcases as with ⟨as⟩
  have hKey : (Array.mk as).popWhile p = (List.dropWhile p as.reverse).reverse.toArray :=
    by rw [show Array.mk as = as.toArray from rfl, ← List.popWhile_toArray]
  have hNe : List.dropWhile p as.reverse ≠ [] := by
    intro heq; simp [hKey, heq] at h
  simp only [hKey, List.reverse_toArray_back hNe]
  exact List.dropWhile_head_false p as.reverse hNe

theorem Array.getElem?_popWhile_of_false {p : α → Bool} {as : Array α} {i : Nat}
    (hi : i < as.size) (hp : p (as[i]'hi) = false) :
    (as.popWhile p)[i]? = as[i]? := by
  fun_induction Array.popWhile <;> grind

theorem Array.reverse_singleton (a : α) :
    #[a].reverse = #[a] := by
  simp

theorem List.length_of_mapM_option_eq_some {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : l.length = r.length := by
  induction l generalizing r <;> grind [Option.bind_eq_some_iff]

theorem List.getElem?_of_mapM_option_eq_some {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) (i : Nat) : l[i]?.bind f = r[i]? := by
  induction l generalizing r i <;> grind [Option.bind_eq_some_iff]

theorem List.mapM_option_isSome {f : α → Option β} {l : List α}
    (h : ∀ a ∈ l, (f a).isSome) : ∃ r, l.mapM f = some r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    grind [ih (fun x hx => h x (by grind))]

@[grind →]
theorem Array.size_eq_of_mapM_eq_some (h : Array.mapM f l = some res) :
  l.size = res.size := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : List.mapM f l.toList with
  | none => simp [hm] at h
  | some r => grind [List.length_of_mapM_option_eq_some hm]

theorem Array.mapM_option_eq_some_implies {l : Array α} {res : Array β} (h : Array.mapM f l = some res) :
    ∀ i (h : i < res.size), f (l[i]'(by grind)) = some res[i] := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : List.mapM f l.toList with
  | none => simp [hm] at h
  | some r =>
    intro i hi
    grind [List.getElem?_of_mapM_option_eq_some hm i]

theorem Array.mapM_option_isSome {α : Type u} {β : Type v} {f : α → Option β}
    {l : Array α} (h : ∀ i (hi : i < l.size), (f l[i]).isSome) :
    ∃ r, l.mapM f = some r := by
  rw [Array.mapM_eq_mapM_toList]
  obtain ⟨r, hr⟩ := List.mapM_option_isSome (f := f) (l := l.toList)
    (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha; simpa using h i (by simpa using hi))
  exact ⟨r.toArray, by simp [hr]⟩

theorem Array.mapM_eq_some_iff_of_size_eq [Inhabited α] [Inhabited β] {a₁ : Array α} {a₂ : Array β} :
    a₁.size = a₂.size →
    (Array.mapM f a₁ = some a₂ ↔
    (∀ i, (hi : i < a₁.size) → f a₁[i]! = some a₂[i]!)) := by
  intro hsize
  constructor
  · grind [Array.mapM_option_eq_some_implies]
  · intro h
    have ⟨r, hr⟩ := Array.mapM_option_isSome (f := f) (l := a₁) (by grind)
    have hrsize := Array.size_eq_of_mapM_eq_some hr
    suffices r = a₂ by grind
    grind [Array.mapM_option_eq_some_implies]

theorem Array.exists_mapM_option_eq_some_iff {f : α → Option β} {l : Array α} :
    (∃ r, l.mapM f = some r) ↔ (∀ i (hi : i < l.size), ∃ v, f l[i] = some v) := by
  constructor
  · rintro ⟨r, hr⟩ i hi
    grind [Array.mapM_option_eq_some_implies hr i (by grind)]
  · intro h
    apply Array.mapM_option_isSome
    grind

namespace ForLean.List

theorem idxOf_getElem [DecidableEq α] {l : List α} (H : l.Nodup) (i : Nat) (h : i < l.length) :
    List.idxOf l[i] l = i := by
  induction l generalizing i <;> grind

end ForLean.List

section
open ForLean

@[simp, grind =]
theorem Array.getElem?_idxOf [DecidableEq α] {l : Array α} (h : l.idxOf x < l.size) :
    l[l.idxOf x]? = some x := by
  rcases l; grind

@[simp, grind =]
theorem Array.getElem_idxOf [DecidableEq α] {l : Array α} (h : l.idxOf x < l.size) :
    l[l.idxOf x] = x := by
  rcases l; grind

end

@[simp, grind =]
theorem Array.toList_erase [BEq α] (l : Array α) (a : α) :
    (l.erase a).toList = l.toList.erase a := by
  cases l; grind

theorem Array.singleton_getElem_append_extract_succ_eq {a : Array α} {k : Nat} (h : k < a.size) :
    #[a[k]] ++ a.extract (k + 1) a.size = a.extract k a.size := by
  cases a
  simp [←List.length_drop]

theorem Array.head_tail_if_firstElem_nonnull (as : Array α) :
    as[0]? = some head →
    ∃ tail, as = #[head] ++ tail := by
  intros
  have ⟨list⟩ := as
  cases list <;> simp_all <;> grind

theorem Array.erase_head_concat {α : Type} [BEq α] [LawfulBEq α] {arrayHead : α} {arrayTail} :
    (#[arrayHead] ++ arrayTail).erase arrayHead = arrayTail := by
  have ⟨list⟩ := arrayTail
  induction list <;> grind

theorem Nat.eq_iff_forall_lessthan :
    (∀ (i : Nat), i < n ↔ i < m) → n = m := by
  intros hi
  cases n
  case zero =>
    have := hi 0
    grind
  case succ i =>
    have := hi i
    have := hi (i + 1)
    grind

deriving instance DecidableEq for Except

/-- Peel a successful leading `PUnit` statement off a `do` block. -/
theorem Except.ok_of_bind_ok {ε α : Type} {x : Except ε PUnit}
    {f : PUnit → Except ε α} {a : α} (h : (x >>= f) = .ok a) :
    f ⟨⟩ = .ok a := by
  cases x with
  | ok u => cases u; simpa [bind, Except.bind] using h
  | error e => simp [bind, Except.bind] at h

/-- Peel the leading `PUnit` statement off a `do` block: it succeeded. -/
theorem Except.ok_left_of_bind_ok {ε α : Type} {x : Except ε PUnit}
    {f : PUnit → Except ε α} {a : α} (h : (x >>= f) = .ok a) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error e => simp [bind, Except.bind] at h

/-- Remove an existential binder over `PUnit`. -/
theorem exists_punit {p : PUnit → Prop} :
    (∃ u, p u) ↔ p PUnit.unit :=
  ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩


@[simp, grind =]
theorem Std.ExtHashSet.filter_empty {α : Type} [Hashable α] [BEq α] [LawfulBEq α] (f : α → Bool) :
    (∅ : Std.ExtHashSet α).filter f = ∅ := by
  grind

theorem Std.ExtHashSet.filter_erase_eq {α : Type} [Hashable α] [BEq α] [LawfulBEq α]
    (s : Std.ExtHashSet α) (a : α) (f : α → Bool) :
    (s.erase a).filter f = (s.filter f).erase a := by
  grind

theorem Std.ExtHashSet.filter_insert_eq_of_true_eq {α : Type} [Hashable α] [BEq α] [LawfulBEq α]
    (s : Std.ExtHashSet α) (a : α) (f : α → Bool) :
    f a = true →
    (s.insert a).filter f = (s.filter f).insert a := by
  grind

theorem Std.ExtHashSet.filter_insert_eq_of_false_eq {α : Type} [Hashable α] [BEq α] [LawfulBEq α]
    (s : Std.ExtHashSet α) (a : α) (f : α → Bool) :
    f a = false →
    (s.insert a).filter f = s.filter f := by
  intro h
  ext; grind

theorem Std.ExtHashSet.insertMany_list_insert_comm [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α] [BEq α] [LawfulBEq α]
    (s : Std.ExtHashSet α) (a : α) (l : List α) :
    (s.insert a).insertMany l = (s.insertMany l).insert a := by
  ext; grind

theorem Std.ExtHashSet.insertMany_empty_eq_ofList [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α] [BEq α] [LawfulBEq α]
    (l : List α) :
    (∅ : Std.ExtHashSet α).insertMany l = Std.ExtHashSet.ofList l := by
  ext; grind

/--
  A version of `Std.HashMap.keys.for` that also passes to the given function a proof
  that the key exists in the map.
  It is currently not as efficient as it could be, as we check dynamically that the key is
  indeed in the map (although it should always be the case). This could be improved by
  modifying the `Std.HashMap` implementation to pass such proof statically.
-/
def Std.HashMap.forKeysDepM [BEq α] [Hashable α] {m : Type w → Type w'} [Monad m]
    (b : Std.HashMap α β) (f : ∀ (a : α), a ∈ b → m PUnit) : m PUnit :=
  b.forM (fun k v => do if h : k ∈ b then f k (by grind))

/-- Unpack a successful `Except` bind into the success of both steps. -/
theorem Except.bind_eq_ok {ε : Type u} {α β : Type v} {x : Except ε α} {f : α → Except ε β}
    {b : β} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem Except.eq_ok_of_mapError_eq_ok {ε ε' : Type u} {α : Type v} {f : ε → ε'}
    {x : Except ε α} {a : α} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

/-- A loop over a list in `Except` that succeeds ran its body successfully on every element. -/
theorem List.forM_except_ok {ε : Type u} {α : Type v} {l : List α} {f : α → Except ε PUnit}
    (h : forM l f = .ok ⟨⟩) : ∀ a ∈ l, f a = .ok ⟨⟩ := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.forM_cons, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i hb
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact ih h a ha

/--
A `for` loop over a list in `Except` that carries no state and never breaks, if it succeeds,
establishes for every element what each of its successful steps establishes.
-/
theorem List.forIn_except_ok {ε : Type u} {α : Type v} {l : List α}
    {f : α → PUnit → Except ε (ForInStep PUnit)} (P : α → Prop)
    (hf : ∀ a s, f a ⟨⟩ = .ok s → s = .yield ⟨⟩ ∧ P a)
    (h : forIn l ⟨⟩ f = .ok ⟨⟩) : ∀ a ∈ l, P a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forIn_cons, Except.bind_eq_ok] at h
    grind

/-- `List.forIn_except_ok` for a loop over the range `[0:n]`. -/
theorem Std.Legacy.Range.forIn_except_ok {ε : Type u} {n : Nat}
    {f : Nat → PUnit → Except ε (ForInStep PUnit)} (P : Nat → Prop)
    (hf : ∀ a s, f a ⟨⟩ = .ok s → s = .yield ⟨⟩ ∧ P a)
    (h : forIn [0:n] ⟨⟩ f = .ok ⟨⟩) : ∀ i < n, P i := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  intro i hi
  exact List.forIn_except_ok P hf h i (by simp [List.mem_range'_1]; omega)

/-- A `forKeysDepM` in `Except` that succeeds ran its body successfully on every key. -/
theorem Std.HashMap.forKeysDepM_except_ok [BEq α] [Hashable α] [LawfulBEq α] {ε : Type}
    {b : Std.HashMap α β} {f : ∀ (a : α), a ∈ b → Except ε PUnit}
    (h : b.forKeysDepM f = .ok ⟨⟩) (k : α) (hk : k ∈ b) : f k hk = .ok ⟨⟩ := by
  simp only [Std.HashMap.forKeysDepM] at h
  rw [Std.HashMap.forM_eq_forM, Std.HashMap.forM_eq_forM_toList] at h
  have hMem : (k, b[k]) ∈ b.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (Std.HashMap.getElem?_eq_some_getElem hk)
  simpa [hk] using List.forM_except_ok h (k, b[k]) hMem

section ranges

open Std

@[grind=]
theorem mem_range_nat (i: Nat) (r: Rco Nat) : (i ∈ r) ↔ r.lower ≤ i ∧ i < r.upper := by
  simp only [Membership.mem]

end ranges


/-!
  This section adapts the standard library's `Array.isEqv` to also provide a proof
  that the elements being related are members of their relative arrays. This
  allows us to define `Attribute.instDecidableEq` in a somewhat compositional way.
-/

namespace Array

@[specialize]
def isEqvAux' (xs ys : Array α) (hsz : xs.size = ys.size) (p : (x: α) → (y : α) → x ∈ xs → y ∈ ys → Bool) :
    ∀ (i : Nat) (_ : i ≤ xs.size), Bool
  | 0, _ => true
  | i+1, h =>
    p xs[i] (ys[i]'(hsz ▸ h)) (by grind) (by grind) && isEqvAux' xs ys hsz p i (Nat.le_trans (Nat.le_add_right i 1) h)

@[inline] def isEqv' (xs ys : Array α) (p : (x: α) → (y : α) → x ∈ xs → y ∈ ys → Bool) : Bool :=
  if h : xs.size = ys.size then
    isEqvAux' xs ys h p xs.size (Nat.le_refl xs.size)
  else
    false

private theorem rel_of_isEqvAux'  {xs ys : Array α}
    {r : (x: α) → (y : α) → x ∈ xs → y ∈ ys → Bool} (hsz : xs.size = ys.size) {i : Nat} (hi : i ≤ xs.size)
    (heqv : Array.isEqvAux' xs ys hsz r i hi)
    {j : Nat} (hj : j < i) : r xs[j] ys[j] (by grind) (by grind) := by
  induction i with
  | zero => omega
  | succ i ih => simp only [Array.isEqvAux', Bool.and_eq_true] at heqv; grind

private theorem isEqvAux'_of_rel {xs ys : Array α}
    {r : (x: α) → (y : α) → x ∈ xs → y ∈ ys → Bool} (hsz : xs.size = ys.size) {i : Nat} (hi : i ≤ xs.size)
    (w : ∀ j, (hj : j < i) → r xs[j] ys[j] (by grind) (by grind)) : Array.isEqvAux' xs ys hsz r i hi := by
  induction i with
  | zero => simp [Array.isEqvAux']
  | succ i ih =>
    simp only [isEqvAux', Bool.and_eq_true]
    exact ⟨w i (Nat.lt_add_one i), ih _ fun j hj => w j (Nat.lt_add_right 1 hj)⟩

private theorem rel_of_isEqv'  {xs ys : Array α} {r : (x: α) → (y : α) → x ∈ xs → y ∈ ys → Bool} :
    Array.isEqv' xs ys r → ∃ h : xs.size = ys.size, ∀ (i : Nat) (h' : i < xs.size), r (xs[i]) (ys[i]'(h ▸ h')) (by grind) (by grind) := by
  simp only [isEqv']
  split <;> rename_i h
  · exact fun h' => ⟨h, fun i => rel_of_isEqvAux' h (Nat.le_refl ..) h'⟩
  · intro; contradiction

theorem isEqv'_iff_rel {xs ys : Array α} {r} :
    Array.isEqv' xs ys r ↔
      ∃ h : xs.size = ys.size, ∀ (i : Nat) (h' : i < xs.size), r (xs[i]) (ys[i]'(h ▸ h')) (by grind) (by grind) :=
  ⟨rel_of_isEqv', fun ⟨h, w⟩ => by
    simp only [isEqv', ← h, ↓reduceDIte]
    exact isEqvAux'_of_rel h (by simp [h]) w⟩

theorem isEqv'_decide_iff_eq {xs ys : Array α} (inst: (x y : α) → x ∈ xs → y ∈ ys → Decidable (x = y)) :
    Array.isEqv' xs ys (fun x y hx hy => @decide _ (inst x y hx hy)) ↔  xs = ys := by
  grind [isEqv'_iff_rel]

public def instDecidabelEq' (xs ys : Array α) (inst: (x y : α) → x ∈ xs → y ∈ ys → Decidable (x = y)) :
    Decidable (xs = ys) :=
  if h : Array.isEqv' xs ys (fun x y hx hy => @decide _ (inst x y hx hy)) then
    .isTrue ((isEqv'_decide_iff_eq inst).mp h)
  else
    .isFalse (by grind [isEqv'_iff_rel])

end Array

namespace BitVec

@[grind =]
theorem saddOverflow_comm {w : Nat} (x y : BitVec w) :
    x.saddOverflow y = y.saddOverflow x := by
  grind [BitVec.saddOverflow]

@[grind =]
theorem uaddOverflow_comm {w : Nat} (x y : BitVec w) :
    x.uaddOverflow y = y.uaddOverflow x := by
  grind [BitVec.uaddOverflow]

@[grind =]
theorem smulOverflow_comm {w : Nat} (x y : BitVec w) :
    x.smulOverflow y = y.smulOverflow x := by
  grind [BitVec.smulOverflow]

@[grind =]
theorem umulOverflow_comm {w : Nat} (x y : BitVec w) :
    x.umulOverflow y = y.umulOverflow x := by
  grind [BitVec.umulOverflow]

/-- The unsigned product overflows exactly when the high half of the full product is not zero, as
LLVM's lowering of `G_UMULO` checks it. -/
theorem umulOverflow_iff_not_extractLsb' {w : Nat} (x y : BitVec w) :
    x.umulOverflow y =
      (extractLsb' w w (setWidth (w + w) x * setWidth (w + w) y) != 0#w) := by
  have hx := x.isLt
  have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ w * 2 ^ w := Nat.mul_lt_mul'' hx hy
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdiv : x.toNat * y.toNat / 2 ^ w < 2 ^ w := Nat.div_lt_of_lt_mul hp
  simp [umulOverflow, ge_iff_le, Lean.Grind.bne_eq_decide_not_eq,
    ← toNat_inj, extractLsb'_toNat, toNat_mul, toNat_setWidth, Nat.mul_mod_mod,
    Nat.mod_mul_mod,
    Nat.mod_eq_of_lt (show x.toNat * y.toNat < 2 ^ (w + w) by rw [Nat.pow_add]; exact hp),
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv, toNat_ofNat, Nat.zero_mod,
    Nat.div_eq_zero_iff_lt hpos, Nat.not_lt]


/-- A value of `w + w` bits is the sign extension of its low half exactly when its high half is
the low half shifted down arithmetically by `w - 1`, which is `w` copies of its sign bit. -/
theorem extractLsb'_eq_sshiftRight_setWidth_iff {w : Nat} (hw : 0 < w) (x : BitVec (w + w)) :
    x.extractLsb' w w = (x.setWidth w).sshiftRight (w - 1) ↔
      x = (x.setWidth w).signExtend (w + w) := by
  constructor
  · intro h
    ext i hi
    rw [getElem_signExtend]
    by_cases hlt : i < w
    · simp [hlt, getLsbD_eq_getElem hi]
    · have hbit := congrArg (fun v : BitVec w => v.getLsbD (i - w)) h
      simp [show i - w < w by omega, show w + (i - w) = i by omega] at hbit
      simp only [← getLsbD_eq_getElem, hbit, getLsbD_sshiftRight, show ¬w ≤ i - w by omega,
        decide_false, Bool.not_false, show w - 1 + (i - w) = i - 1 by omega, getLsbD_setWidth,
        msb_setWidth, hw, decide_true, Bool.true_and, show ¬i < w by omega, ↓reduceDIte,
        ite_eq_right_iff]
      by_cases hiw : i = w
      · simp [hiw, show w - 1 < w by omega]
      · simp [show ¬ i - 1 < w by omega]
  · intro h
    ext i hi
    have hbit := congrArg (fun v : BitVec (w + w) => v.getLsbD (w + i)) h
    simp only [getLsbD_signExtend, msb_setWidth, getLsbD_setWidth] at hbit
    simp only [← getLsbD_eq_getElem, getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      getLsbD_sshiftRight, show ¬w ≤ i by omega, decide_false, Bool.not_false, getLsbD_setWidth,
      msb_setWidth, hw]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [hw, show w - 1 < w by omega] using hbit
    · simpa [show  ¬ (w + i < w) by omega, show ¬ (w - 1 + i < w) by omega,
        hw, show w + i < w + w by omega] using hbit

theorem eq_signExtend_setWidth_iff {w : Nat} (hw : 0 < w) (p : BitVec (w + w)) :
    p = (p.setWidth w).signExtend (w + w) ↔
      -2 ^ (w - 1) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1) := by
  constructor
  · intro h
    rw [h, toInt_signExtend_of_le (by omega)]
    exact ⟨le_toInt _, toInt_lt⟩
  · intro ⟨hlo, hhi⟩
    simp only [← toInt_inj]
    rw [toInt_signExtend_of_le (by omega), toInt_setWidth, eq_comm,
      Int.bmod_eq_iff (Nat.two_pow_pos w)]
    have hpow : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    and_intros
    · simp_all
    · simp_all
      omega
    · rw [toInt_eq_toNat_cond]
      split
      · simp
      · have hsub : (p.toNat : Int) - ↑((2 : Nat) ^ (w + w)) - ↑p.toNat = -↑((2 : Nat) ^ (w + w)) := by omega
        rw [hsub, Int.dvd_neg]
        exact Int.natCast_dvd_natCast.mpr ⟨2 ^ w, by rw [Nat.pow_add]⟩

/-- The signed product overflows exactly when the high half of the full product is not the sign
extension of its low half, as LLVM's lowering of `G_SMULO` checks it. -/
theorem smulOverflow_iff_not_extractLsb' {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.smulOverflow y =
      (extractLsb' w w (signExtend (w + w) x * signExtend (w + w) y) !=
        (x * y).sshiftRight (w - 1)) := by
  have hint : (signExtend (w + w) x * signExtend (w + w) y).toInt = x.toInt * y.toInt := by
    have h1 := @toInt_mul_toInt_le w x y
    have h2 := @le_toInt_mul_toInt w x y
    have hpow : ((2 ^ (w + w) : Nat) : Int) = 4 * 2 ^ (w * 2 - 2) := by
      rw [show w + w = (w * 2 - 2) + 2 by omega]; simp [Int.pow_succ]; omega
    have hpos : (0 : Int) < 2 ^ (w * 2 - 2) := Int.pow_pos (by decide)
    rw [toInt_mul, toInt_signExtend_of_le (by omega), toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  have hmul : x * y = setWidth w (signExtend (w + w) x * signExtend (w + w) y) := by
    rw [← toInt_inj, ← signExtend_eq_setWidth_of_le _ (by omega),
      toInt_signExtend_eq_toInt_bmod_of_le _ (by omega), hint, toInt_mul]
  simp only [smulOverflow, hmul, Lean.Grind.bne_eq_decide_not_eq, ← Bool.decide_or,
    extractLsb'_eq_sshiftRight_setWidth_iff hw, eq_signExtend_setWidth_iff hw, hint,
    decide_eq_decide]
  omega

/-- An unsigned add overflows exactly when its sum is less than the right operand. -/
theorem uaddOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.uaddOverflow y = (x + y).ult y := by
  simp only [uaddOverflow, ult_eq_decide, toNat_add, Nat.add_mod_eq_ite, toNat_mod_cancel]
  split <;> simp only [ge_iff_le, decide_eq_decide] <;> omega

/--
An unsigned add overflows exactly when its sum is less than the left operand.

As in LLVM, `g_uaddo` compares the sum with the right operand and `g_uadde` with the left one.
Either works, because a sum that wraps around is less than both operands.
-/
theorem uaddOverflow_eq_ult_left {w : Nat} (x y : BitVec w) : x.uaddOverflow y = (x + y).ult x := by
  rw [uaddOverflow_comm, uaddOverflow_eq_ult, BitVec.add_comm]

/-- Every `BitVec 1` is a `Bool`. -/
theorem exists_eq_ofBool (c : BitVec 1) : ∃ b, c = ofBool b :=
  ⟨c.getLsbD 0, by simpa using c.setWidth_one⟩

/-- `x + y + b` carries exactly when `x + y` carries, or adding `b` to it carries. -/
theorem carry_eq_uaddOverflow_or {w : Nat} (hw : 0 < w) (x y : BitVec w) (b : Bool) :
    carry w x y b = (x.uaddOverflow y || (x + y).uaddOverflow ((ofBool b).setWidth w)) := by
  have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hw); have := Bool.toNat_le b
  simp (disch := omega) only [carry_width, uaddOverflow, toNat_add, toNat_setWidth, toNat_ofBool,
    Nat.mod_eq_of_lt, Nat.add_mod_eq_ite]
  split <;> simp only [ge_iff_le, ← Bool.decide_or, decide_eq_decide] <;> omega

/-- Adding a carry-in `b` overflows exactly when `b` is set and the result is zero. -/
theorem uaddOverflow_setWidth_ofBool {w : Nat} (hw : 0 < w) (x : BitVec w) (b : Bool) :
    x.uaddOverflow ((ofBool b).setWidth w) = (x + (ofBool b).setWidth w == 0#w && b) := by
  cases b
  · simp [uaddOverflow, x.isLt]
  · simp only [uaddOverflow, Bool.beq_eq_decide_eq, ← toNat_inj, toNat_add, toNat_setWidth,
      toNat_ofBool, Bool.toNat_true, Nat.one_mod_two_pow hw, Nat.add_mod_eq_ite, toNat_mod_cancel,
      toNat_ofNat, Nat.zero_mod, Bool.and_true, decide_eq_decide]
    split <;> omega

/-- An unsigned sub `x - y` borrows exactly when the result is greater than `x`. -/
theorem usubOverflow_eq_ult_sub {w : Nat} (x y : BitVec w) : x.usubOverflow y = x.ult (x - y) := by
  have := y.isLt
  simp only [usubOverflow, ult_eq_decide, decide_eq_decide]
  by_cases h : y.toNat ≤ x.toNat
  · rw [toNat_sub_of_le (le_def.mpr h)]; omega
  · rw [toNat_sub_of_lt (lt_def.mpr (by omega))]; omega

/--
`x - y - b` borrows when `x < y + b`, compared in `w + 1` bits. This happens exactly when `x - y`
borrows, or subtracting `b` from it borrows.
-/
theorem ult_setWidth_add_ofBool {w : Nat} (hw : 0 < w) (x y : BitVec w) (b : Bool) :
    (x.setWidth (w + 1)).ult (y.setWidth (w + 1) + (ofBool b).setWidth (w + 1)) =
      (x.usubOverflow y || (x - y).usubOverflow ((ofBool b).setWidth w)) := by
  have := x.isLt; have := y.isLt; have := Bool.toNat_le b
  have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hw)
  simp (disch := omega) only [ult_eq_decide, usubOverflow, toNat_add, toNat_setWidth, toNat_ofBool,
    Nat.pow_succ, Nat.mod_eq_of_lt]
  by_cases h : y.toNat ≤ x.toNat
  · rw [toNat_sub_of_le (le_def.mpr h)]; simp only [← Bool.decide_or, decide_eq_decide]; omega
  · rw [toNat_sub_of_lt (lt_def.mpr (by omega))]; simp only [← Bool.decide_or, decide_eq_decide]; omega

/-- Subtracting a borrow-in `b` from `x` borrows exactly when `b` is set and `x` is zero. -/
theorem usubOverflow_setWidth_ofBool {w : Nat} (hw : 0 < w) (x : BitVec w) (b : Bool) :
    x.usubOverflow ((ofBool b).setWidth w) = (x == 0#w && b) := by
  cases b <;> simp [usubOverflow, Bool.beq_eq_decide_eq, ← toNat_inj, Nat.one_mod_two_pow hw]

/--
The carry into bit `start + i` of `x + y` is the carry into bit `i` of their bits from `start` on.
-/
theorem carry_add_eq_carry_extractLsb' {w start len i : Nat} (h : i ≤ len) (x y : BitVec w)
    (c : Bool) :
    carry (start + i) x y c =
      carry i (x.extractLsb' start len) (y.extractLsb' start len) (carry start x y c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, carry_succ, carry_succ, ih (by omega)]
    simp [show i < len by omega]

/-- The carry into bit `w` of a sum is the overflow of the sum of the low `w` bits. -/
theorem carry_eq_uaddOverflow_setWidth {v w : Nat} (x y : BitVec v) :
    carry w x y false = (x.setWidth w).uaddOverflow (y.setWidth w) := by
  simp only [carry, uaddOverflow, toNat_setWidth, Bool.toNat_false, Nat.add_zero]

/-- The bits of `x + y` from `start` on are the sum of those bits and of the carry into `start`. -/
theorem extractLsb'_add_eq_add_carry {w start len : Nat} (h : start + len ≤ w) (x y : BitVec w) :
    (x + y).extractLsb' start len =
      x.extractLsb' start len + y.extractLsb' start len +
        (ofBool (carry start x y false)).setWidth len := by
  ext i hi
  rw [getElem_add_add_bool hi, getElem_extractLsb', getLsbD_add (by omega),
    carry_add_eq_carry_extractLsb' (Nat.le_of_lt hi)]
  simp [getElem_extractLsb']

/-- The high half of `x + y` adds the high halves and the carry of the low halves. -/
theorem add_eq_append {w : Nat} (x y : BitVec (w + w)) :
    x + y =
      (x.extractLsb' w w + y.extractLsb' w w +
        (ofBool ((x.setWidth w).uaddOverflow (y.setWidth w))).setWidth w) ++
      (x.setWidth w + y.setWidth w) := by
  rw [← extractLsb'_append_extractLsb' (x := x + y), extractLsb'_add_eq_add_carry (by omega),
    carry_eq_uaddOverflow_setWidth, ← setWidth_eq_extractLsb' (by omega),
    setWidth_add _ _ (by omega)]

/-- Adding `y` back to `x - y` overflows exactly when `x - y` borrows. -/
theorem uaddOverflow_sub_self {w : Nat} (x y : BitVec w) :
    (x - y).uaddOverflow y = x.usubOverflow y := by
  rw [uaddOverflow_eq_ult, BitVec.sub_add_cancel, usubOverflow_eq, ult_eq_decide_lt]

/-- The high half of `x - y` subtracts the high halves and the borrow of the low halves. -/
theorem sub_eq_append {w : Nat} (x y : BitVec (w + w)) :
    x - y =
      (x.extractLsb' w w - y.extractLsb' w w -
        (ofBool ((x.setWidth w).usubOverflow (y.setWidth w))).setWidth w) ++
      (x.setWidth w - y.setWidth w) := by
  -- Adding `y` back to the right side gives `x`, so the low half carries where it borrowed.
  rw [eq_comm, eq_sub_iff_add_eq, add_eq_append, extractLsb'_append_eq_left,
    setWidth_append_eq_right, uaddOverflow_sub_self, sub_add_cancel]
  -- The borrow and the high half of `y` are subtracted and added back.
  rw [sub_sub, BitVec.add_assoc, sub_add_cancel, setWidth_eq_extractLsb' (by omega),
    extractLsb'_append_extractLsb']

@[veir_bv_normalize]
theorem udiv_one_shl {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂) :
    x / 1#w₁ <<< k = x >>> k := by
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', ← BitVec.twoPow_eq]
  rcases Nat.lt_or_ge k.toNat w₁ with hk | hk
  · exact BitVec.udiv_twoPow_eq_of_lt hk
  · have htw : BitVec.twoPow w₁ k.toNat = 0#w₁ := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_twoPow_of_le hk, BitVec.toNat_ofNat, Nat.zero_mod])
    rw [htw, BitVec.udiv_zero, BitVec.ushiftRight_eq_zero hk]

/-- The heterogeneous-width variant of `toInt_sshiftRight'`, which is only stated for a shift
    amount of the same width as the shifted value. -/
theorem toInt_sshiftRight'' {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂) :
    (x.sshiftRight' k).toInt = x.toInt >>> k.toNat := by
  simp

/-- An exact `sdiv` by a power of two (i.e. one where the dividend has no fractional part to
    round, witnessed by `x.smod (2^k) = 0`) agrees with the arithmetic shift `x.sshiftRight' k`.
    `k` must leave room for a sign bit (`k.toNat + 1 < w`, i.e. `2^k` isn't `x`'s own `intMin`),
    matching the range for which `sdiv_exact_by_pow2_pattern` applies. -/
@[veir_bv_normalize_post]
theorem sdiv_one_shl_of_smod_eq_zero {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hk : k.toNat + 1 < w₁) (h : x.smod ((1#w₁) <<< k) = 0#w₁) :
    x.sdiv ((1#w₁) <<< k) = x.sshiftRight' k := by
  have hy : ((1#w₁) <<< k).toInt = ((2 ^ k.toNat : Nat) : Int) := by
    rw [BitVec.shiftLeft_eq', ← BitVec.twoPow_eq, BitVec.toInt_twoPow, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact (Int.natCast_pow 2 k.toNat).symm
  apply BitVec.eq_of_toInt_eq
  have hsmod : x.toInt.fmod ((1#w₁) <<< k).toInt = 0 := by
    rw [← BitVec.toInt_smod, h, BitVec.toInt_zero]
  rw [hy] at hsmod
  rw [BitVec.toInt_sdiv, toInt_sshiftRight'', hy]
  have hnn : (0 : Int) ≤ ((2 ^ k.toNat : Nat) : Int) := Int.natCast_nonneg _
  rw [Int.fmod_eq_emod_of_nonneg _ hnn] at hsmod
  have hdvd : ((2 ^ k.toNat : Nat) : Int) ∣ x.toInt := Int.dvd_of_emod_eq_zero hsmod
  rw [Int.tdiv_eq_ediv_of_dvd hdvd, ← Int.shiftRight_eq_div_pow]
  have hcancel := BitVec.toInt_bmod_cancel (x.sshiftRight' k)
  rwa [toInt_sshiftRight''] at hcancel

/-- The `toInt` of a negated power of two. Unlike `toInt_twoPow`, this needs no case split on
    whether `2^k` is itself `intMin`: negating `intMin` wraps back to `intMin` (`neg_intMin`),
    whose `toInt` is `-2^(w-1)`, i.e. exactly `-2^k` at that boundary too. -/
theorem toInt_neg_one_shl {w₁ w₂ : Nat} (k : BitVec w₂) (hk : k.toNat < w₁) :
    (-((1#w₁) <<< k)).toInt = -((2 ^ k.toNat : Nat) : Int) := by
  have hle : 2 ^ k.toNat ≤ 2 ^ (w₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : 2 ^ k.toNat < 2 ^ w₁ := Nat.pow_lt_pow_right (by omega) hk
  have h2 : 2 ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hy : ((1#w₁) <<< k).toNat = 2 ^ k.toNat := by
    rw [BitVec.shiftLeft_eq', ← BitVec.twoPow_eq, BitVec.toNat_twoPow_of_lt hk]
  obtain ⟨q, hq⟩ := Nat.le.dest (Nat.le_of_lt hlt)
  have hsubval : 2 ^ w₁ - 2 ^ k.toNat = q := by omega
  have hneg : (-((1#w₁) <<< k)).toNat = q := by
    rw [BitVec.toNat_neg, hy, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w₁) (Nat.two_pow_pos k.toNat)),
      hsubval]
  have hcond : ¬ (2 * (-((1#w₁) <<< k)).toNat < 2 ^ w₁) := by rw [hneg]; omega
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_right hcond, hneg]
  omega

/-- Negative-divisor analogue of `sdiv_one_shl_of_smod_eq_zero`: an exact `sdiv` by `-2^k` agrees
    with the negated arithmetic shift. No bound relating `k` to `w` is needed beyond `k < w`
    (unlike the positive-divisor version): `-2^(w-1)` is itself a valid divisor, since negating
    it wraps back to itself. -/
@[veir_bv_normalize_post]
theorem sdiv_neg_one_shl_of_smod_eq_zero {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hk : k.toNat < w₁) (h : x.smod (-((1#w₁) <<< k)) = 0#w₁) :
    x.sdiv (-((1#w₁) <<< k)) = -(x.sshiftRight' k) := by
  apply BitVec.eq_of_toInt_eq
  have hsmod : x.toInt.fmod (-((2 ^ k.toNat : Nat) : Int)) = 0 := by
    have hcong := congrArg BitVec.toInt h
    rwa [BitVec.toInt_smod, toInt_neg_one_shl k hk, BitVec.toInt_zero] at hcong
  have hdvd : ((2 ^ k.toNat : Nat) : Int) ∣ x.toInt :=
    Int.neg_dvd.mp (Int.dvd_of_fmod_eq_zero hsmod)
  rw [BitVec.toInt_sdiv, toInt_neg_one_shl k hk, Int.tdiv_neg,
    Int.tdiv_eq_ediv_of_dvd hdvd, ← Int.shiftRight_eq_div_pow,
    BitVec.toInt_neg, toInt_sshiftRight'']

/-! ### Comparisons of `toInt` with integer constants

`bv_decide` does not see `Int` facts such as `-2048 ≤ x.toInt`. When the constant `c` is
representable in `w` bits (the side conditions, which `veir_bv_normalize` discharges for literals), such a
comparison is a signed bit-vector comparison with `BitVec.ofInt w c`. -/

section toInt

variable {w : Nat} {x : BitVec w} {c : Int}

/-- `toInt_ofInt_eq_self` with the width condition as an instance, which `simp` synthesizes for a
literal width. -/
theorem toInt_ofInt_eq_self' [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    (BitVec.ofInt w c).toInt = c :=
  BitVec.toInt_ofInt_eq_self (Nat.pos_of_neZero w) h₁ h₂

@[veir_bv_normalize]
theorem le_toInt_iff_sle [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    c ≤ x.toInt ↔ (BitVec.ofInt w c).sle x := by
  rw [BitVec.sle_iff_toInt_le, toInt_ofInt_eq_self' h₁ h₂]

@[veir_bv_normalize]
theorem lt_toInt_iff_slt [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    c < x.toInt ↔ (BitVec.ofInt w c).slt x := by
  rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_eq_self' h₁ h₂]

@[veir_bv_normalize]
theorem toInt_le_iff_sle [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    x.toInt ≤ c ↔ x.sle (BitVec.ofInt w c) := by
  rw [BitVec.sle_iff_toInt_le, toInt_ofInt_eq_self' h₁ h₂]

@[veir_bv_normalize]
theorem toInt_lt_iff_slt [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    x.toInt < c ↔ x.slt (BitVec.ofInt w c) := by
  rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_eq_self' h₁ h₂]

@[veir_bv_normalize]
theorem toInt_eq_iff_eq_ofInt [NeZero w] (h₁ : -2 ^ (w - 1) ≤ c) (h₂ : c < 2 ^ (w - 1)) :
    x.toInt = c ↔ x = BitVec.ofInt w c := by
  rw [← BitVec.toInt_inj, toInt_ofInt_eq_self' h₁ h₂]

end toInt

end BitVec

/-- The Hacker's-Delight bias/shift identity underlying `sdiv_by_pow2_pattern`: truncating
    division by a positive `p` equals floor division of the dividend biased by `p - 1` when the
    dividend is negative (so the floor rounds toward zero instead of toward `-∞`). -/
theorem Int.tdiv_eq_ediv_add_of_pos {a p : Int} (hp : 0 < p) :
    a.tdiv p = (a + (if a < 0 then p - 1 else 0)) / p := by
  have hpne : p ≠ 0 := by omega
  rw [Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hp]
  by_cases ha : a < 0
  · rw [ite_eq_left ha]
    by_cases hdvd : p ∣ a
    · rw [ite_eq_left (Or.inr hdvd)]
      obtain ⟨q, hq⟩ := hdvd
      subst hq
      have hrw : p * q + (p - 1) = (p - 1) + q * p := by
        rw [Int.mul_comm q p, Int.add_comm]
      rw [hrw, Int.add_mul_ediv_right (p - 1) q hpne]
      have h1 : (0:Int) ≤ p - 1 := by omega
      have h2 : p - 1 < p := by omega
      rw [Int.ediv_eq_zero_of_lt h1 h2, Int.mul_ediv_cancel_left q hpne]
      omega
    · have hnotor : ¬ (0 ≤ a ∨ p ∣ a) := fun h => h.elim (fun h0 => absurd h0 (by omega)) hdvd
      rw [ite_eq_right hnotor]
      have hr : a % p + a / p * p = a := Int.emod_add_ediv_mul a p
      have hr0 : 0 ≤ a % p := Int.emod_nonneg a hpne
      have hrlt : a % p < p := Int.emod_lt_of_pos a hp
      have hrne : a % p ≠ 0 := fun h => hdvd (Int.dvd_of_emod_eq_zero h)
      have key : a + (p - 1) = (a % p - 1) + (a / p + 1) * p := by
        have expand : (a / p + 1) * p = a / p * p + p := by
          rw [Int.add_mul, Int.one_mul]
        rw [expand]
        omega
      rw [key, Int.add_mul_ediv_right (a % p - 1) (a / p + 1) hpne]
      have h1 : (0:Int) ≤ a % p - 1 := by omega
      have h2 : a % p - 1 < p := by omega
      rw [Int.ediv_eq_zero_of_lt h1 h2]
      simp
  · have haux : 0 ≤ a ∨ p ∣ a := Or.inl (by omega)
    rw [ite_eq_right ha, ite_eq_left haux, Int.add_zero, Int.add_zero]

/-- A shifted-in-from-the-left all-ones mask (`(2^w - 1) >>> (w - k)`, i.e. the top `w - k` bits
    of `allOnes w` cleared) is exactly the `k`-bit all-ones mask `2^k - 1`. Used to compute the
    Hacker's-Delight sign-extension bias as a plain arithmetic shift. -/
theorem Nat.shiftRight_two_pow_sub_one {w k : Nat} (hk : k < w) :
    (2 ^ w - 1) >>> (w - k) = 2 ^ k - 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hsplit : w - k + k = w := by omega
  have hpow : 2 ^ (w - k) * 2 ^ k = 2 ^ w := by
    rw [← Nat.pow_add, hsplit]
  have hle : 2 ^ (w - k) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hge2 : 1 ≤ 2 ^ (w - k) := Nat.one_le_two_pow
  have heq : 2 ^ w - 1 = 2 ^ (w - k) * (2 ^ k - 1) + (2 ^ (w - k) - 1) := by
    rw [Nat.mul_sub_one, hpow]
    omega
  rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

namespace BitVec

/-- The bias term added before the arithmetic shift in the Hacker's-Delight bias/shift sequence
    for signed division by `2^k`: `2^k - 1` when `x` is negative, `0` otherwise, computed as a
    plain arithmetic-then-logical shift (mirroring `sign := srai 63 x; corr := srli (64-k) sign`
    in the `sdiv_by_pow2_pattern` lowering). -/
theorem toNat_sign_mask_shift {w₁ : Nat} (x : BitVec w₁) (k : Nat) (hk : k < w₁) :
    (x.sshiftRight (w₁ - 1) >>> (w₁ - k)).toNat = if x.msb then 2 ^ k - 1 else 0 := by
  have hdouble : 2 ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [BitVec.toNat_ushiftRight]
  by_cases hmsb : x.msb = true
  · rw [ite_eq_left hmsb, BitVec.toNat_sshiftRight_of_msb_true hmsb]
    have hxge : 2 ^ (w₁ - 1) ≤ x.toNat := BitVec.le_toNat_of_msb_true hmsb
    have hxlt : x.toNat < 2 ^ w₁ := x.isLt
    have hzero : (2 ^ w₁ - 1 - x.toNat) >>> (w₁ - 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rw [hzero, Nat.sub_zero]
    exact Nat.shiftRight_two_pow_sub_one hk
  · rw [ite_eq_right hmsb]
    have hmsb' : x.msb = false := by simpa using hmsb
    rw [BitVec.toNat_sshiftRight_of_msb_false hmsb']
    have hxlt : x.toNat < 2 ^ (w₁ - 1) := BitVec.toNat_lt_of_msb_false hmsb'
    have hinner : x.toNat >>> (w₁ - 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hxlt
    rw [hinner, Nat.zero_shiftRight]

/-- `sdiv_by_pow2_pattern` (general, non-`exact` positive divisor): dividing by `2^k` equals arithmetic-shifting
    `x` biased by `2^k - 1` when `x` is negative (so truncation rounds toward zero instead of
    toward `-∞`). Unlike `sdiv_one_shl_of_smod_eq_zero`, this holds for *every* `x` (no `smod = 0`
    side condition), but — like it — needs `k.toNat + 1 < w₁` to keep `2^k` off `x`'s own `intMin`.
    Stated with plain `Nat`-indexed shifts; see `sdiv_one_shl_eq_biased_sshiftRight_bv` for the
    `BitVec`-typed-shift-amount form that `bv_decide` can actually bitblast. -/
theorem sdiv_one_shl_eq_biased_sshiftRight {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hk : k.toNat + 1 < w₁) :
    x.sdiv ((1#w₁) <<< k) =
      (x + (x.sshiftRight (w₁ - 1) >>> (w₁ - k.toNat))).sshiftRight' k := by
  have hy : ((1#w₁) <<< k).toInt = ((2 ^ k.toNat : Nat) : Int) := by
    rw [BitVec.shiftLeft_eq', ← BitVec.twoPow_eq, BitVec.toInt_twoPow, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact (Int.natCast_pow 2 k.toNat).symm
  generalize hcorr_def : x.sshiftRight (w₁ - 1) >>> (w₁ - k.toNat) = corr
  have hcorrNat : corr.toNat = if x.msb then 2 ^ k.toNat - 1 else 0 := by
    rw [← hcorr_def]
    exact toNat_sign_mask_shift x k.toNat (by omega)
  have hple : (2:Nat) ^ k.toNat ≤ 2 ^ (w₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcorrInt : corr.toInt = if x.toInt < 0 then ((2 ^ k.toNat : Nat) : Int) - 1 else 0 := by
    rw [BitVec.msb_eq_toInt] at hcorrNat
    simp only [decide_eq_true_eq] at hcorrNat
    by_cases hx : x.toInt < 0
    · rw [ite_eq_left hx] at hcorrNat
      rw [ite_eq_left hx]
      have hlt : 2 * corr.toNat < 2 ^ w₁ := by
        rw [hcorrNat]
        have : 2 ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
          rw [← Nat.pow_succ]; congr 1; omega
        omega
      rw [BitVec.toInt_eq_toNat_of_lt hlt, hcorrNat]
      exact Int.natCast_sub Nat.one_le_two_pow
    · rw [ite_eq_right hx] at hcorrNat
      rw [ite_eq_right hx]
      have hlt : 2 * corr.toNat < 2 ^ w₁ := by
        rw [hcorrNat]
        have := Nat.two_pow_pos w₁
        omega
      rw [BitVec.toInt_eq_toNat_of_lt hlt, hcorrNat]
      rfl
  have hsum : (x + corr).toInt = x.toInt + corr.toInt := by
    have hpleMul : (2:Nat) ^ k.toNat * 2 ≤ 2 ^ w₁ := by
      have h1 : 2 ^ (k.toNat + 1) ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by omega) (by omega)
      rwa [Nat.pow_succ] at h1
    have hpleInt : ((2 ^ k.toNat : Nat) : Int) * 2 ≤ ((2 ^ w₁ : Nat) : Int) := by
      exact_mod_cast hpleMul
    rw [BitVec.toInt_add]
    have hxlt := BitVec.toInt_lt (x := x)
    have hxge := BitVec.le_toInt (x := x)
    have hdoubleNat : (2:Nat) ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hdouble : (2:Int) ^ (w₁ - 1) * 2 = ((2 ^ w₁ : Nat) : Int) := by exact_mod_cast hdoubleNat
    rw [hcorrInt]
    by_cases hx : x.toInt < 0
    · rw [ite_eq_left hx]
      have hb1 : (0:Int) ≤ ((2 ^ k.toNat : Nat) : Int) - 1 := by
        have : (1:Int) ≤ ((2 ^ k.toNat : Nat) : Int) := by exact_mod_cast Nat.one_le_two_pow
        omega
      apply Int.bmod_eq_of_le <;> omega
    · rw [ite_eq_right hx]
      simp only [Int.add_zero]
      apply Int.bmod_eq_of_le <;> omega
  have hppos : (0:Int) < ((2 ^ k.toNat : Nat) : Int) := by
    exact_mod_cast Nat.two_pow_pos k.toNat
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, hy, Int.tdiv_eq_ediv_add_of_pos hppos, ← hcorrInt, ← hsum,
    ← Int.shiftRight_eq_div_pow, ← toInt_sshiftRight'']
  exact BitVec.toInt_bmod_cancel _

/-- Negative-divisor analogue of `sdiv_one_shl_eq_biased_sshiftRight` (`sdiv_by_pow2_pattern`, negative
    divisor): negate the biased-shift result. Like `sdiv_neg_one_shl_of_smod_eq_zero`, no bound
    relating `k` to `w` is needed beyond `k < w`: `-2^(w-1)` is itself a valid divisor here too.
    Stated with plain `Nat`-indexed shifts; see `sdiv_neg_one_shl_eq_neg_biased_sshiftRight_bv`. -/
theorem sdiv_neg_one_shl_eq_neg_biased_sshiftRight {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hk : k.toNat < w₁) :
    x.sdiv (-((1#w₁) <<< k)) =
      -((x + (x.sshiftRight (w₁ - 1) >>> (w₁ - k.toNat))).sshiftRight' k) := by
  have hz : (-((1#w₁) <<< k)).toInt = -((2 ^ k.toNat : Nat) : Int) := toInt_neg_one_shl k hk
  generalize hcorr_def : x.sshiftRight (w₁ - 1) >>> (w₁ - k.toNat) = corr
  have hcorrNat : corr.toNat = if x.msb then 2 ^ k.toNat - 1 else 0 := by
    rw [← hcorr_def]
    exact toNat_sign_mask_shift x k.toNat hk
  have hple : (2:Nat) ^ k.toNat ≤ 2 ^ (w₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcorrInt : corr.toInt = if x.toInt < 0 then ((2 ^ k.toNat : Nat) : Int) - 1 else 0 := by
    rw [BitVec.msb_eq_toInt] at hcorrNat
    simp only [decide_eq_true_eq] at hcorrNat
    by_cases hx : x.toInt < 0
    · rw [ite_eq_left hx] at hcorrNat
      rw [ite_eq_left hx]
      have hlt : 2 * corr.toNat < 2 ^ w₁ := by
        rw [hcorrNat]
        have : 2 ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
          rw [← Nat.pow_succ]; congr 1; omega
        omega
      rw [BitVec.toInt_eq_toNat_of_lt hlt, hcorrNat]
      exact Int.natCast_sub Nat.one_le_two_pow
    · rw [ite_eq_right hx] at hcorrNat
      rw [ite_eq_right hx]
      have hlt : 2 * corr.toNat < 2 ^ w₁ := by
        rw [hcorrNat]
        have := Nat.two_pow_pos w₁
        omega
      rw [BitVec.toInt_eq_toNat_of_lt hlt, hcorrNat]
      rfl
  have hsum : (x + corr).toInt = x.toInt + corr.toInt := by
    have hpleMul : (2:Nat) ^ k.toNat * 2 ≤ 2 ^ w₁ := by
      have h1 : 2 ^ (w₁ - 1) * 2 = 2 ^ w₁ := by rw [← Nat.pow_succ]; congr 1; omega
      calc (2:Nat) ^ k.toNat * 2 ≤ 2 ^ (w₁ - 1) * 2 := Nat.mul_le_mul_right 2 hple
        _ = 2 ^ w₁ := h1
    have hpleInt : ((2 ^ k.toNat : Nat) : Int) * 2 ≤ ((2 ^ w₁ : Nat) : Int) := by
      exact_mod_cast hpleMul
    rw [BitVec.toInt_add]
    have hxlt := BitVec.toInt_lt (x := x)
    have hxge := BitVec.le_toInt (x := x)
    have hdoubleNat : (2:Nat) ^ (w₁ - 1) * 2 = 2 ^ w₁ := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hdouble : (2:Int) ^ (w₁ - 1) * 2 = ((2 ^ w₁ : Nat) : Int) := by exact_mod_cast hdoubleNat
    rw [hcorrInt]
    by_cases hx : x.toInt < 0
    · rw [ite_eq_left hx]
      have hb1 : (0:Int) ≤ ((2 ^ k.toNat : Nat) : Int) - 1 := by
        have : (1:Int) ≤ ((2 ^ k.toNat : Nat) : Int) := by exact_mod_cast Nat.one_le_two_pow
        omega
      apply Int.bmod_eq_of_le <;> omega
    · rw [ite_eq_right hx]
      simp only [Int.add_zero]
      apply Int.bmod_eq_of_le <;> omega
  have hppos : (0:Int) < ((2 ^ k.toNat : Nat) : Int) := by
    exact_mod_cast Nat.two_pow_pos k.toNat
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, hz, Int.tdiv_neg, Int.tdiv_eq_ediv_add_of_pos hppos, ← hcorrInt, ← hsum,
    ← Int.shiftRight_eq_div_pow, ← toInt_sshiftRight'', BitVec.toInt_neg]

/-- `(-v).toNat` in terms of `v.toNat`, for `v` nonzero (no `% 2^w` needed: `2^w - v.toNat` is
    already in range). -/
theorem toNat_neg_eq_sub {w : Nat} (v : BitVec w) (hv : 0 < v.toNat) :
    (-v).toNat = 2 ^ w - v.toNat := by
  rw [BitVec.toNat_neg]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) hv)

/-- `BitVec`-typed-shift-amount form of `sdiv_one_shl_eq_biased_sshiftRight`, matching the shape
    `sdiv_by_pow2_pattern` actually lower to: RISC-V immediates are register-width-sized (`w₂` bits
    for a `2^w₂`-bit register), so the source's `srai (w₁-1) x`/`srli (w₁-k) sign` are literally
    `sshiftRight' (-1)`/`ushiftRight (-k)` once the `w₁`-valued immediate wraps to `0` in `w₂` bits.
    `bv_decide` can only bitblast a shift by a genuine `BitVec` value (not a symbolic `Nat`
    expression like `w₁ - k.toNat`), so this is the form registered for `veir_bv_normalize`. -/
@[veir_bv_normalize_post]
theorem sdiv_one_shl_eq_biased_sshiftRight_bv {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hw2 : 0 < w₂) (hk0 : 0 < k.toNat) (hk : k.toNat + 1 < w₁) (hw : w₁ = 2 ^ w₂) :
    x.sdiv ((1#w₁) <<< k) =
      (x + (x.sshiftRight' (-1 : BitVec w₂) >>> (-k))).sshiftRight' k := by
  have h1 : (1 : BitVec w₂).toNat = 1 := BitVec.toNat_one hw2
  have heq1 : (-1 : BitVec w₂).toNat = w₁ - 1 := by
    rw [toNat_neg_eq_sub _ (by omega), hw, h1]
  have heq2 : (-k : BitVec w₂).toNat = w₁ - k.toNat := by
    rw [toNat_neg_eq_sub _ hk0, hw]
  show x.sdiv ((1#w₁) <<< k) =
    (x + (x.sshiftRight (-1 : BitVec w₂).toNat >>> (-k : BitVec w₂).toNat)).sshiftRight k.toNat
  rw [heq1, heq2]
  exact sdiv_one_shl_eq_biased_sshiftRight x k hk

/-- `BitVec`-typed-shift-amount form of `sdiv_neg_one_shl_eq_neg_biased_sshiftRight`; see
    `sdiv_one_shl_eq_biased_sshiftRight_bv` for why this form (rather than the `Nat`-indexed one)
    is what gets registered for `veir_bv_normalize`. -/
@[veir_bv_normalize_post]
theorem sdiv_neg_one_shl_eq_neg_biased_sshiftRight_bv {w₁ w₂ : Nat} (x : BitVec w₁) (k : BitVec w₂)
    (hw2 : 0 < w₂) (hk0 : 0 < k.toNat) (hk : k.toNat < w₁) (hw : w₁ = 2 ^ w₂) :
    x.sdiv (-((1#w₁) <<< k)) =
      -((x + (x.sshiftRight' (-1 : BitVec w₂) >>> (-k))).sshiftRight' k) := by
  have h1 : (1 : BitVec w₂).toNat = 1 := BitVec.toNat_one hw2
  have heq1 : (-1 : BitVec w₂).toNat = w₁ - 1 := by
    rw [toNat_neg_eq_sub _ (by omega), hw, h1]
  have heq2 : (-k : BitVec w₂).toNat = w₁ - k.toNat := by
    rw [toNat_neg_eq_sub _ hk0, hw]
  show x.sdiv (-((1#w₁) <<< k)) =
    -((x + (x.sshiftRight (-1 : BitVec w₂).toNat >>> (-k : BitVec w₂).toNat)).sshiftRight k.toNat)
  rw [heq1, heq2]
  exact sdiv_neg_one_shl_eq_neg_biased_sshiftRight x k hk

/-- When `x` is nonnegative, `sdiv_one_shl_eq_biased_sshiftRight`'s correction term is always `0`,
    so `x.sdiv (2^k) = x.sshiftRight' k` outright — and unlike the general lemma, this needs no
    bound on `k` at all: at the `k = 63` boundary (`2^k` wraps to `intMin`), both sides are
    separately `0` (`x.toNat < 2^63` forces the shift to `0`, and `x ≠ intMin` forces the `sdiv`
    to `0` too, via `BitVec.sdiv_intMin`). -/
theorem sdiv_one_shl_eq_sshiftRight_of_msb_false (x : BitVec 64) (k : BitVec 6)
    (hx : x.msb = false) :
    x.sdiv ((1#64) <<< k) = x.sshiftRight' k := by
  by_cases hk : k.toNat + 1 < 64
  · have hcorr0 : x.sshiftRight 63 >>> (64 - k.toNat) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_sign_mask_shift x k.toNat (by omega), ite_eq_right (by simp [hx])]
      rfl
    rw [sdiv_one_shl_eq_biased_sshiftRight x k hk]
    show (x + (x.sshiftRight (63 : Nat) >>> (64 - k.toNat))).sshiftRight k.toNat =
      x.sshiftRight k.toNat
    rw [hcorr0, BitVec.add_zero]
  · have hk63 : k = (-1 : BitVec 6) := by bv_omega
    subst hk63
    have hy : (1#64) <<< (-1 : BitVec 6) = BitVec.intMin 64 := by
      apply BitVec.eq_of_toNat_eq
      decide
    rw [hy, BitVec.sdiv_intMin]
    have hxne : x ≠ BitVec.intMin 64 := by
      intro h; rw [h] at hx; simp [BitVec.msb_intMin] at hx
    rw [ite_eq_right hxne]
    apply BitVec.eq_of_toNat_eq
    show (0 : BitVec 64).toNat = (x.sshiftRight (-1 : BitVec 6).toNat).toNat
    rw [BitVec.toNat_sshiftRight_of_msb_false hx]
    have heq : (-1 : BitVec 6).toNat = 63 := by decide
    rw [heq]
    have hxlt : x.toNat < 2 ^ 63 := BitVec.toNat_lt_of_msb_false hx
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rfl

/-- `sdiv_one_shl_eq_biased_sshiftRight_bv`, specialized to the `i64` register width (`w₁ = 64`,
    `w₂ = 6`) and restated as an `if` on `x.msb` instead of always adding the (possibly-zero)
    correction term: whenever the correction isn't needed the RHS is a bare `sshiftRight'`, no
    `add` required — that's the `x.msb = false` case (any `k`, via
    `sdiv_one_shl_eq_sshiftRight_of_msb_false`) and the `k = 0` case (dividing by `1` is always
    exact, regardless of sign). The only case that can't be phrased as a shift is `x.msb = true`
    at `k = 63`, where `2^k` wraps to `intMin` and the identity genuinely doesn't hold (a real
    counterexample: `x = intMin` gives `sdiv = 1` but the shift form gives `-1`); there the `if`
    resolves to `BitVec.sdiv_intMin`'s closed form directly, so the RHS never needs `sdiv` at all. -/
@[veir_bv_normalize_post]
theorem sdiv_one_shl_eq_ite_sshiftRight (x : BitVec 64) (k : BitVec 6) :
    x.sdiv ((1#64) <<< k) =
      if x.msb then
        if k = 0 then
          x.sshiftRight' k
        else if k ≠ (-1 : BitVec 6) then
          (x + (x.sshiftRight' (-1 : BitVec 6) >>> (-k))).sshiftRight' k
        else
          if x = BitVec.intMin 64 then 1#64 else 0#64
      else
        x.sshiftRight' k := by
  by_cases hx : x.msb
  · rw [ite_eq_left hx]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0]
      simp [BitVec.sshiftRight_eq', BitVec.sdiv_one]
    · rw [ite_eq_right hk0]
      by_cases hk63 : k ≠ (-1 : BitVec 6)
      · rw [ite_eq_left hk63]
        have hk0' : 0 < k.toNat := by bv_omega
        have hk' : k.toNat + 1 < 64 := by bv_omega
        have h1 : (1 : BitVec 6).toNat = 1 := BitVec.toNat_one (by decide)
        have heq1 : (-1 : BitVec 6).toNat = 63 := by
          rw [toNat_neg_eq_sub _ (by omega), h1]
        have heq2 : (-k : BitVec 6).toNat = 64 - k.toNat := by
          rw [toNat_neg_eq_sub _ hk0']
        show x.sdiv ((1#64) <<< k) =
          (x + (x.sshiftRight (-1 : BitVec 6).toNat >>> (-k : BitVec 6).toNat)).sshiftRight k.toNat
        rw [heq1, heq2]
        exact sdiv_one_shl_eq_biased_sshiftRight x k hk'
      · rw [ite_eq_right hk63]
        have hk63' : k = (-1 : BitVec 6) := Decidable.not_not.mp hk63
        have hy : (1#64) <<< k = BitVec.intMin 64 := by rw [hk63']; decide
        rw [hy, BitVec.sdiv_intMin]
  · rw [ite_eq_right hx]
    exact sdiv_one_shl_eq_sshiftRight_of_msb_false x k (by simpa using hx)

/-- Negative-divisor analogue of `sdiv_one_shl_eq_sshiftRight_of_msb_false`: when `x` is
    nonnegative, `sdiv_neg_one_shl_eq_neg_biased_sshiftRight`'s correction term is always `0`, for
    *any* `k` — unlike the positive-divisor case, there's no `k = 63` boundary to worry about here,
    since `-2^63` is itself a valid divisor (negating `intMin` just gives `intMin` back). -/
theorem sdiv_neg_one_shl_eq_neg_sshiftRight_of_msb_false (x : BitVec 64) (k : BitVec 6)
    (hx : x.msb = false) :
    x.sdiv (-((1#64) <<< k)) = -(x.sshiftRight' k) := by
  have hk : k.toNat < 64 := k.isLt
  have hcorr0 : x.sshiftRight 63 >>> (64 - k.toNat) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sign_mask_shift x k.toNat (by omega), ite_eq_right (by simp [hx])]
    rfl
  rw [sdiv_neg_one_shl_eq_neg_biased_sshiftRight x k hk, hcorr0, BitVec.add_zero]

/-- Negative-divisor analogue of `sdiv_one_shl_eq_ite_sshiftRight`. Simpler than the positive
    case: there's no `sdiv` fallback branch needed at all, since `sdiv_neg_one_shl_eq_neg_biased_sshiftRight`
    already holds for every `k` (no `k = 63` exclusion) — the only special case is `k = 0`
    (dividing by `-1` is always exact, via `BitVec.sdiv_neg`/`BitVec.sdiv_one`), where the
    correction term isn't well-defined as written (`-k = 0` shifts by `0` instead of the intended
    "shift out everything"), so it's spelled out directly rather than going through the general
    correction formula. -/
@[veir_bv_normalize_post]
theorem sdiv_neg_one_shl_eq_ite_sshiftRight (x : BitVec 64) (k : BitVec 6) :
    x.sdiv (-((1#64) <<< k)) =
      if x.msb then
        if k = 0 then
          -(x.sshiftRight' k)
        else
          -((x + (x.sshiftRight' (-1 : BitVec 6) >>> (-k))).sshiftRight' k)
      else
        -(x.sshiftRight' k) := by
  by_cases hx : x.msb
  · rw [ite_eq_left hx]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0]
      have hy : (-((1#64) <<< (0 : BitVec 6))) = (-1 : BitVec 64) := by simp
      rw [hy, BitVec.sdiv_neg (by decide)]
      simp [BitVec.sdiv_one, BitVec.sshiftRight_eq']
    · rw [ite_eq_right hk0]
      have hk0' : 0 < k.toNat := by bv_omega
      have hk' : k.toNat < 64 := k.isLt
      have h1 : (1 : BitVec 6).toNat = 1 := BitVec.toNat_one (by decide)
      have heq1 : (-1 : BitVec 6).toNat = 63 := by
        rw [toNat_neg_eq_sub _ (by omega), h1]
      have heq2 : (-k : BitVec 6).toNat = 64 - k.toNat := by
        rw [toNat_neg_eq_sub _ hk0']
      show x.sdiv (-((1#64) <<< k)) =
        -((x + (x.sshiftRight (-1 : BitVec 6).toNat >>> (-k : BitVec 6).toNat)).sshiftRight k.toNat)
      rw [heq1, heq2]
      exact sdiv_neg_one_shl_eq_neg_biased_sshiftRight x k hk'
  · rw [ite_eq_right hx]
    exact sdiv_neg_one_shl_eq_neg_sshiftRight_of_msb_false x k (by simpa using hx)

@[veir_bv_normalize]
theorem setWidth_ofInt_32_64 (v : Int) :
    BitVec.setWidth 32 (BitVec.ofInt 64 v) = BitVec.ofInt 32 v := by
  rw [← BitVec.toInt_inj]
  simp only [BitVec.toInt_setWidth, BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.ofNat_toNat,
    BitVec.toInt_ofInt]
  grind

@[veir_bv_normalize]
theorem setWidth_ofInt_8_64 (v : Int) :
    BitVec.setWidth 8 (BitVec.ofInt 64 v) = BitVec.ofInt 8 v := by
  rw [← BitVec.toInt_inj]
  simp only [BitVec.toInt_setWidth, BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.ofNat_toNat,
    BitVec.toInt_ofInt]
  grind

@[veir_bv_normalize]
theorem setWidth_ofInt_1_64 (v : Int) :
    BitVec.setWidth 1 (BitVec.ofInt 64 v) = BitVec.ofInt 1 v := by
  rw [← BitVec.toInt_inj]
  simp only [BitVec.toInt_setWidth, BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.ofNat_toNat,
    BitVec.toInt_ofInt]
  grind

/--
`bv_decide` does not support `BitVec.carry`, so we rewrite it as the top bit of the sum in `w + 1`
bits.
-/
@[veir_bv_normalize]
theorem carry_eq_msb_add_setWidth {w : Nat} (x y : BitVec w) (b : Bool) :
    carry w x y b = (x.setWidth (w + 1) + y.setWidth (w + 1) + (ofBool b).setWidth (w + 1)).msb := by
  have := x.isLt; have := y.isLt; have := Bool.toNat_le b; have := Nat.one_le_two_pow (n := w)
  simp (disch := omega) only [carry_width, msb_eq_decide, toNat_add, toNat_setWidth, toNat_ofBool,
    Nat.add_sub_cancel, Nat.pow_succ, Nat.mod_eq_of_lt, ge_iff_le]

@[grind =]
theorem eq_setWidth_zero (x : BitVec w) :
    x = 0#w → x.setWidth w' = 0#w' := by
  grind

/-- `ofInt w k` of a natural number `k < w` has the value `k`. -/
theorem toNat_ofInt_natCast_of_lt {w k : Nat} (hk : k < w) : (BitVec.ofInt w k).toNat = k := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hk Nat.lt_two_pow_self)

/-- `ofInt w k` of a natural number `k < w` is less than `w`. -/
theorem lt_ofInt_natCast_ofNat_of_lt {w k : Nat} (hk : k < w) :
    BitVec.ofInt w k < BitVec.ofNat w w := by
  rw [BitVec.lt_def, toNat_ofInt_natCast_of_lt hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  exact hk

/-- `2^k` is `1` shifted left by `ofInt w k`, for a natural number `k < w`. -/
theorem twoPow_eq_shiftLeft_one_ofInt_natCast {w k : Nat} (hk : k < w) :
    BitVec.twoPow w k = 1#w <<< BitVec.ofInt w k := by
  rw [BitVec.shiftLeft_eq', toNat_ofInt_natCast_of_lt hk, BitVec.twoPow_eq]

/-- `2 ^ w - 1` written as an `Int` constant is a zero-extended `allOnes`. -/
@[veir_bv_normalize]
theorem ofInt_two_pow_eq_setWidth_allones {v w : Nat} :
    BitVec.ofInt v (2^w - 1) = (BitVec.allOnes w).setWidth v := by
  apply BitVec.eq_of_toInt_eq
  simp [Int.ofNat_sub (by exact Nat.one_le_two_pow (n := w))]

/-- Powers of two written as `Int` constants are `twoPow`s, which `pbv_decide` can push. -/
@[veir_bv_normalize]
theorem ofInt_two_pow (n k : Nat) : BitVec.ofInt n ((2 : Int) ^ k) = BitVec.twoPow n k := by
  rw [show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by simp, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

/-- Negated powers of two written as `Int` constants are negated `twoPow`s. -/
@[veir_bv_normalize]
theorem ofInt_neg_two_pow (n k : Nat) :
    BitVec.ofInt n (-(2 : Int) ^ k) = -BitVec.twoPow n k := by
  rw [BitVec.ofInt_neg, ofInt_two_pow]

/-- Shifting left and back right keeps `a` iff its top `s` bits are zero. -/
theorem shiftLeft_ushiftRight_eq_iff {w : Nat} (a : BitVec w) (s : Nat) :
    (a <<< s) >>> s = a ↔ ∀ i < w, w ≤ s + i → a.getLsbD i = false := by
  constructor
  · intro h i hi hs
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft] at this
    rw [← this]
    simp [Nat.not_lt.mpr hs]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases hs : s + i < w
    · simp [hs, Nat.add_sub_cancel_left]
    · simp [hs, h i hi (Nat.not_lt.mp hs)]

/-- Shifting right and back left keeps `a` iff its low `s` bits are zero. -/
theorem ushiftRight_shiftLeft_eq_iff {w : Nat} (a : BitVec w) (s : Nat) :
    (a >>> s) <<< s = a ↔ ∀ i < w, i < s → a.getLsbD i = false := by
  constructor
  · intro h i hi hs
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft] at this
    rw [← this]
    simp [hs]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases hs : i < s
    · simp [hs, h i hi hs]
    · simp [hs, hi, Nat.add_sub_cancel' (Nat.not_lt.mp hs)]

@[veir_bv_normalize]
theorem toByteArrayLE_extract_eq_iff {a b : BitVec 64} :
    (UInt64.ofBitVec a).toByteArrayLE.extract 0 i = (UInt64.ofBitVec b).toByteArrayLE.extract 0 i ↔
      a.setWidth (8 * i) = b.setWidth (8 * i) := by
  rw [show ∀ x y : ByteArray, x = y ↔ x.data = y.data from fun _ _ => ⟨congrArg _, ByteArray.ext⟩]
  simp only [ByteArray.data_extract, UInt64.toByteArrayLE]
  by_cases hi : 8 ≤ i
  · have hw : 2 ^ 64 ≤ 2 ^ (8 * i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hset : a.setWidth (8 * i) = b.setWidth (8 * i) ↔ a = b := by
      rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := a.isLt; omega), Nat.mod_eq_of_lt (by have := b.isLt; omega),
        BitVec.toNat_inj]
    rw [Array.extract_eq_self_of_le (by simpa using hi),
      Array.extract_eq_self_of_le (by simpa using hi),
      hset]
    have := a.isLt
    have := b.isLt
    simp [← UInt8.toBitVec_inj, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]
    omega
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp [← UInt8.toBitVec_inj, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow] <;> omega

end BitVec
