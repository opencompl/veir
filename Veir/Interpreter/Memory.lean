module

public import Veir.ForLean
public import Veir.IR.SymbolRef
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
public import Std.Data.ExtHashMap
import Veir.Data.Casting

public section

open Veir.Data
open Veir.Data.LLVM (Ptr)

namespace Veir

/--
  A memory object: `size` bytes from `base`.
  Its bytes live in `MemoryState.bytes`.
-/
@[ext]
structure MemoryObject where
  /-- The physical address of the first byte of the object. -/
  base : UInt64
  size : Nat

/-- Whether the `size` bytes at `addr` lie inside `obj`. -/
def MemoryObject.holds (obj : MemoryObject) (addr : UInt64) (size : Nat) : Bool :=
  obj.base.toNat ≤ addr.toNat ∧ addr.toNat + size ≤ obj.base.toNat + obj.size

/-- A byte of memory and its poison bits; a set bit is poison. -/
structure MemoryByte where
  value : UInt8
  poison : UInt8

/-- The byte that memory holds before anything is stored to it. -/
def MemoryByte.poisoned : MemoryByte := ⟨0, 0xff⟩

/--
  Memory state during interpretation. Memory is one byte store keyed by
  physical address, and an object is a range of it; a byte nothing stored to
  is poison.

  Objects are disjoint. Every allocation picks a base that `CanPlace` allows,
  which maintains this, but nothing here enforces it.
-/
@[ext]
structure MemoryState where
  bytes : Std.ExtHashMap UInt64 MemoryByte
  objects : Array MemoryObject
  /-- The index in `objects` of each global and function, keyed by its decoded name. -/
  globals : Std.HashMap ByteArray Nat := {}

/--
  Object 0 is the null object at address 0. It holds no bytes, so every access
  through a null pointer is out of bounds.
-/
def MemoryState.empty : MemoryState := { bytes := {}, objects := #[⟨0, 0⟩] }

instance : Inhabited MemoryState where
  default := MemoryState.empty

/-- The byte at `addr`. -/
def MemoryState.byte (mem : MemoryState) (addr : UInt64) : MemoryByte :=
  mem.bytes.getD addr .poisoned

/-- Every object starts at a multiple of this many bytes. -/
def MemoryState.objectAlignment : UInt64 := 16

/--
  The low addresses below which no object is allocated, so that a small
  integer never denotes an object and the null object stays alone there.
-/
def MemoryState.arenaSize : UInt64 := 0x10000

/--
  The lowest address past every object, with a guard byte, and past the arena, rounded up
  to `objectAlignment`. Everything from here up is free.

  The bump allocator (`bumpBase?`) always places the next object here, and the memory
  model uses it to say when an allocation may run out of memory (`MayRunOut`).
-/
def MemoryState.nextBase (mem : MemoryState) : Nat :=
  let past := mem.objects.foldl (init := arenaSize.toNat) fun past obj =>
    max past (obj.base.toNat + obj.size + 1)
  (past + objectAlignment.toNat - 1) / objectAlignment.toNat * objectAlignment.toNat

/-- The pointer that the physical address `addr` denotes. -/
def MemoryState.decode (_mem : MemoryState) (addr : UInt64) : Pointer :=
  ⟨addr⟩

/-- The pointer to the start of the object of the global `symbol`, if the memory has it. -/
def MemoryState.pointerToGlobal (mem : MemoryState) (symbol : ByteArray) : Option Pointer := do
  let i ← mem.globals[symbol]?
  let obj ← mem.objects[i]?
  return ⟨obj.base⟩

/-- The pointer to the global named by `ref`, if the memory has it. -/
def MemoryState.pointerToGlobalRef (mem : MemoryState) (ref : FlatSymbolRefAttr) :
    Option Pointer := do
  mem.pointerToGlobal (← ref.getName?)

/-- The decoded name of the global whose object starts at `p`, if any. -/
def MemoryState.globalAt? (mem : MemoryState) (p : Pointer) : Option ByteArray :=
  mem.globals.keys.find? (mem.pointerToGlobal · = some p)

/--
  The size of an `alloca` in bytes as a 64-bit value. An `alloca` has no way
  to report failure, so a size that does not fit in the address space is
  undefined behaviour.
-/
def memorySize (n : Nat) : Interp UInt64 :=
  if n < 2 ^ 64 then return n.toUInt64 else Interp.ub none

/-!
  ## Allocation: the memory model

  Allocation is split between the memory model, which says where a new object may go,
  and an allocator, which picks one of those places.

  The memory model (this section) says which placements are legal (`CanPlace`), when an
  allocation may fail (`MayRunOut`), and how a chosen placement is recorded (`place`).

  The CTree semantics leaves the pick to a nondeterministic choice (`AllocC`),
  so a proof must hold for every legal placement. The `Interp` interpreter and the CTree
  runner use the bump allocator in the next section.
-/

/--
  The `size` bytes at `base` and the object `obj` share no byte, with at least one
  unused byte between them.
-/
def MemoryObject.Apart (obj : MemoryObject) (base : UInt64) (size : Nat) : Prop :=
  obj.base.toNat + obj.size < base.toNat ∨ base.toNat + size < obj.base.toNat

/--
  `base` is a legal address for a new object of `size` bytes in `mem`: aligned, above
  the arena, with its end and a guard byte inside the address space, and apart from
  every object already present.

  The semantics lets an allocation pick any of these placements.
-/
structure MemoryState.CanPlace (mem : MemoryState) (base size : UInt64) : Prop where
  aligned : base.toNat % objectAlignment.toNat = 0
  aboveArena : arenaSize.toNat ≤ base.toNat
  fits : base.toNat + size.toNat + 1 ≤ 2 ^ 64
  apart : ∀ obj ∈ mem.objects, obj.Apart base size.toNat

/--
  An allocation of `size` bytes may fail: it does not fit above every existing object.

  This is conservative: a gap between objects might still fit it. But an allocation that
  could fail at any time would let every target with an allocation fail, and a failing
  target refines nothing. Failing only here keeps failures where the interpreter fails today.
-/
def MemoryState.MayRunOut (mem : MemoryState) (size : UInt64) : Prop :=
  2 ^ 64 < mem.nextBase + size.toNat + 1

/-- Record a new object of `size` bytes at `base`, and return a pointer to its start. -/
def MemoryState.place (mem : MemoryState) (base size : UInt64) : MemoryState × Pointer :=
  ({ mem with objects := mem.objects.push ⟨base, size.toNat⟩ }, ⟨base⟩)

/-!
  ## Allocation: the bump allocator

  The allocator of the `Interp` interpreter, and the default of the CTree runner
  (`defaultChoice`): every object goes at `nextBase`. It is one legal choice among many
  (`canPlace_nextBase`), and fails exactly when the memory model allows (`bumpBase?_eq_none`).
-/

/-- Every term of a running `max` is below its result. -/
private theorem le_foldl_max (f : MemoryObject → Nat) (l : List MemoryObject) (init : Nat) :
    init ≤ l.foldl (fun past obj => max past (f obj)) init ∧
      ∀ obj ∈ l, f obj ≤ l.foldl (fun past obj => max past (f obj)) init := by
  induction l generalizing init with
  | nil => simp
  | cons o l ih =>
    obtain ⟨h1, h2⟩ := ih (max init (f o))
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro obj hobj
    simp only [List.mem_cons] at hobj
    rcases hobj with rfl | hobj
    · simp only [List.foldl_cons]; omega
    · exact h2 obj hobj

/-- `nextBase` is a legal placement whenever the object fits below `2 ^ 64`. -/
theorem MemoryState.canPlace_nextBase (mem : MemoryState) (size : UInt64)
    (h : mem.nextBase + size.toNat + 1 ≤ 2 ^ 64) : mem.CanPlace mem.nextBase.toUInt64 size := by
  have hnat : mem.nextBase.toUInt64.toNat = mem.nextBase :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  obtain ⟨hinit, hobjs⟩ := le_foldl_max (fun obj => obj.base.toNat + obj.size + 1)
    mem.objects.toList arenaSize.toNat
  rw [Array.foldl_toList] at hinit hobjs
  have hdef : mem.nextBase = (mem.objects.foldl (fun past obj => max past
      (obj.base.toNat + obj.size + 1)) arenaSize.toNat + 15) / 16 * 16 := rfl
  have harena : arenaSize.toNat = 0x10000 := rfl
  have halign : objectAlignment.toNat = 16 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnat, halign]; omega
  · rw [hnat]; omega
  · rw [hnat]; omega
  · intro obj hobj
    have := hobjs obj (by simpa using hobj)
    simp only [MemoryObject.Apart, hnat]
    omega

/--
  The bump allocator's placement: `nextBase`, or `none` if the object does not fit in the
  address space.
-/
def MemoryState.bumpBase? (mem : MemoryState) (size : UInt64) :
    Option { base : UInt64 // mem.CanPlace base size } :=
  if h : mem.nextBase + size.toNat + 1 ≤ 2 ^ 64 then
    some ⟨mem.nextBase.toUInt64, mem.canPlace_nextBase size h⟩
  else none

/-- The bump allocator runs out of memory only where the memory model allows it. -/
theorem MemoryState.bumpBase?_eq_none {mem : MemoryState} {size : UInt64}
    (h : mem.bumpBase? size = none) : mem.MayRunOut size := by
  simp only [bumpBase?] at h
  split at h
  · cases h
  · simp only [MayRunOut]; omega

/--
  Allocate `size` bytes with the bump allocator and return a pointer to the start of the
  allocation.

  If there is insufficient memory, yield an interpretation failure. An
  out-of-memory event does not trigger UB, but it means that we cannot
  execute this program. A failing source is refined by anything and a
  failing target refines nothing, so such a run is never really compared.

  Only the `Interp` interpreter uses this function. The CTree semantics of `llvm.alloca`
  chooses any placement that `CanPlace` allows; this is one of those choices.
-/
def MemoryState.alloc (mem : MemoryState) (size : UInt64) : Interp (MemoryState × Pointer) :=
  match mem.bumpBase? size with
  | some base => return mem.place base.1 size
  | none => Interp.fail none

/--
  Check if an access of `size` bytes at `p` is allowed.
-/
def MemoryState.checkAccess (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp Unit := do
  -- An access of zero bytes is allowed at any offset, in bounds or not.
  if size = 0 then return ()

  -- The `size` bytes must lie inside the object.
  if mem.objects.any (·.holds p.address size.toNat) then return ()

  Interp.ub none

/--
  Check that `p` is aligned to `alignment` bytes.
  Yields UB if the address is not a multiple of the alignment.
-/
def Data.Pointer.checkAlignment (p : Pointer) (alignment : Nat) : Interp Unit :=
  if alignment = 0 ∨ p.address.toNat % alignment = 0 then return () else Interp.ub none

/--
  Store raw bytes to the given address in memory,
  and set the corresponding poison bits as requested (by default, unset).
  Yields UB if the access is out of bounds.
-/
def MemoryState.store (mem : MemoryState) (p : Pointer) (val : ByteArray)
    (poison : ByteArray := ByteArray.replicate val.size 0) (h : poison.size = val.size := by grind)
    : Interp MemoryState := do
  mem.checkAccess p val.size.toUInt64
  let mut bytes := mem.bytes
  for hi : i in [0:val.size] do
    bytes := bytes.insert (p.address + i.toUInt64) ⟨val[i], poison[i]'(h ▸ hi.upper)⟩
  return { mem with bytes }

/--
  Poison the given number n of bytes, starting from the given address in memory.
  Yields UB if the access is out of bounds.
-/
def MemoryState.empoison (mem : MemoryState) (p : Pointer) (n : Nat) : Interp MemoryState :=
  mem.store p (ByteArray.replicate n 0) (ByteArray.replicate n 0xff) (by simp)

/-- The pointer whose bits are `b`. -/
def MemoryState.ptrOfByte (mem : MemoryState) (b : Data.LLVM.Byte 64) : Ptr :=
  if b.poison = 0 then .val (mem.decode b.toUInt64) else .poison

/-- The pointer at the address `i`. -/
def MemoryState.ptrFromInt (mem : MemoryState) : Data.LLVM.Int 64 → Ptr
  | .val v => .val (mem.decode (UInt64.ofBitVec v))
  | .poison => .poison

/--
  Store the `w` bits of `val` in `w / 8` bytes at `p`, with the bits set in `poison` poison.
  Yields UB if the access is out of bounds.
-/
def MemoryState.storeBits {w : Nat} (mem : MemoryState) (p : Pointer) (val poison : BitVec w)
    : Interp MemoryState :=
  let bytes (v : BitVec w) : ByteArray :=
    ⟨Array.ofFn fun (i : Fin (w / 8)) => UInt8.ofBitVec (v.extractLsb' (8 * i) 8)⟩
  mem.store p (bytes val) (bytes poison) (by simp [bytes, ByteArray.size])

/-- Store the 64 bits of `v`, poison bits included, at `p`. -/
def MemoryState.storeByte64 (mem : MemoryState) (p : Pointer) (v : Data.LLVM.Byte 64)
    : Interp MemoryState :=
  mem.store p (UInt64.ofBitVec v.val).toByteArrayLE (UInt64.ofBitVec v.poison).toByteArrayLE (by simp)

/--
  Store the integer `v` at `p`, in the fewest whole bytes that hold it. A defined
  value has zero padding; storing poison poisons the padding too, as a zero
  extension followed by a byte-sized store.
  Yields UB if the access is out of bounds.
-/
def MemoryState.storeInt {n : Nat} (mem : MemoryState) (p : Pointer) (v : Data.LLVM.Int n)
    : Interp MemoryState :=
  let w := 8 * ((n + 7) / 8)
  match v with
  | .val v => mem.storeBits p (v.setWidth w) 0
  | .poison => mem.empoison p (w / 8)

/-- The address of lane `i` of a vector at `p` whose lanes take `laneBytes` bytes each. -/
def Data.Pointer.lane (p : Pointer) (laneBytes i : Nat) : Pointer :=
  ⟨p.address + (i * laneBytes).toUInt64⟩

/--
  Store an LLVM value to memory.
  Yields UB if the access is out of bounds or the address is 0.

  The lanes of a vector are stored one after the other, lowest lane first. Only
  vectors whose lanes are whole bytes are supported: LLVM packs the lanes of
  other vectors bit by bit.
-/
def MemoryState.llvmStore (mem : MemoryState) (p : Pointer) (val : RuntimeValue)
    : Interp MemoryState :=
  if p = .null then Interp.ub none else
  match val with
  | .int _ v => mem.storeInt p v
  | .byte 8 v =>
      mem.store p (ByteArray.empty.push (UInt8.ofBitVec v.val))
        (ByteArray.empty.push (UInt8.ofBitVec v.poison)) (by simp)
  | .byte 64 v => mem.storeByte64 p v
  | .addr q => mem.storeByte64 p q.toByte
  | .vec n lanes =>
      if n = 0 ∨ n % 8 ≠ 0 then none else
      lanes.zipIdx.foldlM (fun mem (lane, i) => mem.storeInt (p.lane (n / 8) i) lane) mem
  | _ => none

/--
  Load raw bytes from the given memory address.
  Yields UB if the access is out of bounds.
-/
def MemoryState.load (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp ByteArray := do
  mem.checkAccess p size
  return ⟨Array.ofFn fun (i : Fin size.toNat) => (mem.byte (p.address + i.val.toUInt64)).value⟩

/--
  Load bitwise poison status of the given memory address.
  Yields UB if the access is out of bounds.
-/
def MemoryState.loadPoison (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp ByteArray := do
  mem.checkAccess p size
  return ⟨Array.ofFn fun (i : Fin size.toNat) => (mem.byte (p.address + i.val.toUInt64)).poison⟩

/--
  Check if any of the `size` bytes at the given memory address `p` is poison.
  Yields UB if the access is out of bounds.
-/
def MemoryState.hasPoison (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp Bool := do
  let poisonMask ← mem.loadPoison p size
  let mut poison := false
  for b in poisonMask do
    if b ≠ 0 then
      poison := true
      break
  return poison

/-- Load the `w` bits at `p`, poison bits included. Yields UB if the access is out of bounds. -/
def MemoryState.loadByte (mem : MemoryState) (p : Pointer) (w : Nat)
    : Interp (Data.LLVM.Byte w) := do
  if w % 8 ≠ 0 then none else
  let size := (w / 8).toUInt64
  let poison := (← mem.loadPoison p size).toBitVecLE w
  let val := (← mem.load p size).toBitVecLE w
  return ⟨val &&& ~~~poison, poison, by ext; simp⟩

/--
  Loads a `w`-bit integer from `p`. It is poison if any of the accessed bits is poison, so
  translating `llvm.load` to `g_load` is exact, and splitting a `g_load` is a refinement. A width
  that is not a multiple of 8 reads the fewest whole bytes that hold it and truncates with `nuw`:
  nonzero or poison padding makes the result poison, as in LLVM's load semantics.
  Yields UB if the access is out of bounds or `p` is null.
-/
def MemoryState.intLoad (mem : MemoryState) (p : Pointer) (w : Nat)
    : Interp (Data.LLVM.Int w) := do
  if p = .null then Interp.ub none else
  if hw : w % 8 = 0 then
    return (← mem.loadByte p w).toInt
  else
    let b ← mem.loadByte p (8 * ((w + 7) / 8))
    return b.toInt.trunc w (nuw := true) (_h := by omega)

/--
  Load an LLVM value from the given memory address.
  Yields UB if access is out of bounds or the address is 0.

  An integer or pointer load with any poison bit is poison as a whole, a
  `byte` load keeps poison per bit, and a vector load is poison per lane.

  Together with fresh memory being poison, this is the semantics proposed in
  "Towards Removing Undef Values from LLVM IR" (Lobo et al., PLDI 2026), not
  LangRef's, where uninitialized memory reads as `undef`.
  As Clang relies still on `undef` semantics, e.g., for a bitfield or an integer
  copy of a struct with uninitialized padding, we sometimes introduce UB where
  we should not. The solution is to introduce a freezing load to LLVM and VeIR
  and ensure that all frontends are using them.
-/
def MemoryState.llvmLoad (mem : MemoryState) (p : Pointer) (type : TypeAttr)
    : Interp RuntimeValue := do
  if p = .null then Interp.ub none else
  match type.val with
  | Attribute.integerType { bitwidth := 8, .. } =>
      let ba ← mem.load p 1
      if ← mem.hasPoison p 1 then return .int 8 .poison
      return .int 8 (.val ba[0]!.toNat)
  | Attribute.integerType { bitwidth := 16, .. } =>
      let ba ← mem.load p 2
      if ← mem.hasPoison p 2 then return .int 16 .poison
      return .int 16 (.val (ba.toBitVecLE 16))
  | Attribute.integerType { bitwidth := 32, .. } =>
      let ba ← mem.load p 4
      if ← mem.hasPoison p 4 then return .int 32 .poison
      return .int 32 (.val (ba.toBitVecLE 32))
  | Attribute.integerType { bitwidth := 64, .. } =>
      let ba ← mem.load p 8
      if ← mem.hasPoison p 8 then return .int 64 .poison
      return .int 64 (.val (BitVec.ofNat 64 ba.toUInt64LE!.toNat))
  | Attribute.integerType { bitwidth := n, .. } =>
      return .int n (← mem.intLoad p n)
  | Attribute.byteType { bitwidth := 8 } =>
      return .byte 8 (← mem.loadByte p 8)
  | Attribute.byteType { bitwidth := 64 } =>
      return .byte 64 (← mem.loadByte p 64)
  | Attribute.llvmPointerType _ =>
      return .addr (mem.ptrOfByte (← mem.loadByte p 64))
  | Attribute.vectorType vecType =>
      /- Each lane is loaded as an integer, so poison is per lane. A scalable
         vector has no lane count here, and lanes that are not whole bytes are
         packed bit by bit in LLVM, which is not modelled. -/
      if vecType.isScalable then none else
      let some (w, lanes) := RuntimeValue.vectorLanes? vecType 1 | none
      if w = 0 ∨ w % 8 ≠ 0 then none else
      return .vec w (← (Array.range lanes).mapM fun i => mem.intLoad (p.lane (w / 8) i) w)
  | _ => none

/-- The type `b8`, which keeps the poison bits of a byte loaded from memory. -/
def byte8Type : TypeAttr := TypeAttr.of LLVM.ByteType ⟨8⟩

/--
  `llvm.intr.memset`: store the `i8` value `val` to each of the `len` bytes at `p`,
  one byte at a time.
-/
def MemoryState.memset (mem : MemoryState) (p : Pointer) (val : RuntimeValue) (len : Nat)
    : Interp MemoryState := do
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (p.addBytes i) val
  return mem

/--
  `llvm.intr.memcpy`: copy `len` bytes, poison bits included, from `src` to `dst`,
  one `b8` load and store at a time in increasing order. Either `dst` and `src`
  have the same address, or the `len` bytes at `dst` and at `src` do not overlap;
  any other overlap is UB.
-/
def MemoryState.memcpy (mem : MemoryState) (dst src : Pointer) (len : Nat)
    : Interp MemoryState := do
  let d := dst.address.toNat
  let s := src.address.toNat
  if d ≠ s ∧ d < s + len ∧ s < d + len then Interp.ub none
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (dst.addBytes i) (← mem.llvmLoad (src.addBytes i) byte8Type)
  return mem

/--
  `llvm.intr.memmove`: copy `len` bytes, poison bits included, from `src` to `dst`.
  The regions may overlap, and afterwards `dst` holds what `src` held before the
  call. As in C's `memmove`, the bytes go through a temporary buffer.
-/
def MemoryState.memmove (mem : MemoryState) (dst src : Pointer) (len : Nat)
    : Interp MemoryState := do
  let mut bytes := #[]
  for i in [0:len] do
    bytes := bytes.push (← mem.llvmLoad (src.addBytes i) byte8Type)
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (dst.addBytes i) bytes[i]!
  return mem

end Veir
