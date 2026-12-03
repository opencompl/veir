module

public import Veir.Dialects.WasmSSA.OpInfo
public import Veir.Interpreter.CTree
public import Veir.Interpreter.Memory
public import Veir.Interpreter.RuntimeValue
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.VariableState
public import Veir.IR.Attribute

open CTree
open Veir.Data

namespace Veir

public section


abbrev WasmSSA.Semantics
    {EIn CIn : Type}
    (E : EIn -> Type) (C : CIn -> Type) (Region : Type) [RegionLike Region] (op : WasmSSA) :=
  propertiesOf op → Array TypeAttr → Array RuntimeValue → Array BlockPtr → MemoryState → Array Region →
    CTree E C (Array RuntimeValue × MemoryState × Option ControlFlowAction)

variable {EIn CIn R : Type} [RegionLike R] {E : EIn → Type} {C : CIn → Type} [ErrorE -< E] [RunRegionE R MemoryState -< E] [CallE -< E] [UBE -< E]

namespace WasmSSA.Semantics

private def WasmTrue := RuntimeValue.wasmInt WasmSSA.IntegerType.i32 (BitVec.ofNat (WasmSSA.IntegerType.i32.width) 1)
private def WasmFalse := RuntimeValue.wasmInt WasmSSA.IntegerType.i32 (BitVec.ofNat (WasmSSA.IntegerType.i32.width) 0)

private def onRegionExit (target : BlockPtr) (mem : MemoryState) :
    RegionExitAction → CTree E C (Array RuntimeValue × MemoryState × Option ControlFlowAction)
  | .regionYield vals
  | .regionExit vals 0     => return (#[], mem, some (.branch vals target))
  | .regionExit vals (n+1) => return (#[], mem, some (.regionExit vals n))   -- one label crossed
  | .return vals           => return (#[], mem, some (.return vals))

def add : WasmSSA.Semantics E C R WasmSSA.add := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.add lhs rhs)], mem, none)

def and : WasmSSA.Semantics E C R WasmSSA.and := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.and lhs rhs)], mem, none)

def block : WasmSSA.Semantics E C R WasmSSA.block := fun _ _ operands successors mem regions => do
  let #[body] := regions | fail
  let #[target] := successors | fail
  let (mem, result) ← runRegion body operands mem
  onRegionExit target mem result

def block_return : WasmSSA.Semantics E C R WasmSSA.block_return := fun _ _ operands _ mem _ =>
  return (#[], mem, some (.regionYield operands))

def branch_if : WasmSSA.Semantics E C R WasmSSA.branch_if := fun props _ operands successors mem _ => do
  let some (RuntimeValue.wasmInt _ condition) := operands[0]? | fail
  if condition = 0 then
    let some target := successors[0]? | fail
    return (#[], mem, some (.branch #[] target))
  else
    return (#[], mem, some (.regionExit (operands.extract 1) props.exitLevel))

def call : WasmSSA.Semantics E C R WasmSSA.call := fun properties _ operands _ mem _ => do
  -- The caller allocates slots for operands as locals
  let (mem, refs) ← operands.foldlM (init := (mem, #[])) fun (mem, refs) operand => do
      let .wasmInt ty val := operand | fail
      let (mem, pointer) ← monadLift (mem.alloc (UInt64.ofNat (ty.width / 8)))
      let mem ← match ty, val with
      | .i32, val => monadLift (mem.store pointer (UInt32.ofBitVec val).toByteArrayLE)
      | .i64, val => monadLift (mem.store pointer (UInt64.ofBitVec val).toByteArrayLE)
      return (mem, refs.push (RuntimeValue.wasmLocal ⟨ty⟩ pointer))
  interpretCall WasmSSA.callOpInterface properties refs mem
  -- TODO: when MemoryState gains the ability to free allocated slots,
  -- free them here to avoid leaking memory!

def clz : WasmSSA.Semantics E C R WasmSSA.clz := fun _ _ operands _ mem _ => do
  let [.wasmInt ty val] := operands.toList | fail
  return (#[.wasmInt ty (BitVec.clz val)], mem, none)

def const : WasmSSA.Semantics E C R WasmSSA.const := fun props _ _ _ mem _ =>
  match props with
  | .integerConst val ty => return (#[.wasmInt ty (BitVec.ofInt ty.width val)], mem, none)

def ctz : WasmSSA.Semantics E C R WasmSSA.ctz := fun _ _ operands _ mem _ => do
  let [.wasmInt ty val] := operands.toList | fail
  return (#[.wasmInt ty (BitVec.ctz val)], mem, none)

def div_si : WasmSSA.Semantics E C R WasmSSA.div_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  if rhs = 0 ∨ (lhs = BitVec.intMin _ ∧ rhs = -1) then fail
  return (#[.wasmInt ty (BitVec.sdiv lhs rhs)], mem, none)

def div_ui : WasmSSA.Semantics E C R WasmSSA.div_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  if rhs = 0 then fail
  return (#[.wasmInt ty (BitVec.udiv lhs rhs)], mem, none)

def eq : WasmSSA.Semantics E C R WasmSSA.eq := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs = rhs then WasmTrue else WasmFalse], mem, none)

def eqz : WasmSSA.Semantics E C R WasmSSA.eqz := fun _ _ operands _ mem _ => do
  let [.wasmInt _ val] := operands.toList | fail
  return (#[if val=0 then WasmTrue else WasmFalse], mem, none)

def extend : WasmSSA.Semantics E C R WasmSSA.extend := fun props _ operands _ mem _ => do
  let [.wasmInt ty val] := operands.toList | fail
  let bitsToTake := props.bitsToTake
  let wrapped := val.setWidth bitsToTake
  let extended := wrapped.signExtend ty.width
  return (#[.wasmInt ty extended], mem, none)

def extend_i32_s : WasmSSA.Semantics E C R WasmSSA.extend_i32_s := fun _ _ operands _ mem _ => do
  let [.wasmInt _ val] := operands.toList | fail
  let wrapped := val.setWidth WasmSSA.IntegerType.i32.width
  let extended := wrapped.signExtend WasmSSA.IntegerType.i64.width
  return (#[.wasmInt WasmSSA.IntegerType.i64 extended], mem, none)

def extend_i32_u : WasmSSA.Semantics E C R WasmSSA.extend_i32_u := fun _ _ operands _ mem _ => do
  let [.wasmInt _ val] := operands.toList | fail
  let extended := val.setWidth WasmSSA.IntegerType.i64.width
  return (#[.wasmInt WasmSSA.IntegerType.i64 extended], mem, none)

def func : WasmSSA.Semantics E C R WasmSSA.func := fun _ _ _ _ _ _ => fail

def ge_si : WasmSSA.Semantics E C R WasmSSA.ge_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if rhs.sle lhs then WasmTrue else WasmFalse], mem, none)

def ge_ui : WasmSSA.Semantics E C R WasmSSA.ge_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs ≥ rhs then WasmTrue else WasmFalse], mem, none)

def gt_si : WasmSSA.Semantics E C R WasmSSA.gt_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if rhs.slt lhs then WasmTrue else WasmFalse], mem, none)

def gt_ui : WasmSSA.Semantics E C R WasmSSA.gt_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs > rhs then WasmTrue else WasmFalse], mem, none)

def _if : WasmSSA.Semantics E C R WasmSSA.if := fun _ _ operands successors mem regions => do
  let some (RuntimeValue.wasmInt _ condition) := operands[0]? | fail
  let #[thenBranch, elseBranch] := regions | fail
  let #[successor] := successors | fail
  let (mem, result) ← runRegion (if condition ≠ 0 then thenBranch else elseBranch) (operands.extract 1) mem
  onRegionExit successor mem result

def le_si : WasmSSA.Semantics E C R WasmSSA.le_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs.sle rhs then WasmTrue else WasmFalse], mem, none)

def le_ui : WasmSSA.Semantics E C R WasmSSA.le_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs ≤ rhs then WasmTrue else WasmFalse], mem, none)

def _local : WasmSSA.Semantics E C R WasmSSA.local := fun props _ _ _ mem _ => do
  let (mem, pointer) ← match props.type with
    | .numeric (.integer ty) => do
      let (mem, pointer) ← monadLift (mem.alloc (UInt64.ofNat (ty.width / 8)))
      let mem ← match ty with
      | .i32 => monadLift (mem.store pointer (UInt32.ofNat 0).toByteArrayLE)
      | .i64 => monadLift (mem.store pointer (UInt64.ofNat 0).toByteArrayLE)
      pure (mem, pointer)

  return (#[RuntimeValue.wasmLocal (WasmSSA.LocalRefType.mk props.type) pointer], mem, none)

def local_get : WasmSSA.Semantics E C R WasmSSA.local_get := fun _ _ operands _ mem _ => do
  let #[localVar] := operands | fail
  let .wasmLocal localRefType p := localVar | fail
  let .ok value := (
    match localRefType.elementType with
    | .numeric (.integer .i32) => (mem.load p 4).map (
      fun a => RuntimeValue.wasmInt .i32 (ByteArray.toBitVecLE a 32))
    | .numeric (.integer .i64) => (mem.load p 8).map (
      fun a => RuntimeValue.wasmInt .i64 (ByteArray.toBitVecLE a 64)))
  | fail
  return (#[value], mem, none)

def local_tee : WasmSSA.Semantics E C R WasmSSA.local_tee := fun _ _ operands _ mem _ => do
  let #[localVar, val] := operands | fail
  let .wasmLocal localRefType p := localVar | fail
  let .ok mem := (
    match val with
    | .wasmInt ty val => do
      if ty ≠ localRefType.elementType then Interp.fail none
      match ty, val with
      | .i32, val => mem.store p (UInt32.ofBitVec val).toByteArrayLE
      | .i64, val => mem.store p (UInt64.ofBitVec val).toByteArrayLE
    | _ => .fail none)
  | fail
  return (#[val], mem, none)

def local_set : WasmSSA.Semantics E C R WasmSSA.local_set := fun props types operands successors mem regions => do
  let (_, mem, action) ← WasmSSA.Semantics.local_tee props types operands successors mem regions
  return (#[], mem, action)

def loop : WasmSSA.Semantics E C R WasmSSA.loop := fun _ _ operands successors mem regions => do
  let #[body] := regions | fail
  let #[successor] := successors | fail
  CTree.iter (fun (vals, mem) => do
      let (mem, result) ← runRegion body vals mem
      match result with
      | .regionExit vals 0 => return .inl (vals, mem)
      | .regionExit vals (n+1) => return .inr (#[], mem, some (.regionExit vals n))
      | .regionYield vals => return .inr (#[], mem, some (.branch vals successor))
      | .return vals => return .inr (#[], mem, some (.return vals)))
    (operands, mem)

def lt_si : WasmSSA.Semantics E C R WasmSSA.lt_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs.slt rhs then WasmTrue else WasmFalse], mem, none)

def lt_ui : WasmSSA.Semantics E C R WasmSSA.lt_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs < rhs then WasmTrue else WasmFalse], mem, none)

def mul : WasmSSA.Semantics E C R WasmSSA.mul := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.mul lhs rhs)], mem, none)

def ne : WasmSSA.Semantics E C R WasmSSA.ne := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[if lhs ≠ rhs then WasmTrue else WasmFalse], mem, none)

def or : WasmSSA.Semantics E C R WasmSSA.or := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.or lhs rhs)], mem, none)

def popcnt : WasmSSA.Semantics E C R WasmSSA.popcnt := fun _ _ operands _ mem _ => do
  let [.wasmInt ty val] := operands.toList | fail
  return (#[.wasmInt ty (BitVec.cpop val)], mem, none)

def rem_si : WasmSSA.Semantics E C R WasmSSA.rem_si := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  if rhs = 0 then fail
  return (#[.wasmInt ty (BitVec.srem lhs rhs)], mem, none)

def rem_ui : WasmSSA.Semantics E C R WasmSSA.rem_ui := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  if rhs = 0 then fail
  return (#[.wasmInt ty (BitVec.umod lhs rhs)], mem, none)

def _return : WasmSSA.Semantics E C R WasmSSA.return := fun _ _ operands _ mem _ => do
  return (#[], mem, some (.return operands))

def rotl : WasmSSA.Semantics E C R WasmSSA.rotl := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  let rhs := rhs.toNat % ty.width
  return (#[.wasmInt ty (BitVec.rotateLeft lhs rhs)], mem, none)

def rotr : WasmSSA.Semantics E C R WasmSSA.rotr := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  let rhs := rhs.toNat % ty.width
  return (#[.wasmInt ty (BitVec.rotateRight lhs rhs)], mem, none)

def select : WasmSSA.Semantics E C R WasmSSA.select := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs, .wasmInt ty'' cond] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  if cond ≠ 0 then
    return (#[.wasmInt ty lhs], mem, none)
  else
    return (#[.wasmInt ty rhs], mem, none)

def shl : WasmSSA.Semantics E C R WasmSSA.shl := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  let rhs := rhs.toNat % ty.width
  return (#[.wasmInt ty (BitVec.shiftLeft lhs rhs)], mem, none)

def shr_s : WasmSSA.Semantics E C R WasmSSA.shr_s := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  let rhs := rhs.toNat % ty.width
  return (#[.wasmInt ty (BitVec.sshiftRight lhs rhs)], mem, none)

def shr_u : WasmSSA.Semantics E C R WasmSSA.shr_u := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  let rhs := rhs.toNat % ty.width
  return (#[.wasmInt ty (BitVec.ushiftRight lhs rhs)], mem, none)

def sub : WasmSSA.Semantics E C R WasmSSA.sub := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.sub lhs rhs)], mem, none)

def wrap : WasmSSA.Semantics E C R WasmSSA.wrap := fun _ _ operands _ mem _ => do
  let [.wasmInt _ lhs] := operands.toList | fail
  let wrapped := lhs.setWidth WasmSSA.IntegerType.i32.width
  return (#[.wasmInt WasmSSA.IntegerType.i32 wrapped], mem, none)

def xor : WasmSSA.Semantics E C R WasmSSA.xor := fun _ _ operands _ mem _ => do
  let [.wasmInt ty lhs, .wasmInt ty' rhs] := operands.toList | fail
  if h: ty ≠ ty' then fail else
  let rhs := rhs.cast (by simp at h; subst h; rfl)
  return (#[.wasmInt ty (BitVec.xor lhs rhs)], mem, none)

end WasmSSA.Semantics

def WasmSSA.interpretOpCTree (opType : Veir.WasmSSA) : WasmSSA.Semantics E C R opType :=
  match opType with
  -- | .abs => WasmSSA.Semantics.abs
  | .add => WasmSSA.Semantics.add
  | .and => WasmSSA.Semantics.and
  | .block => WasmSSA.Semantics.block
  | .block_return => WasmSSA.Semantics.block_return
  | .branch_if => WasmSSA.Semantics.branch_if
  | .call => WasmSSA.Semantics.call
  -- | .ceil => WasmSSA.Semantics.ceil
  | .clz => WasmSSA.Semantics.clz
  | .const => WasmSSA.Semantics.const
  -- | .convert_s => WasmSSA.Semantics.convert_s
  -- | .convert_u => WasmSSA.Semantics.convert_u
  -- | .copysign => WasmSSA.Semantics.copysign
  | .ctz => WasmSSA.Semantics.ctz
  -- | .demote => WasmSSA.Semantics.demote
  -- | .div => WasmSSA.Semantics.div
  | .div_si => WasmSSA.Semantics.div_si
  | .div_ui => WasmSSA.Semantics.div_ui
  | .eq => WasmSSA.Semantics.eq
  | .eqz => WasmSSA.Semantics.eqz
  | .extend => WasmSSA.Semantics.extend
  | .extend_i32_s => WasmSSA.Semantics.extend_i32_s
  | .extend_i32_u => WasmSSA.Semantics.extend_i32_u
  -- | .floor => WasmSSA.Semantics.floor
  | .func => WasmSSA.Semantics.func
  -- | .ge => WasmSSA.Semantics.ge
  | .ge_si => WasmSSA.Semantics.ge_si
  | .ge_ui => WasmSSA.Semantics.ge_ui
  -- | .global => WasmSSA.Semantics.global
  -- | .global_get => WasmSSA.Semantics.global_get
  -- | .global_set => WasmSSA.Semantics.global_set
  -- | .gt => WasmSSA.Semantics.gt
  | .gt_si => WasmSSA.Semantics.gt_si
  | .gt_ui => WasmSSA.Semantics.gt_ui
  | .if => WasmSSA.Semantics._if
  -- | .import_func => WasmSSA.Semantics.import_func
  -- | .import_global => WasmSSA.Semantics.import_global
  -- | .importmem => WasmSSA.Semantics.importmem
  -- | .import_table => WasmSSA.Semantics.import_table
  -- | .le => WasmSSA.Semantics.le
  | .le_si => WasmSSA.Semantics.le_si
  | .le_ui => WasmSSA.Semantics.le_ui
  | .local => WasmSSA.Semantics._local
  | .local_get => WasmSSA.Semantics.local_get
  | .local_set => WasmSSA.Semantics.local_set
  | .local_tee => WasmSSA.Semantics.local_tee
  | .loop => WasmSSA.Semantics.loop
  -- | .lt => WasmSSA.Semantics.lt
  | .lt_si => WasmSSA.Semantics.lt_si
  | .lt_ui => WasmSSA.Semantics.lt_ui
  -- | .max => WasmSSA.Semantics.max
  -- | .memory => WasmSSA.Semantics.memory
  -- | .min => WasmSSA.Semantics.min
  | .mul => WasmSSA.Semantics.mul
  | .ne => WasmSSA.Semantics.ne
  -- | .nearest => WasmSSA.Semantics.nearest
  -- | .neg => WasmSSA.Semantics.neg
  | .or => WasmSSA.Semantics.or
  | .popcnt => WasmSSA.Semantics.popcnt
  -- | .promote => WasmSSA.Semantics.promote
  -- | .reinterpret => WasmSSA.Semantics.reinterpret
  | .rem_si => WasmSSA.Semantics.rem_si
  | .rem_ui => WasmSSA.Semantics.rem_ui
  | .return => WasmSSA.Semantics._return
  | .rotl => WasmSSA.Semantics.rotl
  | .rotr => WasmSSA.Semantics.rotr
  | .select => WasmSSA.Semantics.select
  | .shl => WasmSSA.Semantics.shl
  | .shr_s => WasmSSA.Semantics.shr_s
  | .shr_u => WasmSSA.Semantics.shr_u
  -- | .sqrt => WasmSSA.Semantics.sqrt
  | .sub => WasmSSA.Semantics.sub
  -- | .table => WasmSSA.Semantics.table
  -- | .trunc => WasmSSA.Semantics.trunc
  -- | .trunc_sat_si => WasmSSA.Semantics.trunc_sat_si
  -- | .trunc_sat_ui => WasmSSA.Semantics.trunc_sat_ui
  -- | .trunc_si => WasmSSA.Semantics.trunc_si
  -- | .trunc_ui => WasmSSA.Semantics.trunc_ui
  | .wrap => WasmSSA.Semantics.wrap
  | .xor => WasmSSA.Semantics.xor

end
