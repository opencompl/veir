module

public import Veir.Pass
public import Veir.PatternRewriter.Basic
import Veir.PatternRewriter.Puddle.ScopedExecution
import all Veir.PatternRewriter.Puddle.ScopedBuilders
import all Veir.OpCode
meta import Veir.Meta.Tactic.BVDecide
import all Veir.Data.RISCV.Reg.Basic
import all Veir.Data.RISCV.Reg.Lemmas
import all Veir.Dialects.RISCV.OpInfo
import all Veir.ForLean
import Veir.PatternRewriter.Puddle.Validity
import Veir.IR.Simp
import Veir.Passes.RISCVCombines.Simp

namespace Veir.RISCV

open Puddle.Scoped.Program Monadic

/-!
  RISC-V GlobalISel-style combines.

  The immediate-selection rewrites that used to live here (folding a materialized
  constant into the immediate form of a RISC-V op) are now performed during
  instruction selection in `isel-riscv64`, matching the gMIR op directly —
  mirroring LLVM's `PatGprImm` TableGen patterns. What remains here are algebraic
  simplifications over already-selected RISC-V ops. New RISC-V combines can be
  added to `combinePatterns`.

  The generic GlobalISel combines run on gMIR in `postlegalizer-combiner-riscv64` (see
  `Veir.Passes.Legalization.CombinerHelper`).
-/

/-- Families can have a variable number of operands. Close and check each
concrete instance once, before the greedy driver starts visiting roots. -/
abbrev CombineRule := MatchM Rewrite

abbrev Ready (q : CombineRule) := checked (reify q) = true

@[noinline] def compile (q : CombineRule) (h : Ready q := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  ⟨(pattern q h).compileDirect.run⟩

/-- The rule proofs establish validity of the lowering on the right. -/
theorem compile_eq (q : CombineRule) (h : Ready q) :
    (compile q h).run = (pattern q h).lower.compile.run :=
  (pattern q h).compileDirect_eq

abbrev AllReady (qs : List CombineRule) := qs.all (fun q => checked (reify q)) = true

/-- Preserve the order of alternatives, including the single-rule fast path. -/
def compileGroup (qs : List CombineRule) (ok : AllReady qs) : Puddle.CompiledPattern OpCode :=
  let ps := qs.attach.map fun q => compile q.val (List.all_eq_true.mp ok q.val q.property)
  match ps with
  | [p] => p
  | _ => ⟨RewritePattern.GreedyRewritePattern (ps.map (·.run)).toArray⟩

def register : MatchM Value := do
  value (← attr RegisterType)

/-- Export the matched value and its type so a consumer can require the
same result type without matching the load a second time. -/
def matchLbu : Matcher (.pair .value .type) := matcher do
  let addr ← register
  let ty ← attr RegisterType
  let load ← operation (.riscv .lbu) [addr] [ty]
  return (load.res 0).pair ty

def matchLi (test : RISCVImmediateProperties → Bool) :
    Matcher (.pair .value (.prop (.riscv .li))) := matcher do
  let li ← operation (.riscv .li) [] [← attr RegisterType] test
  return (li.res 0).pair li.properties

def ordered (commuted : Bool) (x y : Value) :=
  if commuted then [y, x] else [x, y]

/-- riscv.add x 0 -> x -/
def right_identity_zero_add_pattern : CombineRule := do
  let ty ← attr RegisterType (·.index.isNone)
  let x ← value ty
  let zero ← operation (.riscv .li) [] [ty] (fun p => p.value == 0)
  let add := root (.riscv .add) [x, zero.res 0] [ty]
  rewriteRoot add do replace [x]

def right_identity_zero_add : Puddle.CompiledPattern OpCode :=
  compile right_identity_zero_add_pattern

/-- `srlDst (width - 1) (sraDst _ x) -> srlDst (width - 1) x`, where `(srlDst,
    sraDst)` is `(riscv.srli, riscv.srai)` at `width = 64` and `(riscv.srliw,
    riscv.sraiw)` at `width = 32`: an arithmetic right shift never changes the top
    bit, so a subsequent logical shift by `width - 1` (which keeps only that bit)
    doesn't care what the `sra`'s own shift amount was. Mirrors LLVM's generic
    (division-agnostic) `DAGCombiner::visitSRL` rule
    `fold (srl (sra X, Y), 31) -> (srl X, 31)` (there `31` is `OpSizeInBits - 1`,
    i.e. `63` at `i64`). This -- not a `k = 1` special case in the `sdiv` lowering
    itself -- is what shortens `sdiv x, 2`'s codegen relative to the general
    `sdiv x, 2^k` sequence: the correction shift's amount `W - k` only happens to
    coincide with `W - 1` when `k = 1`.
    https://github.com/llvm/llvm-project/blob/2e87cf8c2b8ec6453ccfa7e448d5b33f1d71a2ca/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L11628-L11633 -/
def srl_sra_signbitGen_pattern (srlDst : Riscv)
    (hSrl : Riscv.propertiesOf srlDst = RISCVImmediateProperties) (sraDst : Riscv) (width : Nat) :
    CombineRule := do
  let x ← register
  let sra ← operation (.riscv sraDst) [x] [← attr RegisterType]
  let shift := root (.riscv srlDst) [sra.res 0] [← attr RegisterType]
    (fun props => (cast hSrl props : RISCVImmediateProperties).value.toInt = (width : Int) - 1)
  rewriteRoot shift do
    let ty ← createType (RegisterType.mk .int none)
    let result ← createOp (.riscv srlDst) [x] [ty] shift.properties
    replace [result.get 0]

def srl_sra_signbitGen (srlDst : Riscv)
    (hSrl : Riscv.propertiesOf srlDst = RISCVImmediateProperties) (sraDst : Riscv) (width : Nat)
    (ok : Ready (srl_sra_signbitGen_pattern srlDst hSrl sraDst width) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (srl_sra_signbitGen_pattern srlDst hSrl sraDst width) ok

def srl_sra_signbit := srl_sra_signbitGen .srli rfl .srai 64

/-- `i32` analogue of `srl_sra_signbit`: `riscv.srliw 31 (riscv.sraiw _ x) ->
    riscv.srliw 31 x`. -/
def srlw_sraw_signbit := srl_sra_signbitGen .srliw rfl .sraiw 32

/-- Drop `riscv.srli 63 (riscv.slli 63 X)` when `X` is defined by a comparison
    op that's already guaranteed to produce exactly 0 or 1 (bits 63:1 clear).
    `slli 63` isolates bit 0 of `X` into bit 63, and `srli 63` moves it back
    down to bit 0 -- for such an `X` that round trip is the identity, so both
    shifts (and the `X` they wrap) can be replaced by `X` itself. We don't need
    `X`'s properties here (unlike `srl_sra_signbitGen`, which reads the inner
    op's shift amount), so no `propertiesOf`/`cast` dance is needed to support
    a generic inner opcode.

    LLVM: the comparison ops all produce a `ZeroOrOneBooleanContent` boolean
    (declared in the `RISCVTargetLowering` constructor), so the generic
    DAGCombiner folds the `(srl (shl X, XLen-1), XLen-1)` round trip away through
    known/demanded bits -- there is no RISC-V-specific peephole for it.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVISelLowering.cpp#L919 -/
def drop_slli_srli_boolGen_pattern (boolDst : Riscv) (arity : Nat) : CombineRule := do
  let operands ← (List.range arity).mapM fun _ => register
  let b ← operation (.riscv boolDst) operands [← attr RegisterType]
  let shl ← operation (.riscv .slli) [b.res 0] [← attr RegisterType] (fun p => p.value == 63)
  let shr := root (.riscv .srli) [shl.res 0] [← attr RegisterType] (fun p => p.value == 63)
  rewriteRoot shr do replace [b.res 0]

def drop_slli_srli_boolGen (boolDst : Riscv) (arity : Nat)
    (ok : Ready (drop_slli_srli_boolGen_pattern boolDst arity) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (drop_slli_srli_boolGen_pattern boolDst arity) ok

/-- Drop `riscv.andi 1 (riscv.srli 63 X)`: the `srli 63` already leaves only bit 0, which the mask
    keeps. Legalizing a `g_brcond` on an `i1` masks it with a `g_and` of 1, and a cast of that
    `i1` to a register is reconciled as `srli 63 (slli 63 _)`.

    LLVM: the generic DAGCombiner and the GlobalISel `redundant_and` combine drop the mask through
    known bits. -/
def drop_andi_one_srli_pattern : CombineRule := do
  let x ← register
  let ty ← attr RegisterType
  let shr ← operation (.riscv .srli) [x] [ty] (fun p => p.value == 63)
  let mask := root (.riscv .andi) [shr.res 0] [ty] (fun p => p.value == 1)
  rewriteRoot mask do replace [shr.res 0]

def drop_andi_one_srli : Puddle.CompiledPattern OpCode :=
  compile drop_andi_one_srli_pattern

/-- `riscv.slt` produces exactly 0 or 1. -/
def drop_slli_srli_slt := drop_slli_srli_boolGen .slt 2

/-- `riscv.sltu` produces exactly 0 or 1. -/
def drop_slli_srli_sltu := drop_slli_srli_boolGen .sltu 2

/-- `riscv.slti` produces exactly 0 or 1. -/
def drop_slli_srli_slti := drop_slli_srli_boolGen .slti 1

/-- `riscv.sltiu` produces exactly 0 or 1. -/
def drop_slli_srli_sltiu := drop_slli_srli_boolGen .sltiu 1

/-- `riscv.seqz` produces exactly 0 or 1. -/
def drop_slli_srli_seqz := drop_slli_srli_boolGen .seqz 1

/-- `riscv.snez` produces exactly 0 or 1. -/
def drop_slli_srli_snez := drop_slli_srli_boolGen .snez 1

/-- `riscv.sltz` produces exactly 0 or 1. -/
def drop_slli_srli_sltz := drop_slli_srli_boolGen .sltz 1

/-- `riscv.sgtz` produces exactly 0 or 1. -/
def drop_slli_srli_sgtz := drop_slli_srli_boolGen .sgtz 1

/-- `riscv.<ext> (riscv.<ext> x) -> riscv.<ext> x` for an idempotent width
    extension `ext` (`zextw` or `sextw`): the inner op already establishes the
    high-bit pattern (bits 63:32 clear, or a copy of bit 31) that the outer one
    would, so the outer is redundant and its result forwards to the inner op.

    LLVM: `zext.w` is `add.uw rd, rs, x0` and `sext.w` is `addiw rd, rs, 0`;
    either way a redundant re-extension of an already-extended value is folded
    away generically (by `SimplifyDemandedBits`, or by sext.w removal --
    `hasAllNBitUsers` treats an outer `sext.w` as a low-32-bit user).
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L120 -/
def drop_redundant_ext_pattern (ext : Riscv) : CombineRule := do
  let x ← register
  let inner ← operation (.riscv ext) [x] [← attr RegisterType]
  let outer := root (.riscv ext) [inner.res 0] [← attr RegisterType]
  rewriteRoot outer do replace [inner.res 0]

def drop_redundant_ext (ext : Riscv)
    (ok : Ready (drop_redundant_ext_pattern ext) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (drop_redundant_ext_pattern ext) ok

/-- `riscv.zextw (riscv.zextw x) -> riscv.zextw x`. -/
def zextw_zextw := drop_redundant_ext .zextw

/-- `riscv.sextw (riscv.sextw x) -> riscv.sextw x`. -/
def sextw_sextw := drop_redundant_ext .sextw

/-- Byte- and half-word mirrors of `zextw_zextw`/`sextw_sextw`. Each extension is
    idempotent (`ext (ext x) = ext x`) regardless of width, since the inner op
    already establishes exactly the high-bit pattern the outer one would. -/
def zextb_zextb := drop_redundant_ext .zextb
def zexth_zexth := drop_redundant_ext .zexth
def sextb_sextb := drop_redundant_ext .sextb
def sexth_sexth := drop_redundant_ext .sexth

/-- `riscv.zextw (riscv.zextb x) -> riscv.zextb x`. A byte zero-extension
    already clears every bit which `zextw` would clear.

    LLVM: InstCombine's common cast rewrite eliminates a cast-of-cast when
    `isEliminableCastPair` selects a replacement opcode.
    https://github.com/llvm/llvm-project/blob/c536b0aa030474672e293dccdb27b97c36c4e1af/llvm/lib/Transforms/InstCombine/InstCombineCasts.cpp#L222-L241 -/
def zextw_zextb_pattern : CombineRule := do
  let x ← register
  let ty ← attr RegisterType
  let byte ← operation (.riscv .zextb) [x] [ty]
  let word := root (.riscv .zextw) [byte.res 0] [ty]
  rewriteRoot word do replace [byte.res 0]

def zextw_zextb : Puddle.CompiledPattern OpCode :=
  compile zextw_zextb_pattern

/-- `riscv.zextb (riscv.lbu addr) -> riscv.lbu addr`.  An `lbu` has already
    cleared bits 63:8, so the additional byte extension is redundant.
    Forwarding its existing SSA result preserves the load's position and memory
    snapshot, including for shared or volatile loads.

    LLVM: DAGCombiner removes the redundant mask through demanded-bits
    simplification before folding extended loads.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L7872-L7897 -/
def zextb_lbu_pattern : CombineRule := do
  let byte ← useMatcher matchLbu
  let ext := root (.riscv .zextb) [byte.fst] [byte.snd]
  rewriteRoot ext do replace [byte.fst]

def zextb_lbu : Puddle.CompiledPattern OpCode :=
  compile zextb_lbu_pattern

/-- `riscv.andi 255 (riscv.lbu addr) -> riscv.lbu addr`: the `andi` form of
    `zextb_lbu`. Legalizing a `g_zext` of an `i8` load gives
    `g_and (g_anyext load), 255`, which selects to this `andi`. As in `zextb_lbu`,
    forwarding the existing load result keeps the load where it is.

    LLVM: as for `zextb_lbu`, the mask is dropped by demanded/known bits, and
    `zextloadi8` selects to `LBU`.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L7872-L7897 -/
def andi_255_lbu_pattern : CombineRule := do
  let byte ← useMatcher matchLbu
  let mask := root (.riscv .andi) [byte.fst] [byte.snd] (fun p => p.value == 255)
  rewriteRoot mask do replace [byte.fst]

def andi_255_lbu : Puddle.CompiledPattern OpCode :=
  compile andi_255_lbu_pattern

/-- `li c` whose value fits the signed 12-bit immediate of `addi`. `0` is left to
    `right_identity_zero_add`. -/
def liFitsSImm12 (props : RISCVImmediateProperties) : Bool :=
  props.value != 0#64 && -2048 ≤ props.value.toInt && props.value.toInt ≤ 2047

/-- `riscv.add x (riscv.li c) -> riscv.addi x c` (and `riscv.add (riscv.li c) x`
    unless `liFirst` is false) when `c` fits a signed 12-bit immediate. `addi`
    sign-extends its 12-bit immediate, which for such a `c` is `li c`'s
    materialized value. The `getelementptr` lowering adds a constant index that
    reached it as a `g_constant` with a register `add`, which this folds.

    LLVM: `PatGprSimm12<add, ADDI>`.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfo.td#L1557 -/
def add_li_to_addi_pattern (liFirst : Bool) : CombineRule := do
  let ty ← attr RegisterType (·.index.isNone)
  let x ← value ty
  let c ← useMatcher (matchLi liFitsSImm12)
  let add := root (.riscv .add) (ordered liFirst x c.fst) [ty]
  rewriteRoot add do
    let props ← native (I := Puddle.Handle OpCode (.prop (.riscv .li)))
      (O := Puddle.Handle OpCode (.prop (.riscv .addi))) c.snd (fun p => some p)
    let sum ← createOp (.riscv .addi) [x] [ty] props
    replace [sum.get 0]

def add_li_to_addi : Puddle.CompiledPattern OpCode :=
  compile (add_li_to_addi_pattern false)

def add_li_to_addi_commuted : Puddle.CompiledPattern OpCode :=
  compile (add_li_to_addi_pattern true)

/-- `and x (li 0xffffffff) -> zextw x`, in either operand order. Preserve the
    root's result type; existing DCE handles the mask when it becomes unused.

    LLVM GlobalISel imports `ADD_UWPat`'s RV64+Zba rule, selecting
    `and GPR, 0xFFFFFFFF` as `ADD_UW GPR, X0` (the `zext.w` alias).
    https://github.com/llvm/llvm-project/blob/99a148b807da7942d629fd8e807d12026fcb5e20/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L758-L764 -/
def and_li_to_zextw_pattern (liFirst : Bool) : CombineRule := do
  let x ← register
  let c ← useMatcher (matchLi fun p => p.value == 0xffffffff#64)
  let ty ← attr RegisterType
  let mask := root (.riscv .and) (ordered liFirst x c.fst) [ty]
  rewriteRoot mask do
    let ext ← createOp (.riscv .zextw) [x] [ty]
    replace [ext.get 0]

def and_li_to_zextw : Puddle.CompiledPattern OpCode :=
  compile (and_li_to_zextw_pattern false)

def and_li_to_zextw_commuted : Puddle.CompiledPattern OpCode :=
  compile (and_li_to_zextw_pattern true)

/-- Apply `riscv.sextw` to the register results of an interpreted operation. -/
abbrev sextwResults : Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction) →
    Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction) :=
  Functor.map fun (values, mem, action) =>
    (values.map fun | .reg r => .reg (Data.RISCV.sextw r) | value => value, mem, action)

/-- On an operation that returns the single register `r`, `sextwResults` changes
    nothing iff `sextw r = r`. -/
theorem sextwResults_reg_eq_self_iff :
    sextwResults (.ok (#[.reg r], mem, action)) = .ok (#[.reg r], mem, action) ↔
      Data.RISCV.sextw r = r := by
  simp [sextwResults, Functor.map]

/-- `op`, with `arity` register operands and properties accepted by `property`, always returns a
    sign-extended 32-bit value. Applying `riscv.sextw` to its result has no effect. -/
def IsSignExtendingOpW (op : Riscv) (arity : Nat)
    (property : Puddle.PropertyMatcher (OpCode.riscv op)) : Prop :=
  match arity with
  | 0 => ∀ props resultTypes blockOperands mem, property props →
      let run := Riscv.interpretOp' op props resultTypes #[] blockOperands mem
      sextwResults run = run
  | 1 => ∀ props resultTypes rs1 blockOperands mem, property props →
      let run := Riscv.interpretOp' op props resultTypes #[.reg rs1] blockOperands mem
      sextwResults run = run
  | 2 => ∀ props resultTypes rs1 rs2 blockOperands mem, property props →
      let run := Riscv.interpretOp' op props resultTypes #[.reg rs1, .reg rs2] blockOperands mem
      sextwResults run = run
  | _ => False

/-- `riscv.sextw (op …) -> op …` when `op` already returns a sign-extended
    32-bit value.

    LLVM (GlobalISel): after instruction selection, `RISCVOptWInstrs` deletes
    every `sext.w` whose input comes from an instruction marked
    `IsSignExtendingOpW` (`-riscv-disable-sextw-removal` turns this off).

    Detection of sign extending word-variant operations:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L381-L388
    Deletion:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L701-L751

    The registration wrapper checks `IsSignExtendingOpW` for each producer. -/
def sextw_signExtendingOpW_pattern (producer : Riscv) (arity : Nat)
    (property : Puddle.PropertyMatcher (OpCode.riscv producer) := fun _ => true) :
    CombineRule := do
  let operands ← (List.range arity).mapM fun _ => register
  let ty ← attr RegisterType
  let inner ← operation (.riscv producer) operands [ty] property
  let ext := root (.riscv .sextw) [inner.res 0] [ty]
  rewriteRoot ext do replace [inner.res 0]

def sextw_signExtendingOpW (producer : Riscv) (arity : Nat)
    (property : Puddle.PropertyMatcher (OpCode.riscv producer) := fun _ => true)
    (_signExtending : IsSignExtendingOpW producer arity property := by
      simp only [IsSignExtendingOpW, Riscv.interpretOp', riscvLoad, sextwResults_reg_eq_self_iff,
        Interp.pure_eq, Interp.bind_ok, bind_assoc, map_bind,
        Interp.bind_eq_bind_iff] <;> veir_bv_decide)
    (ok : Ready (sextw_signExtendingOpW_pattern producer arity property) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (sextw_signExtendingOpW_pattern producer arity property) ok

/-- Loads. `lw`, `lh` and `lb` sign-extend the loaded word, half or byte, and
    `lhu` and `lbu` zero-extend a value of at most 16 bits.
    Either way the result is a sign-extended 32-bit value.

    This mirrors an LLVM post-legalizer combine and should move to a
    post-legalization combine pass once `legalize` widens `icmp` operands:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L722-L796 -/
def sextw_lw := sextw_signExtendingOpW .lw 1
def sextw_lh := sextw_signExtendingOpW .lh 1
def sextw_lb := sextw_signExtendingOpW .lb 1
def sextw_lhu := sextw_signExtendingOpW .lhu 1
def sextw_lbu := sextw_signExtendingOpW .lbu 1

/-- Instructions that compute a 32-bit result and sign-extend it to 64 bits: the
    word instructions (`*w`) and `lui`.

    LLVM: these instructions are marked `IsSignExtendingOpW`.
    See documentation of `sextw_signExtendingOpW_pattern`.-/
def sextw_addw := sextw_signExtendingOpW .addw 2
def sextw_addiw := sextw_signExtendingOpW .addiw 1
def sextw_subw := sextw_signExtendingOpW .subw 2
def sextw_mulw := sextw_signExtendingOpW .mulw 2
def sextw_divw := sextw_signExtendingOpW .divw 2
def sextw_divuw := sextw_signExtendingOpW .divuw 2
def sextw_remw := sextw_signExtendingOpW .remw 2
def sextw_remuw := sextw_signExtendingOpW .remuw 2
def sextw_sllw := sextw_signExtendingOpW .sllw 2
def sextw_slliw := sextw_signExtendingOpW .slliw 1
def sextw_srlw := sextw_signExtendingOpW .srlw 2
def sextw_srliw := sextw_signExtendingOpW .srliw 1
def sextw_sraw := sextw_signExtendingOpW .sraw 2
def sextw_sraiw := sextw_signExtendingOpW .sraiw 1
def sextw_rolw := sextw_signExtendingOpW .rolw 2
def sextw_rorw := sextw_signExtendingOpW .rorw 2
def sextw_roriw := sextw_signExtendingOpW .roriw 1
def sextw_packw := sextw_signExtendingOpW .packw 2
def sextw_lui := sextw_signExtendingOpW .lui 0

/-- Counts. `cpop`, `clz` and `ctz` and their word versions return at most 64, whose
    upper bits are all zero.

    LLVM: these instructions are marked `IsSignExtendingOpW`.
    See documentation of `sextw_signExtendingOpW_pattern`.-/
def sextw_cpop := sextw_signExtendingOpW .cpop 1
def sextw_cpopw := sextw_signExtendingOpW .cpopw 1
def sextw_clz := sextw_signExtendingOpW .clz 1
def sextw_clzw := sextw_signExtendingOpW .clzw 1
def sextw_ctz := sextw_signExtendingOpW .ctz 1
def sextw_ctzw := sextw_signExtendingOpW .ctzw 1

/-- Comparisons and bit extracts. Each returns 0 or 1, which is trivially a
    sign-extended 32-bit value.

    LLVM: these instructions are marked `IsSignExtendingOpW`.
    See documentation of `sextw_signExtendingOpW_pattern`.-/
def sextw_slt := sextw_signExtendingOpW .slt 2
def sextw_sltu := sextw_signExtendingOpW .sltu 2
def sextw_slti := sextw_signExtendingOpW .slti 1
def sextw_sltiu := sextw_signExtendingOpW .sltiu 1
def sextw_bext := sextw_signExtendingOpW .bext 2
def sextw_bexti := sextw_signExtendingOpW .bexti 1

/-- Byte and half extensions. `sextb` and `sexth` sign-extend a byte or half, and
    `zexth` and `packh` zero-extend at most 16 bits.

    LLVM: these instructions are marked `IsSignExtendingOpW`.
    See documentation of `sextw_signExtendingOpW_pattern`.-/
def sextw_sextb := sextw_signExtendingOpW .sextb 1
def sextw_sexth := sextw_signExtendingOpW .sexth 1
def sextw_zexth := sextw_signExtendingOpW .zexth 1
def sextw_packh := sextw_signExtendingOpW .packh 2

/-- Instructions whose result is sign-extended only for some immediates.

    LLVM: the operand-dependent cases of `isSignExtendingOpW`.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L390-L405 -/
def sextw_srai := sextw_signExtendingOpW .srai 1 (fun p => 32#6 ≤ p.immField 6)
def sextw_srli := sextw_signExtendingOpW .srli 1 (fun p => 32#6 < p.immField 6)
def sextw_andi := sextw_signExtendingOpW .andi 1 (fun p => !(p.immField 12).msb)
def sextw_ori := sextw_signExtendingOpW .ori 1 (fun p => (p.immField 12).msb)

/-- `riscv.zextw (riscv.slliw (riscv.lbu addr), shamt) ->
    riscv.slli (riscv.lbu addr), shamt`, where `shamt` is 8, 16, or 24.
    The `lbu` source is already zero-extended, so the full-width shift has the
    same result and exposes the byte-insertion form selected by LLVM.

    LLVM: DAGCombiner rewrites `zext (shl (zext x), cst)` to the wider `shl`
    when the shift does not discard set bits.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L15353-L15382 -/
def zextw_slliw_lbu_pattern (shamt : BitVec 64) : CombineRule := do
  let byte ← useMatcher matchLbu
  let word ← operation (.riscv .slliw) [byte.fst] [← attr RegisterType] (fun p => p.value == shamt)
  let ty ← attr RegisterType
  let ext := root (.riscv .zextw) [word.res 0] [ty]
  rewriteRoot ext do
    let shift ← createOp (.riscv .slli) [byte.fst] [ty] (.literal (.mk shamt))
    replace [shift.get 0]

def zextw_slliw_lbu (shamt : BitVec 64)
    (ok : Ready (zextw_slliw_lbu_pattern shamt) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (zextw_slliw_lbu_pattern shamt) ok

/-- `or (lbu lo) (slli (lbu hi), 8) -> packh lo hi`.

    This mirrors an LLVM instruction-selection rewrite and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrite:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L636-L638 -/
def packh_low_bytes_pattern (commuted : Bool) :
    CombineRule := do
  let lo ← useMatcher matchLbu
  let hi ← useMatcher matchLbu
  let shift ← operation (.riscv .slli) [hi.fst] [← attr RegisterType] (fun p => p.value == 8)
  let ty ← attr RegisterType
  let combine := root (.riscv .or) (ordered commuted lo.fst (shift.res 0)) [ty]
  rewriteRoot combine do
    let pack ← createOp (.riscv .packh) [lo.fst, hi.fst] [ty]
    replace [pack.get 0]

/-- `or (slli (lbu b2), 16) (slli (lbu b3), 24) ->
    slli (packh b2 b3), 16`.  Both operand orders are matched.

    This mirrors LLVM instruction-selection rewrites and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrites for RV32 and RV64:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L656-L658
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L676-L681 -/
def packh_high_bytes_pattern (commuted : Bool) :
    CombineRule := do
  let b2 ← useMatcher matchLbu
  let b3 ← useMatcher matchLbu
  let lo ← operation (.riscv .slli) [b2.fst] [← attr RegisterType] (fun p => p.value == 16)
  let hi ← operation (.riscv .slli) [b3.fst] [← attr RegisterType] (fun p => p.value == 24)
  let ty ← attr RegisterType
  let combine := root (.riscv .or) (ordered commuted (lo.res 0) (hi.res 0)) [ty]
  rewriteRoot combine do
    let pack ← createOp (.riscv .packh) [b2.fst, b3.fst] [ty]
    let shifted ← createOp (.riscv .slli) [pack.get 0] [ty] (.literal (.mk 16))
    replace [shifted.get 0]

/-- `or (lbu lo) (slli (lbu hi), 8) -> packh lo hi`.

    This mirrors an LLVM instruction-selection rewrite and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrite:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L636-L638 -/
def packh_low_bytes : Puddle.CompiledPattern OpCode :=
  compile (packh_low_bytes_pattern false)

/-- `or (slli (lbu hi), 8) (lbu lo) -> packh lo hi`.

    This mirrors an LLVM instruction-selection rewrite and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrite:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L636-L638 -/
def packh_low_bytes_commuted : Puddle.CompiledPattern OpCode :=
  compile (packh_low_bytes_pattern true)

/-- `or (slli (lbu b2), 16) (slli (lbu b3), 24) ->
    slli (packh b2 b3), 16`.

    This mirrors LLVM instruction-selection rewrites and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrites for RV32 and RV64:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L656-L658
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L676-L681 -/
def packh_high_bytes : Puddle.CompiledPattern OpCode :=
  compile (packh_high_bytes_pattern false)

/-- `or (slli (lbu b3), 24) (slli (lbu b2), 16) ->
    slli (packh b2 b3), 16`.

    This mirrors LLVM instruction-selection rewrites and should move to
    VeIR's instruction selection once it is ready.

    LLVM instruction-selection rewrites for RV32 and RV64:
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L656-L658
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVInstrInfoZb.td#L676-L681 -/
def packh_high_bytes_commuted : Puddle.CompiledPattern OpCode :=
  compile (packh_high_bytes_pattern true)

/-- `op`, with `arity` register operands, reads only bits 31:0 of each operand.
    Applying `riscv.zextw` to one of its operands has no effect. -/
def ReadsLowWord (op : Riscv) (arity : Nat) : Prop :=
  match arity with
  | 1 => ∀ props resultTypes rs1 blockOperands mem,
      Riscv.interpretOp' op props resultTypes #[.reg (Data.RISCV.zextw rs1)] blockOperands mem =
        Riscv.interpretOp' op props resultTypes #[.reg rs1] blockOperands mem
  | 2 => ∀ props resultTypes rs1 rs2 blockOperands mem,
      Riscv.interpretOp' op props resultTypes #[.reg (Data.RISCV.zextw rs1), .reg rs2]
          blockOperands mem =
        Riscv.interpretOp' op props resultTypes #[.reg rs1, .reg rs2] blockOperands mem ∧
      Riscv.interpretOp' op props resultTypes #[.reg rs1, .reg (Data.RISCV.zextw rs2)]
          blockOperands mem =
        Riscv.interpretOp' op props resultTypes #[.reg rs1, .reg rs2] blockOperands mem
  | _ => False

/-- Bypass a unary producer at one operand of a consumer, preserving the consumer's
    result type and properties. The caller must establish that the consumer ignores
    the producer's changes. -/
def drop_unary_operand_pattern (srcOp dst : Riscv) (arity index : Nat)
    (matchProperties : Riscv.propertiesOf srcOp → Bool := fun _ => true) :
    CombineRule := do
  let ty ← attr RegisterType
  let src ← value ty
  let producer ← operation (.riscv srcOp) [src] [ty] matchProperties
  let operands ← (List.range arity).mapM fun i =>
    if i = index then pure (producer.res 0) else register
  let result ← attr RegisterType
  let user := root (.riscv dst) operands [result]
  rewriteRoot user do
    let op ← createOp (.riscv dst) (operands.set index src) [result] user.properties
    replace [op.get 0]

/-- Drop `riscv.<ext>` operands (`ext` = `zextw`/`sextw`) feeding an op
    whose semantics use only operand bits 31:0. For these consumers the high 32
    bits of each source are ignored, and both extensions leave bits 31:0
    unchanged, so extending the source first is redundant.

    LLVM enumerates exactly which consumers demand only operand bits 31:0 in
    `hasAllNBitUsers` (RISCVOptWInstrs.cpp); for such a consumer a feeding
    `zext.w`/`sext.w` is redundant and drops out via `SimplifyDemandedBits` /
    sext.w removal.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L120

    The registration wrapper checks `ReadsLowWord` for each consumer. -/
def drop_ext_low_word_pattern (ext dst : Riscv) (arity index : Nat) : CombineRule :=
  drop_unary_operand_pattern ext dst arity index

def lowWordRules (ext dst : Riscv) (arity : Nat) :=
  (List.range arity).map fun i => drop_ext_low_word_pattern ext dst arity i

def drop_ext_low_word (ext dst : Riscv) (arity : Nat)
    (_readsLowWord : ReadsLowWord dst arity := by
      simp only [ReadsLowWord, Riscv.interpretOp', Interp.pure_eq, Interp.bind_ok,
        Interp.ok.injEq, Prod.mk.injEq, Array.mk.injEq, List.cons.injEq, RuntimeValue.reg.injEq] <;>
        veir_bv_decide)
    (ok : AllReady (lowWordRules ext dst arity) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compileGroup (lowWordRules ext dst arity) ok

/-- Remove an `andi` from a register shift's amount when it preserves all the
    amount bits: `lowMask = 63` for RV64 shifts and `31` for word shifts.
    Only operand 1 is bypassed; masking the data operand is not redundant.

    LLVM GlobalISel: `RISCVInstructionSelector::selectShiftMask` looks through
    masks containing every bit of `ShiftWidth - 1`, and through `G_ZEXT`.
    https://github.com/llvm/llvm-project/blob/99a148b807da7942d629fd8e807d12026fcb5e20/llvm/lib/Target/RISCV/GISel/RISCVInstructionSelector.cpp#L300-L337

    The guard tests the low bits of the immediate property. Truncating it to
    12 bits and sign-extending it for ANDI preserves those five or six bits. -/
def drop_shift_amount_mask_pattern (dst : Riscv) (lowMask : BitVec 64) :
    CombineRule :=
  drop_unary_operand_pattern .andi dst 2 1
    (fun props => props.value &&& lowMask == lowMask)

def drop_shift_amount_mask (dst : Riscv) (lowMask : BitVec 64)
    (ok : Ready (drop_shift_amount_mask_pattern dst lowMask) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (drop_shift_amount_mask_pattern dst lowMask) ok

/-- Full-width shifts ignore bits 63:6 of the amount, so `zextw` is redundant
    there even though it is not redundant on the data operand. Word shifts
    already use `drop_ext_low_word` for both operands; do not register a second
    zero-extension rule for them. LLVM provenance is the same `selectShiftMask`
    rule cited above. -/
def drop_zextw_shift_amount_pattern (dst : Riscv) : CombineRule :=
  drop_unary_operand_pattern .zextw dst 2 1

def drop_zextw_shift_amount (dst : Riscv)
    (ok : Ready (drop_zextw_shift_amount_pattern dst) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (drop_zextw_shift_amount_pattern dst) ok

/-- `riscv.addw (riscv.zextw x), y -> riscv.addw x, y`, and symmetrically for
    the right operand. `addw` reads only the low 32 bits of each source.
    LLVM: `ADDW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L156 -/
def drop_zextw_addw := drop_ext_low_word .zextw .addw 2

/-- `riscv.addiw (riscv.zextw x), imm -> riscv.addiw x, imm`.
    LLVM: `ADDIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L155 -/
def drop_zextw_addiw := drop_ext_low_word .zextw .addiw 1

/-- `riscv.roriw (riscv.zextw x), imm -> riscv.roriw x, imm`.
    LLVM: `RORIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L170 -/
def drop_zextw_roriw := drop_ext_low_word .zextw .roriw 1

/-- `riscv.srliw (riscv.zextw x), imm -> riscv.srliw x, imm`.
    LLVM: `SRLIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L165 -/
def drop_zextw_srliw := drop_ext_low_word .zextw .srliw 1

/-- `riscv.subw (riscv.zextw x), y` -> `riscv.subw x, y` (either operand). -/
def drop_zextw_subw := drop_ext_low_word .zextw .subw 2

/-- `riscv.mulw (riscv.zextw x), y` -> `riscv.mulw x, y` (either operand). -/
def drop_zextw_mulw := drop_ext_low_word .zextw .mulw 2

/-- `riscv.divw (riscv.zextw x), y` -> `riscv.divw x, y` (either operand). -/
def drop_zextw_divw := drop_ext_low_word .zextw .divw 2

/-- `riscv.divuw (riscv.zextw x), y` -> `riscv.divuw x, y` (either operand). -/
def drop_zextw_divuw := drop_ext_low_word .zextw .divuw 2

/-- `riscv.remw (riscv.zextw x), y` -> `riscv.remw x, y` (either operand). -/
def drop_zextw_remw := drop_ext_low_word .zextw .remw 2

/-- `riscv.remuw (riscv.zextw x), y` -> `riscv.remuw x, y` (either operand). -/
def drop_zextw_remuw := drop_ext_low_word .zextw .remuw 2

/-- `riscv.sllw (riscv.zextw x), y` -> `riscv.sllw x, y` (either operand). -/
def drop_zextw_sllw := drop_ext_low_word .zextw .sllw 2

/-- `riscv.srlw (riscv.zextw x), y` -> `riscv.srlw x, y` (either operand). -/
def drop_zextw_srlw := drop_ext_low_word .zextw .srlw 2

/-- `riscv.sraw (riscv.zextw x), y` -> `riscv.sraw x, y` (either operand). -/
def drop_zextw_sraw := drop_ext_low_word .zextw .sraw 2

/-- `riscv.rolw (riscv.zextw x), y` -> `riscv.rolw x, y` (either operand). -/
def drop_zextw_rolw := drop_ext_low_word .zextw .rolw 2

/-- `riscv.rorw (riscv.zextw x), y` -> `riscv.rorw x, y` (either operand). -/
def drop_zextw_rorw := drop_ext_low_word .zextw .rorw 2

/-- `riscv.sraiw (riscv.zextw x), imm` -> `riscv.sraiw x, imm`. -/
def drop_zextw_sraiw := drop_ext_low_word .zextw .sraiw 1

/-- `riscv.slliuw (riscv.zextw x), imm` -> `riscv.slliuw x, imm`. -/
def drop_zextw_slliuw := drop_ext_low_word .zextw .slliuw 1

/-- `riscv.clzw (riscv.zextw x)` -> `riscv.clzw x`. -/
def drop_zextw_clzw := drop_ext_low_word .zextw .clzw 1

/-- `riscv.ctzw (riscv.zextw x)` -> `riscv.ctzw x`. -/
def drop_zextw_ctzw := drop_ext_low_word .zextw .ctzw 1

/-- `riscv.cpopw (riscv.zextw x)` -> `riscv.cpopw x`. -/
def drop_zextw_cpopw := drop_ext_low_word .zextw .cpopw 1

/-- `riscv.sextw (riscv.zextw x) -> riscv.sextw x`. `sextw` is `addiw 0`
    (`Data.RISCV.sextw`), so like `addiw` it reads only bits 31:0 of its operand.
    LLVM: `SEXT_W` lowers to `ADDIW rd, rs, 0`, matched by the `ADDIW` case of
    `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L155 -/
def drop_zextw_sextw := drop_ext_low_word .zextw .sextw 1

/-- Sext mirror of `drop_zextw_addw`: `riscv.addw (riscv.sextw x), y ->
    riscv.addw x, y`. `sextw` also leaves bits 31:0 unchanged, and `addw` reads
    only those bits. LLVM `RISCVOptWInstrs` is primarily the `sext.w` remover;
    this is its `ADDW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L156 -/
def drop_sextw_addw := drop_ext_low_word .sextw .addw 2

/-- Sext mirror of `drop_zextw_addiw`. LLVM: `ADDIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L155 -/
def drop_sextw_addiw := drop_ext_low_word .sextw .addiw 1

/-- Sext mirror of `drop_zextw_roriw`. LLVM: `RORIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L170 -/
def drop_sextw_roriw := drop_ext_low_word .sextw .roriw 1

/-- Sext mirror of `drop_zextw_srliw`. LLVM: `SRLIW` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L165 -/
def drop_sextw_srliw := drop_ext_low_word .sextw .srliw 1

/-- `riscv.subw (riscv.sextw x), y` -> `riscv.subw x, y` (either operand). -/
def drop_sextw_subw := drop_ext_low_word .sextw .subw 2

/-- `riscv.mulw (riscv.sextw x), y` -> `riscv.mulw x, y` (either operand). -/
def drop_sextw_mulw := drop_ext_low_word .sextw .mulw 2

/-- `riscv.divw (riscv.sextw x), y` -> `riscv.divw x, y` (either operand). -/
def drop_sextw_divw := drop_ext_low_word .sextw .divw 2

/-- `riscv.divuw (riscv.sextw x), y` -> `riscv.divuw x, y` (either operand). -/
def drop_sextw_divuw := drop_ext_low_word .sextw .divuw 2

/-- `riscv.remw (riscv.sextw x), y` -> `riscv.remw x, y` (either operand). -/
def drop_sextw_remw := drop_ext_low_word .sextw .remw 2

/-- `riscv.remuw (riscv.sextw x), y` -> `riscv.remuw x, y` (either operand). -/
def drop_sextw_remuw := drop_ext_low_word .sextw .remuw 2

/-- `riscv.sllw (riscv.sextw x), y` -> `riscv.sllw x, y` (either operand). -/
def drop_sextw_sllw := drop_ext_low_word .sextw .sllw 2

/-- `riscv.srlw (riscv.sextw x), y` -> `riscv.srlw x, y` (either operand). -/
def drop_sextw_srlw := drop_ext_low_word .sextw .srlw 2

/-- `riscv.sraw (riscv.sextw x), y` -> `riscv.sraw x, y` (either operand). -/
def drop_sextw_sraw := drop_ext_low_word .sextw .sraw 2

/-- `riscv.rolw (riscv.sextw x), y` -> `riscv.rolw x, y` (either operand). -/
def drop_sextw_rolw := drop_ext_low_word .sextw .rolw 2

/-- `riscv.rorw (riscv.sextw x), y` -> `riscv.rorw x, y` (either operand). -/
def drop_sextw_rorw := drop_ext_low_word .sextw .rorw 2

/-- `riscv.sraiw (riscv.sextw x), imm` -> `riscv.sraiw x, imm`. -/
def drop_sextw_sraiw := drop_ext_low_word .sextw .sraiw 1

/-- `riscv.slliuw (riscv.sextw x), imm` -> `riscv.slliuw x, imm`. -/
def drop_sextw_slliuw := drop_ext_low_word .sextw .slliuw 1

/-- `riscv.clzw (riscv.sextw x)` -> `riscv.clzw x`. -/
def drop_sextw_clzw := drop_ext_low_word .sextw .clzw 1

/-- `riscv.ctzw (riscv.sextw x)` -> `riscv.ctzw x`. -/
def drop_sextw_ctzw := drop_ext_low_word .sextw .ctzw 1

/-- `riscv.cpopw (riscv.sextw x)` -> `riscv.cpopw x`. -/
def drop_sextw_cpopw := drop_ext_low_word .sextw .cpopw 1

/-- `riscv.zextw (riscv.sextw x) -> riscv.zextw x`. `zextw` keeps only bits 31:0,
    which `sextw` leaves unchanged, so the inner `sextw` is redundant. (The mirror
    of `drop_zextw_sextw`, with the roles of the two extensions swapped.)
    LLVM: `zext.w` is `and 0xffffffff`, a low-32-bit user of its operand.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L120 -/
def drop_sextw_zextw := drop_ext_low_word .sextw .zextw 1

/-- An operand of the inner op of `drop_ext_of_bitwise_pattern`: the result of a `riscv.<ext>`
    when `guarded` is set, and any value otherwise. -/
def matchBitwiseOperand (ext : Riscv) (guarded : Bool) : MatchM Value := do
  let ty ← attr RegisterType
  if !guarded then return ← value ty
  let x ← register
  let inner ← operation (.riscv ext) [x] [ty]
  return inner.res 0

/-- `riscv.<ext> (riscv.<dst> a b) -> riscv.<dst> a b`, where `a` (if `lhsGuarded`) and `b` (if
    `rhsGuarded`) are results of a `riscv.<ext>`. -/
def drop_ext_of_bitwise_pattern (ext dst : Riscv) (lhsGuarded rhsGuarded : Bool) :
    CombineRule := do
  let lhs ← matchBitwiseOperand ext lhsGuarded
  let rhs ← matchBitwiseOperand ext rhsGuarded
  let inner ← operation (.riscv dst) [lhs, rhs] [← attr RegisterType]
  let outer := root (.riscv ext) [inner.res 0] [← attr RegisterType]
  rewriteRoot outer do replace [inner.res 0]

/-- Drop a `riscv.<ext>` wrapping the result of a bitwise op (`and`/`or`/`xor`)
    when its operands already establish the extension's high-bit pattern (bits
    63:32 all clear for `zextw`; all equal to bit 31 for `sextw`). Bitwise ops act
    bit-by-bit, so if the operands carry that pattern then so does the result --
    the outer `<ext>` is redundant.

    How many operands must be guarded depends on the op. In general *both* must be
    (`oneOperandSuffices := false`): e.g. `zextw (or a b)` clears bits 63:32 only
    when both `a` and `b` do, since a set high bit OR-ed in from either side stays
    set; likewise `xor`, and every `sextw` case (whose no-op condition needs the
    high bits to *match bit 31*, not merely be zero, so one guarded operand can't
    force it). The exception is `and` under `zextw`: `and` clears a result bit
    whenever *either* operand clears it, so a single `zextw`-guarded operand
    already forces bits 63:32 of the `and` to zero -- hence `oneOperandSuffices`
    there. When only one operand is guarded we still keep the inner op (and its
    unguarded operand) untouched; only the outer `<ext>` is dropped.

    LLVM: `AND`/`OR`/`XOR` are the "lower word of output depends only on lower
    word of input" cases of `hasAllNBitUsers`, which recurse into their own
    users; combined with the known high bits of the operands this lets
    `SimplifyDemandedBits` / sext.w removal drop the outer extension.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L317-L321

    With `oneOperandSuffices`, either guarded operand suffices, so the pattern for a guarded
    `lhs` is tried before the one for a guarded `rhs`; both forward the same inner result. -/
def bitwiseRules (ext dst : Riscv) (oneOperandSuffices : Bool) : List CombineRule :=
  if oneOperandSuffices then
    [drop_ext_of_bitwise_pattern ext dst true false, drop_ext_of_bitwise_pattern ext dst false true]
  else [drop_ext_of_bitwise_pattern ext dst true true]

def drop_ext_of_bitwise (ext dst : Riscv) (oneOperandSuffices : Bool)
    (ok : AllReady (bitwiseRules ext dst oneOperandSuffices) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compileGroup (bitwiseRules ext dst oneOperandSuffices) ok

/-- `riscv.zextw (riscv.and a b) -> riscv.and a b` when *at least one* of `a`, `b`
    is `riscv.zextw`-guarded: `and` forces a result bit to zero whenever either
    operand's bit is zero, so one guarded operand already clears bits 63:32.
    LLVM: `AND` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L317 -/
def zextw_and := drop_ext_of_bitwise .zextw .and true

/-- `riscv.zextw (riscv.or (riscv.zextw a) (riscv.zextw b)) -> riscv.or (riscv.zextw a) (riscv.zextw b)`.
    LLVM: `OR` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L319 -/
def zextw_or := drop_ext_of_bitwise .zextw .or false

/-- `riscv.zextw (riscv.xor (riscv.zextw a) (riscv.zextw b)) -> riscv.xor (riscv.zextw a) (riscv.zextw b)`.
    LLVM: `XOR` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L321 -/
def zextw_xor := drop_ext_of_bitwise .zextw .xor false

/-- Sext mirror of `zextw_and`: `riscv.sextw (riscv.and (riscv.sextw a) (riscv.sextw b))
    -> riscv.and (riscv.sextw a) (riscv.sextw b)`. Both operands are required here
    (unlike `zextw_and`): `sextw`'s no-op condition is that bits 63:32 match bit
    31, which a single guarded operand can't force. LLVM: `AND` case of
    `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L317 -/
def sextw_and := drop_ext_of_bitwise .sextw .and false

/-- Sext mirror of `zextw_or`. LLVM: `OR` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L319 -/
def sextw_or := drop_ext_of_bitwise .sextw .or false

/-- Sext mirror of `zextw_xor`. LLVM: `XOR` case of `hasAllNBitUsers`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L321 -/
def sextw_xor := drop_ext_of_bitwise .sextw .xor false

/-! Byte- and half-word mirrors of the `zextw`/`sextw` bitwise combines. The
    `drop_ext_of_bitwise` reasoning is width-agnostic: for any extension that
    forces the bits above its width to a fixed pattern (`zextb`/`zexth` clear bits
    63:8 / 63:16; `sextb`/`sexth` set them to bit 7 / bit 15), a bitwise op whose
    operands all carry that pattern produces a result that carries it too, so the
    outer extension is redundant. As with `zextw_and`, `and` under a
    *zero*-extension needs only one guarded operand; every other case needs both. -/
def zextb_and := drop_ext_of_bitwise .zextb .and true
def zextb_or := drop_ext_of_bitwise .zextb .or false
def zextb_xor := drop_ext_of_bitwise .zextb .xor false
def zexth_and := drop_ext_of_bitwise .zexth .and true
def zexth_or := drop_ext_of_bitwise .zexth .or false
def zexth_xor := drop_ext_of_bitwise .zexth .xor false
def sextb_and := drop_ext_of_bitwise .sextb .and false
def sextb_or := drop_ext_of_bitwise .sextb .or false
def sextb_xor := drop_ext_of_bitwise .sextb .xor false
def sexth_and := drop_ext_of_bitwise .sexth .and false
def sexth_or := drop_ext_of_bitwise .sexth .or false
def sexth_xor := drop_ext_of_bitwise .sexth .xor false

/-- Drop a `riscv.<ext>` from the value operand of a `riscv.<store>` when the
    extension preserves every stored low bit. A word store (`sw`) writes bits 31:0,
    a halfword store (`sh`) bits 15:0, and a byte store (`sb`) bits 7:0 (see the
    store cases of `Interpreter.Basic.exec`, which keep just the low 4/2/1 bytes).
    The existing instances use `zextw`/`sextw` for `sw` and `sb`,
    `zexth`/`sexth` for `sh`, and `zextb`/`sextb` for `sb`. The address operand
    is left untouched: it needs the full 64 bits.

    LLVM: the `SW`/`SH`/`SB` cases of `hasAllNBitUsers` demand only the low 32/16/8
    bits of the store's value operand (operand index 0), and nothing of the address.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L304-L311 -/
def drop_ext_store_pattern (ext store : Riscv) : CombineRule := do
  let val ← register
  let extended ← operation (.riscv ext) [val] [← attr RegisterType]
  let addr ← register
  let user := root (.riscv store) [extended.res 0, addr] []
  rewriteRoot user do
    let _ ← createOp (.riscv store) [val, addr] [] user.properties
    replace []

def drop_ext_store (ext store : Riscv)
    (ok : Ready (drop_ext_store_pattern ext store) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (drop_ext_store_pattern ext store) ok

/-- `riscv.sw (riscv.zextw val), addr -> riscv.sw val, addr`. -/
def drop_zextw_sw := drop_ext_store .zextw .sw

/-- `riscv.sw (riscv.sextw val), addr -> riscv.sw val, addr`. -/
def drop_sextw_sw := drop_ext_store .sextw .sw

/-- `riscv.sh` observes only its value operand's low 16 bits. -/
def drop_zexth_sh := drop_ext_store .zexth .sh
def drop_sexth_sh := drop_ext_store .sexth .sh

/-- `riscv.sb` observes only its value operand's low 8 bits. -/
def drop_zextb_sb := drop_ext_store .zextb .sb
def drop_sextb_sb := drop_ext_store .sextb .sb

/-- `riscv.sb (riscv.zextw val), addr -> riscv.sb val, addr`.

    LLVM: `SB` low-bit user case.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L294-L308 -/
def drop_zextw_sb := drop_ext_store .zextw .sb

/-- `riscv.sb (riscv.sextw val), addr -> riscv.sb val, addr`.

    LLVM: `SB` low-bit user case.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L294-L308 -/
def drop_sextw_sb := drop_ext_store .sextw .sb

/-- riscv.li 0 -> rv64.get_register (x0)

    Every consumer of a materialized zero uses it as a source register, and on
    RV64 the hard-wired zero register `x0` reads as 0 in any source position, so
    we can replace the result of a `riscv.li 0` with a reference to `x0` and drop
    the materialization. This removes the `li 0` wherever the constant is only fed
    into ops that can take `x0` directly (slt, sltu, branch-arg inits, ...).

    LLVM does this during isel: an `ISD::Constant` of 0 selects to a copy from
    the `X0` register rather than being materialized (commit d9906882fc61).
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVISelDAGToDAG.cpp#L1119-L1126 -/
def li_zero_to_x0_pattern : CombineRule := do
  let li := root (.riscv .li) [] [← attr RegisterType] (fun p => p.value == 0)
  -- Leave dead constants to DCE.
  inspectOperation (O := Unit) li.op (fun ctx op => guard (op.hasUses! ctx))
  rewriteRoot li do
    let ty ← createType (RegisterType.mk .int (some 0))
    let zero ← createOp (.rv64 .get_register) [] [ty]
    replace [zero.get 0]

def li_zero_to_x0 : Puddle.CompiledPattern OpCode := compile li_zero_to_x0_pattern

/-- `riscv.<ext>` (`zextw`/`sextw`) of the hard-wired zero register `x0` is a
    no-op: `x0` reads as 0 in any source position (see `li_zero_to_x0`), and 0 is
    both its own zero-extension and its own sign-extension.

    LLVM: DAGCombiner folds extensions of constants, so extending zero remains
    zero.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L14097-L14117 -/
def ext_x0_pattern (ext : Riscv) : CombineRule := do
  let x ← value (← attr RegisterType (·.index = some 0))
  let user := root (.riscv ext) [x] [← attr RegisterType]
  rewriteRoot user do replace [x]

def ext_x0 (ext : Riscv)
    (ok : Ready (ext_x0_pattern ext) := by decide +kernel +revert) :
    Puddle.CompiledPattern OpCode :=
  compile (ext_x0_pattern ext) ok

/-- `riscv.zextw x0 -> x0`. -/
def zextw_x0 := ext_x0 .zextw

/-- `riscv.sextw x0 -> x0`. -/
def sextw_x0 := ext_x0 .sextw

/-- Byte- and half-word mirrors: every extension of `x0` (which reads as 0) is a
    no-op, since 0 is its own zero- and sign-extension at any width. -/
def zextb_x0 := ext_x0 .zextb
def zexth_x0 := ext_x0 .zexth
def sextb_x0 := ext_x0 .sextb
def sexth_x0 := ext_x0 .sexth

/-- `riscv.<ext> (riscv.li v) -> riscv.li v` when `redundant v` holds. -/
def ext_of_li_pattern (ext : Riscv) (redundant : RISCVImmediateProperties → Bool) :
    CombineRule := do
  let c ← useMatcher (matchLi redundant)
  let ext := root (.riscv ext) [c.fst] [← attr RegisterType]
  rewriteRoot ext do replace [c.fst]

/-- `riscv.zextw (riscv.li v) -> riscv.li v` when `0 ≤ v < 2^32`: `li`'s
    materialized 64-bit value (`BitVec.ofInt 64 v`) already has bits 63:32
    clear in that range, so zero-extending it again is redundant.

    LLVM: DAGCombiner constant-folds bitwise `and`, eliminating the `zext.w`
    mask for a constant whose high 32 bits are already clear.
    https://github.com/llvm/llvm-project/blob/ca7933e47d3a3451d81e72ac174dcb5aa28b59d1/llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp#L7507-L7519 -/
def zextw_li_low32 : Puddle.CompiledPattern OpCode :=
  compile (ext_of_li_pattern .zextw fun cst => !decide (cst.value ≥ 4294967296#64))

/-- `riscv.sextw (riscv.li v) -> riscv.li v` when `-2^31 ≤ v < 2^31`: in that
    (signed 32-bit) range `li`'s materialized value (`BitVec.ofInt 64 v`) is
    already the sign-extension of its own low 32 bits, so `sextw` is redundant.
    Note the guard differs from `zextw_li_low32`'s unsigned `[0, 2^32)`: sign
    extension is a no-op exactly on the *signed* 32-bit range (which includes
    negative immediates, e.g. `li -1`).

    LLVM: constant folding / known-bits on `sext.w` of an already-sign-extended
    32-bit constant.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/Target/RISCV/RISCVOptWInstrs.cpp#L120 -/
def sextw_li_low32 : Puddle.CompiledPattern OpCode :=
  compile (ext_of_li_pattern .sextw fun cst =>
    !decide (cst.value.toInt < -2147483648 ∨ cst.value.toInt ≥ 2147483648))

/-- Byte- and half-word mirrors of `zextw_li_low32`/`sextw_li_low32`: a `riscv.<ext>`
    of a `riscv.li v` is redundant when `v`'s materialized value already carries
    the extension's high-bit pattern. For a zero-extension that is the *unsigned*
    range below `2^width` (bits above `width` clear); for a sign-extension the
    *signed* range `[-2^(width-1), 2^(width-1))` (bits above `width` all equal the
    sign bit). `ext`/`width` picks the op and its bit width. -/
def ext_li_range (ext : Riscv) (lo hi : Int) : CombineRule :=
  (ext_of_li_pattern ext fun cst => !decide (cst.value.toInt < lo ∨ cst.value.toInt ≥ hi))

/-- `riscv.zextb (riscv.li v) -> riscv.li v` when `0 ≤ v < 2^8`. -/
def zextb_li_low8 := compile <| ext_li_range .zextb 0 256

/-- `riscv.zexth (riscv.li v) -> riscv.li v` when `0 ≤ v < 2^16`. -/
def zexth_li_low16 := compile <| ext_li_range .zexth 0 65536

/-- `riscv.sextb (riscv.li v) -> riscv.li v` when `-2^7 ≤ v < 2^7`. -/
def sextb_li_low8 := compile <| ext_li_range .sextb (-128) 128

/-- `riscv.sexth (riscv.li v) -> riscv.li v` when `-2^15 ≤ v < 2^15`. -/
def sexth_li_low16 := compile <| ext_li_range .sexth (-32768) 32768

/-- Compile each rule once and reuse it for every operation. See
`Veir.Passes.RISCVCombines.Proofs` for individual CTree validity statements.
The six extensions of `x0` still assume the zero-register invariant. -/
def combinePatterns : Array (Puddle.CompiledPattern OpCode) :=
    #[ packh_low_bytes
     , packh_low_bytes_commuted
     , packh_high_bytes
     , packh_high_bytes_commuted
     , zextb_lbu
     , andi_255_lbu
     , add_li_to_addi
     , add_li_to_addi_commuted
     , and_li_to_zextw
     , and_li_to_zextw_commuted
     , zextw_slliw_lbu 8
     , zextw_slliw_lbu 16
     , zextw_slliw_lbu 24
     , right_identity_zero_add
     , srl_sra_signbit
     , srlw_sraw_signbit
     , drop_slli_srli_slt
     , drop_slli_srli_sltu
     , drop_slli_srli_slti
     , drop_slli_srli_sltiu
     , drop_slli_srli_seqz
     , drop_slli_srli_snez
     , drop_slli_srli_sltz
     , drop_slli_srli_sgtz
     , drop_andi_one_srli
     , zextw_zextw
     , zextw_zextb
     , drop_shift_amount_mask .sll 63
     , drop_shift_amount_mask .srl 63
     , drop_shift_amount_mask .sra 63
     , drop_shift_amount_mask .sllw 31
     , drop_shift_amount_mask .srlw 31
     , drop_shift_amount_mask .sraw 31
     , drop_zextw_shift_amount .sll
     , drop_zextw_shift_amount .srl
     , drop_zextw_shift_amount .sra
     , drop_zextw_addw
     , drop_zextw_addiw
     , drop_zextw_roriw
     , drop_zextw_srliw
     , drop_zextw_subw
     , drop_zextw_mulw
     , drop_zextw_divw
     , drop_zextw_divuw
     , drop_zextw_remw
     , drop_zextw_remuw
     , drop_zextw_sllw
     , drop_zextw_srlw
     , drop_zextw_sraw
     , drop_zextw_rolw
     , drop_zextw_rorw
     , drop_zextw_sraiw
     , drop_zextw_slliuw
     , drop_zextw_clzw
     , drop_zextw_ctzw
     , drop_zextw_cpopw
     , drop_zextw_sextw
     , zextw_and
     , zextw_or
     , zextw_xor
     , drop_zextw_sw
     , zextw_x0
     , zextw_li_low32
     , sextw_sextw
     , drop_sextw_addw
     , drop_sextw_addiw
     , drop_sextw_roriw
     , drop_sextw_srliw
     , drop_sextw_subw
     , drop_sextw_mulw
     , drop_sextw_divw
     , drop_sextw_divuw
     , drop_sextw_remw
     , drop_sextw_remuw
     , drop_sextw_sllw
     , drop_sextw_srlw
     , drop_sextw_sraw
     , drop_sextw_rolw
     , drop_sextw_rorw
     , drop_sextw_sraiw
     , drop_sextw_slliuw
     , drop_sextw_clzw
     , drop_sextw_ctzw
     , drop_sextw_cpopw
     , drop_sextw_zextw
     , sextw_and
     , sextw_or
     , sextw_xor
     , drop_sextw_sw
     , sextw_x0
     , sextw_li_low32
     , sextw_lw
     , sextw_lh
     , sextw_lb
     , sextw_lhu
     , sextw_lbu
     , sextw_addw
     , sextw_addiw
     , sextw_subw
     , sextw_mulw
     , sextw_divw
     , sextw_divuw
     , sextw_remw
     , sextw_remuw
     , sextw_sllw
     , sextw_slliw
     , sextw_srlw
     , sextw_srliw
     , sextw_sraw
     , sextw_sraiw
     , sextw_rolw
     , sextw_rorw
     , sextw_roriw
     , sextw_clzw
     , sextw_ctzw
     , sextw_cpopw
     , sextw_packw
     , sextw_slt
     , sextw_sltu
     , sextw_slti
     , sextw_sltiu
     , sextw_clz
     , sextw_ctz
     , sextw_cpop
     , sextw_bext
     , sextw_bexti
     , sextw_sextb
     , sextw_sexth
     , sextw_zexth
     , sextw_packh
     , sextw_lui
     , sextw_srai
     , sextw_srli
     , sextw_andi
     , sextw_ori
     , zextb_zextb
     , zexth_zexth
     , sextb_sextb
     , sexth_sexth
     , zextb_and
     , zextb_or
     , zextb_xor
     , zexth_and
     , zexth_or
     , zexth_xor
     , sextb_and
     , sextb_or
     , sextb_xor
     , sexth_and
     , sexth_or
     , sexth_xor
     , drop_zexth_sh
     , drop_sexth_sh
     , drop_zextb_sb
     , drop_sextb_sb
     , drop_zextw_sb
     , drop_sextw_sb
     , zextb_x0
     , zexth_x0
     , sextb_x0
     , sexth_x0
     , zextb_li_low8
     , zexth_li_low16
     , sextb_li_low8
     , sexth_li_low16
     , li_zero_to_x0
     ]

/-- The pass as a pure function: the greedy combination of the combines, applied everywhere
below `op`. `none` reports a failed rewrite. -/
def Combine.run (ctx : WfIRContext OpCode) (op : OperationPtr) :
    Option (WfIRContext OpCode) :=
  RewritePattern.applyInContext
    (RewritePattern.GreedyRewritePattern (combinePatterns.map (·.run))) ctx op

public def Combine.impl (ctx : WfIRContext OpCode) (op : OperationPtr) (_ : op.InBounds ctx.raw) :
    ExceptT String IO (WfIRContext OpCode) := do
  match Combine.run ctx op with
  | none => throw "Error while applying pattern rewrites"
  | some ctx => pure ctx

public def Combine : Pass OpCode :=
  { name := "riscv-combine"
    description := "GlobalISel RISCV combines"
    run := fun _ => Combine.impl }
