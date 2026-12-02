module

public import Veir.Pass
public import Veir.PatternRewriter.Basic
import Veir.Interfaces.FoldInterfaces
import Veir.Passes.Matching

namespace Veir

set_option maxHeartbeats 1000000

/-!
  # ArithToLLVM pass

  Lowers every operation of the `arith` dialect into the `llvm`
  dialect. This mirrors MLIR's `ArithToLLVM` conversion
  (`mlir/lib/Conversion/ArithToLLVM/ArithToLLVM.cpp`).

  Since result and operand types are carried over verbatim, this is a fairly
  easy lowering.

  TODO: Use the LLVM dialect's x.with.overflow intrinsics once these
  are supported in Veir.
  Tracked in: https://github.com/opencompl/veir/issues/1125
-/

/-! ## Emission helpers -/

/-- Emit `llvm.mlir.constant value : i<width>`. -/
def emitLLVMIntConst (rewriter : PatternRewriter OpCode) (value : Int) (width : Nat)
    (ip : InsertPoint) 
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let ty : IntegerType := IntegerType.signless width
  let props := { value := .integer (IntegerAttr.ofInt value ty) }
  rlet! (rewriter, op) ← rewriter.createOp (.llvm .mlir__constant)
    #[ty] #[] #[] #[] props (some ip)
  return { rewriter, value := op.getResult 0 }

/-- Emit a binary `llvm` op `lOp` with result type `resTy` on `a` and `b`. -/
def emitLLVMBin (rewriter : PatternRewriter OpCode) (lOp : Llvm)
    (props : propertiesOf (OpCode.llvm lOp)) (resTy : TypeAttr) (a b : ValuePtr)
    (ip : InsertPoint) 
    (hAIn : a.InBounds rewriter.ctx.raw := by bounds)
    (hBIn : b.InBounds rewriter.ctx.raw := by bounds)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let ⟨rewriter, results, hPreserves, hValues, hResultSize⟩ ← rewriter.createOrFold (.llvm lOp) #[resTy] #[a, b] #[] #[] props ip
  return { rewriter, value := (results[0]'(by grind)) }

/-- Emit a unary `llvm` op `lOp` (e.g. `sext`/`zext`/`trunc`) with result type `resTy`. -/
def emitLLVMUnary (rewriter : PatternRewriter OpCode) (lOp : Llvm)
    (props : propertiesOf (OpCode.llvm lOp)) (resTy : TypeAttr) (a : ValuePtr)
    (ip : InsertPoint) 
    (hAIn : a.InBounds rewriter.ctx.raw := by bounds)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let ⟨rewriter, results, hPreserves, hValues, hResultSize⟩ ← rewriter.createOrFold (.llvm lOp) #[resTy] #[a] #[] #[] props ip
  return { rewriter, value := (results[0]'(by grind)) }

/-- Emit `llvm.select cond, t, f : resTy`. -/
def emitLLVMSelect (rewriter : PatternRewriter OpCode) (resTy : TypeAttr)
    (cond t f : ValuePtr) (ip : InsertPoint) 
    (hCondIn : cond.InBounds rewriter.ctx.raw := by bounds)
    (hTIn : t.InBounds rewriter.ctx.raw := by bounds)
    (hFIn : f.InBounds rewriter.ctx.raw := by bounds)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  let ⟨rewriter, results, hPreserves, hValues, hResultSize⟩ ← rewriter.createOrFold (.llvm .select) #[resTy] #[cond, t, f] #[] #[] ()
    ip
  return { rewriter, value := (results[0]'(by grind)) }

/-- The integer bitwidth of value `v`, if it has an integer type. -/
def intBitwidth (rewriter : PatternRewriter OpCode) (v : ValuePtr) 
    (hVIn : v.InBounds rewriter.ctx.raw := by bounds) : Option Nat := do
  let .integerType intTy := (v.getType rewriter.ctx.raw).val | none
  return intTy.bitwidth

/-! ## Generic 1:1 lowering -/

/--
  Lower an `arith` op `aOp` (with `numOperands` operands) to the `llvm` op
  `lOp`, carrying over operands and result types unchanged and mapping the
  properties with `convert`. Ops for which `convert` returns `none` are left alone.
-/
def lower1to1? (aOp : Arith) (lOp : Llvm)
    (convert : propertiesOf (OpCode.arith aOp) → Option (propertiesOf (OpCode.llvm lOp)))
    (numOperands : Nat)
    (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (operands, props) := matchOp op rewriter.ctx.raw aOp numOperands
    | return rewriter
  rlet some props := convert props
    | return rewriter
  let ip := InsertPoint.before op
  let ⟨rewriter, results, hPreserves, hValues, hResultSize⟩ ← rewriter.createOrFold (.llvm lOp)
    (op.getResultTypes rewriter.ctx.raw) operands #[] #[] props ip
  return ← rewriter.replaceOpWithValues op results (by bounds) (by bounds)

/-- `lower1to1?` for a `convert` that always succeeds. -/
def lower1to1 (aOp : Arith) (lOp : Llvm)
    (convert : propertiesOf (OpCode.arith aOp) → propertiesOf (OpCode.llvm lOp)) :=
  lower1to1? aOp lOp (some ∘ convert)

/-- Translate `arith` integer-overflow flags to the `llvm` `nsw`/`nuw` properties. -/
def flagsToNswNuw (p : ArithIntegerOverflowFlagsProperties) : NswNuwProperties :=
  { nsw := p.attr.nsw, nuw := p.attr.nuw }

/-! ### The 1:1 patterns -/

/-- TODO: Index constants are left alone, as lowering them needs an index → i64 conversion. -/
def lowerConstant := lower1to1? .constant .mlir__constant
  (fun props => props.intAttr?.map (LLVMConstantProperties.mk ∘ .integer)) 0

def lowerAddI := lower1to1 .addi .add flagsToNswNuw 2
def lowerSubI := lower1to1 .subi .sub flagsToNswNuw 2
def lowerMulI := lower1to1 .muli .mul flagsToNswNuw 2
def lowerShlI := lower1to1 .shli .shl flagsToNswNuw 2
def lowerTruncI := lower1to1 .trunci .trunc flagsToNswNuw 1

def lowerDivSI := lower1to1 .divsi .sdiv (fun p => p) 2
def lowerDivUI := lower1to1 .divui .udiv (fun p => p) 2
def lowerShrSI := lower1to1 .shrsi .ashr (fun p => p) 2
def lowerShrUI := lower1to1 .shrui .lshr (fun p => p) 2

def lowerRemSI := lower1to1 .remsi .srem (fun p => p) 2
def lowerRemUI := lower1to1 .remui .urem (fun p => p) 2
def lowerAndI := lower1to1 .andi .and (fun p => p) 2
def lowerXorI := lower1to1 .xori .xor (fun p => p) 2
def lowerOrI := lower1to1 .ori .or (fun p => p) 2

def lowerExtUI := lower1to1 .extui .zext (fun p => p) 1
def lowerExtSI := lower1to1 .extsi .sext (fun p => p) 1
def lowerCmpI := lower1to1 .cmpi .icmp (fun p => p) 2
def lowerSelect := lower1to1 .select .select (fun p => p) 3

def lowerMaxSI := lower1to1 .maxsi .intr__smax (fun p => p) 2
def lowerMinSI := lower1to1 .minsi .intr__smin (fun p => p) 2
def lowerMaxUI := lower1to1 .maxui .intr__umax (fun p => p) 2
def lowerMinUI := lower1to1 .minui .intr__umin (fun p => p) 2

/-! ## Expansions with no single LLVM target -/

/--
  `arith.ceildivui a, b` → `a == 0 ? 0 : ((a - 1) udiv b) + 1`.
  The `udiv` reproduces the divide-by-zero / poison-divisor UB unconditionally,
  matching the `ceildivui` interpreter case.
-/
def lowerCeilDivUI (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (operands, _) := matchOp op rewriter.ctx.raw Arith.ceildivui 2
    | return rewriter
  let a := (operands[0]'(by grind))
  let b := (operands[1]'(by grind))
  have ha : a.InBounds rewriter.ctx.raw := by grind
  have hb : b.InBounds rewriter.ctx.raw := by grind
  rlet some width := intBitwidth rewriter a | return rewriter
  let iN : TypeAttr := IntegerType.signless width
  let i1 : TypeAttr := IntegerType.signless 1
  let ip := InsertPoint.before op
  let ⟨rewriter, zero, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter 0 width ip
  let ⟨rewriter, one, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter 1 width ip
  let ⟨rewriter, isZero, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .eq } i1 a zero ip
  let ⟨rewriter, am1, hPreserves, hValue⟩ ← emitLLVMBin rewriter .sub { nsw := false, nuw := false } iN a one ip
  let ⟨rewriter, q, hPreserves, hValue⟩ ← emitLLVMBin rewriter .udiv { exact := false } iN am1 b ip
  let ⟨rewriter, qp1, hPreserves, hValue⟩ ← emitLLVMBin rewriter .add { nsw := false, nuw := false } iN q one ip
  let ⟨rewriter, res, hPreserves, hValue⟩ ← emitLLVMSelect rewriter iN isZero zero qp1 ip
  return ← rewriter.replaceOpWithValues op #[res] (by bounds) (by bounds)

/--
  `arith.ceildivsi a, b` → `z = a sdiv b; (a != z*b) && (sign a == sign b) ? z+1 : z`.
  The intermediate `mul`/`add` wrap (no flags). The `sdiv` reproduces the
  divide-by-zero / `INT_MIN / -1` UB, matching the `ceildivsi` interpreter case.
-/
def lowerCeilDivSI (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (operands, _) := matchOp op rewriter.ctx.raw Arith.ceildivsi 2
    | return rewriter
  let a := (operands[0]'(by grind))
  let b := (operands[1]'(by grind))
  have ha : a.InBounds rewriter.ctx.raw := by grind
  have hb : b.InBounds rewriter.ctx.raw := by grind
  rlet some width := intBitwidth rewriter a | return rewriter
  let iN : TypeAttr := IntegerType.signless width
  let i1 : TypeAttr := IntegerType.signless 1
  let ip := InsertPoint.before op
  let ⟨rewriter, zero, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter 0 width ip
  let ⟨rewriter, one, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter 1 width ip
  let ⟨rewriter, z, hPreserves, hValue⟩ ← emitLLVMBin rewriter .sdiv { exact := false } iN a b ip
  let ⟨rewriter, zb, hPreserves, hValue⟩ ← emitLLVMBin rewriter .mul { nsw := false, nuw := false } iN z b ip
  let ⟨rewriter, notExact, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .ne } i1 a zb ip
  let ⟨rewriter, aNeg, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .slt } i1 a zero ip
  let ⟨rewriter, bNeg, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .slt } i1 b zero ip
  let ⟨rewriter, signEqual, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .eq } i1 aNeg bNeg ip
  let ⟨rewriter, cond, hPreserves, hValue⟩ ← emitLLVMBin rewriter .and () i1 notExact signEqual ip
  let ⟨rewriter, zp1, hPreserves, hValue⟩ ← emitLLVMBin rewriter .add { nsw := false, nuw := false } iN z one ip
  let ⟨rewriter, res, hPreserves, hValue⟩ ← emitLLVMSelect rewriter iN cond zp1 z ip
  return ← rewriter.replaceOpWithValues op #[res] (by bounds) (by bounds)

/--
  `arith.floordivsi a, b` → `z = a sdiv b; (a != z*b) && (sign a != sign b) ? z-1 : z`.
  Implemented with `add z, -1`. UB gating matches `arith.divsi`.
-/
def lowerFloorDivSI (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  rlet some (operands, _) := matchOp op rewriter.ctx.raw Arith.floordivsi 2
    | return rewriter
  let a := (operands[0]'(by grind))
  let b := (operands[1]'(by grind))
  have ha : a.InBounds rewriter.ctx.raw := by grind
  have hb : b.InBounds rewriter.ctx.raw := by grind
  rlet some width := intBitwidth rewriter a | return rewriter
  let iN : TypeAttr := IntegerType.signless width
  let i1 : TypeAttr := IntegerType.signless 1
  let ip := InsertPoint.before op
  let ⟨rewriter, zero, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter 0 width ip
  let ⟨rewriter, negOne, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter (-1) width ip
  let ⟨rewriter, z, hPreserves, hValue⟩ ← emitLLVMBin rewriter .sdiv { exact := false } iN a b ip
  let ⟨rewriter, zb, hPreserves, hValue⟩ ← emitLLVMBin rewriter .mul { nsw := false, nuw := false } iN z b ip
  let ⟨rewriter, notExact, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .ne } i1 a zb ip
  let ⟨rewriter, aNeg, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .slt } i1 a zero ip
  let ⟨rewriter, bNeg, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .slt } i1 b zero ip
  let ⟨rewriter, signOpposite, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .ne } i1 aNeg bNeg ip
  let ⟨rewriter, cond, hPreserves, hValue⟩ ← emitLLVMBin rewriter .and () i1 notExact signOpposite ip
  let ⟨rewriter, zm1, hPreserves, hValue⟩ ← emitLLVMBin rewriter .add { nsw := false, nuw := false } iN z negOne ip
  let ⟨rewriter, res, hPreserves, hValue⟩ ← emitLLVMSelect rewriter iN cond zm1 z ip
  return ← rewriter.replaceOpWithValues op #[res] (by bounds) (by bounds)

/--
  `arith.addui_extended a, b` → two results: `sum = a + b` and the unsigned
  overflow flag `carry = icmp ult sum, a`. LLVM's `uadd.with.overflow` intrinsic is
  not available in Veir's `llvm` dialect, so the carry is computed directly.
-/
def lowerAddUIExtended (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let ctx : IRContext OpCode := rewriter.ctx
  if op.getOpType ctx = .arith .addui_extended then
    if hcount : op.getNumOperands ctx = 2 then
      let operands := op.getOperands ctx
      let a := (operands[0]'(by grind))
      let b := (operands[1]'(by grind))
      have ha : a.InBounds rewriter.ctx.raw := by grind
      have hb : b.InBounds rewriter.ctx.raw := by grind
      rlet some width := intBitwidth rewriter a | return rewriter
      let iN : TypeAttr := IntegerType.signless width
      let i1 : TypeAttr := IntegerType.signless 1
      let ip := InsertPoint.before op
      let ⟨rewriter, sum, hPreserves, hValue⟩ ← emitLLVMBin rewriter .add { nsw := false, nuw := false } iN a b ip
      let ⟨rewriter, carry, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .ult } i1 sum a ip
      return ← rewriter.replaceOpWithValues op #[sum, carry] (by bounds) (by bounds)
    else return rewriter
  else return rewriter

/--
  `arith.subui_extended a, b` → two results: `diff = a - b` and the borrow flag
  `borrow = icmp ult a, b`. LLVM's `usub.with.overflow` intrinsic is not available
  in Veir's `llvm` dialect, so the borrow is computed directly; an unsigned
  subtraction underflows exactly when `a <u b`.
-/
def lowerSubUIExtended (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let ctx : IRContext OpCode := rewriter.ctx
  if op.getOpType ctx = .arith .subui_extended then
    if hcount : op.getNumOperands ctx = 2 then
      let operands := op.getOperands ctx
      let a := (operands[0]'(by grind))
      let b := (operands[1]'(by grind))
      have ha : a.InBounds rewriter.ctx.raw := by grind
      have hb : b.InBounds rewriter.ctx.raw := by grind
      rlet some width := intBitwidth rewriter a | return rewriter
      let iN : TypeAttr := IntegerType.signless width
      let i1 : TypeAttr := IntegerType.signless 1
      let ip := InsertPoint.before op
      let ⟨rewriter, diff, hPreserves, hValue⟩ ← emitLLVMBin rewriter .sub { nsw := false, nuw := false } iN a b ip
      let ⟨rewriter, borrow, hPreserves, hValue⟩ ← emitLLVMBin rewriter .icmp { predicate := .ult } i1 a b ip
      return ← rewriter.replaceOpWithValues op #[diff, borrow] (by bounds) (by bounds)
    else return rewriter
  else return rewriter

/--
  Lower a two-result extended multiply (`arith.mulsi_extended` /
  `arith.mului_extended`). Following MLIR's `MulIExtendedOpLowering`, both
  operands are extended to `2*N` bits (signed for `mulsi_extended`, unsigned for
  `mului_extended`) and multiplied once. The low half is that product truncated
  back to `N` bits; the high half shifts it right by `N` first. A narrow `mul` for
  the low half would be redundant: `sext` and `zext` agree on the low `N` bits, so
  the bottom of the wide product is already the wrapping `N`-bit product.

  The `emitExt` closure supplies the concrete `sext`/`zext` extension so the two
  variants stay monomorphic in the (universe-polymorphic) op properties.
-/
def lowerMulExtended (theArithOp : Arith)
    (emitExt : (rw : PatternRewriter OpCode) → TypeAttr → (v : ValuePtr) → (ip : InsertPoint) →
      v.InBounds rw.ctx.raw → ip.InBounds rw.ctx.raw → Option (PatternRewriter.ValueResult rw))
    (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (_opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let ctx : IRContext OpCode := rewriter.ctx
  if op.getOpType ctx = .arith theArithOp then
    if hcount : op.getNumOperands ctx = 2 then
      let operands := op.getOperands ctx
      let a := (operands[0]'(by grind))
      let b := (operands[1]'(by grind))
      have ha : a.InBounds rewriter.ctx.raw := by grind
      have hb : b.InBounds rewriter.ctx.raw := by grind
      rlet some width := intBitwidth rewriter a | return rewriter
      let iN : TypeAttr := IntegerType.signless width
      let i2N : TypeAttr := IntegerType.signless (2 * width)
      let ip := InsertPoint.before op
      let ⟨rewriter, aExt, hPreserves, hValue⟩ ← emitExt rewriter i2N a ip (by bounds) (by bounds)
      let ⟨rewriter, bExt, hPreserves, hValue⟩ ← emitExt rewriter i2N b ip (by bounds) (by bounds)
      let ⟨rewriter, wideMul, hPreserves, hValue⟩ ← emitLLVMBin rewriter .mul { nsw := false, nuw := false } i2N aExt bExt ip
      let ⟨rewriter, low, hPreserves, hValue⟩ ← emitLLVMUnary rewriter .trunc { nsw := false, nuw := false } iN wideMul ip
      let ⟨rewriter, shiftAmt, hPreserves, hValue⟩ ← emitLLVMIntConst rewriter width (2 * width) ip
      let ⟨rewriter, hiWide, hPreserves, hValue⟩ ← emitLLVMBin rewriter .lshr { exact := false } i2N wideMul shiftAmt ip
      let ⟨rewriter, high, hPreserves, hValue⟩ ← emitLLVMUnary rewriter .trunc { nsw := false, nuw := false } iN hiWide ip
      return ← rewriter.replaceOpWithValues op #[low, high] (by bounds) (by bounds)
    else return rewriter
  else return rewriter

def lowerMulSIExtended := lowerMulExtended .mulsi_extended
  (fun rw ty v ip hv hip => emitLLVMUnary rw .sext () ty v ip hv hip)
def lowerMulUIExtended := lowerMulExtended .mului_extended
  (fun rw ty v ip hv hip => emitLLVMUnary rw .zext { nneg := false } ty v ip hv hip)

/-! ## Pass implementation -/

def ArithToLLVMPass.impl (ctx : WfIRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do
  let pattern := RewritePattern.GreedyRewritePattern #[
    lowerConstant,
    lowerAddI, lowerSubI, lowerMulI, lowerShlI, lowerTruncI,
    lowerDivSI, lowerDivUI, lowerShrSI, lowerShrUI,
    lowerRemSI, lowerRemUI, lowerAndI, lowerXorI, lowerOrI,
    lowerExtUI, lowerExtSI, lowerCmpI, lowerSelect,
    lowerMaxSI, lowerMinSI, lowerMaxUI, lowerMinUI,
    lowerCeilDivUI, lowerCeilDivSI, lowerFloorDivSI,
    lowerAddUIExtended, lowerSubUIExtended, lowerMulSIExtended, lowerMulUIExtended
  ]
  match RewritePattern.applyInContext pattern ctx op with
  | none => throw "Error while applying arith-to-llvm lowering"
  | some ctx => pure ctx

public def ArithToLLVMPass : Pass OpCode :=
  { name := "arith-to-llvm"
    description := "Lower arith operations to the llvm dialect."
    run := fun _ => ArithToLLVMPass.impl }

end Veir
