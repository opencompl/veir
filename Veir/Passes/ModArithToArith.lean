module

public import Veir.Pass
public import Veir.PatternRewriter.Basic
import Veir.Passes.Matching

namespace Veir

/-!
  # ModArithToArith pass

  Lowers operations from the `mod_arith` dialect into operations in the `arith` dialect,
  translating `!mod_arith.int<q : iN>` values to their canonical representation in `[0, q)`.
  The current lowering is trivial, eagerly reducing at all times.

  Since Veir has no Dialect Conversion framework, this pass eagerly inserts `unrealized_conversion_casts`
  to handle the type conversions between `!mod_arith.int<q : iN>` and `iM` that are needed.
-/

inductive ReductionKind
  | none
  | barrett
  | full

/-! ## Unrealized Conversion Casts -/

/-- Emit `unrealized_conversion_cast v : !mod_arith.int<q:iN> → i(legalizeWidth N)`. -/
def castToStorage (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode)
    (v : ValuePtr) (ip : InsertPoint) 
    (hVIn : v.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let .modArithType mt := (v.getType rewriter.ctx.raw).val
    | none
  let storageType : TypeAttr := IntegerType.signless (legalizeWidth mt.bitwidth)
  rewriter.createValue (.builtin .unrealized_conversion_cast) storageType #[v] () ip

/-- Emit `unrealized_conversion_cast x : iN → ty`, where `ty` is a `mod_arith` type. -/
def castToModArith (rewriter : PatternRewriter OpCode) (x : ValuePtr) (ty : ModArithType)
    (ip : InsertPoint) 
    (hXIn : x.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  rewriter.createValue (.builtin .unrealized_conversion_cast) ty #[x] () ip

/-! ## Unpack / Pack ModArithType -/

/--
  Unpack a `!mod_arith.int<q:iN>` value `v` into the IntegerType `intermediateType`
-/
def unpackValue (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode) (v : ValuePtr)
    (intermediateType : IntegerType) (ip : InsertPoint) 
    (hVIn : v.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  let ⟨rewriter, stored, hPreserves, hValue⟩ ← castToStorage legalizeWidth rewriter v ip
  let .integerType storageType := (stored.getType rewriter.ctx.raw).val
    | none
  if intermediateType.bitwidth > storageType.bitwidth then
    let ⟨rewriter, extended, hPreserves, hValue⟩ ← rewriter.createValue (.arith .extui)
      intermediateType #[stored] { nneg := false } ip
    return { rewriter, value := extended }
  else
    return { rewriter, value := stored }

/--
  Pack an IntegerType value `v` of IntegerType `intermediateType` into a value of `!mod_arith.int<q:iN>` type `ty`.
-/
def packValue (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode) (v : ValuePtr)
    (ty : ModArithType) (ip : InsertPoint) 
    (hVIn : v.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let .integerType intermediateType := (v.getType rewriter.ctx.raw).val
    | none
  let storageIT : IntegerType := IntegerType.signless (legalizeWidth ty.bitwidth)
  let storageType : TypeAttr := storageIT
  if intermediateType.bitwidth > storageIT.bitwidth then
    let ⟨rewriter, narrowed, hPreserves, hValue⟩ ← rewriter.createValue (.arith .trunci)
      storageType #[v] { attr := { nsw := false, nuw := true } } ip
    let ⟨rewriter, value, hPreserves, hValue⟩ ← castToModArith rewriter narrowed ty ip
    return { rewriter, value }
  else
    castToModArith rewriter (v : ValuePtr) ty ip


/-! ## Arith Helpers -/

/-- Emit `arith.constant c : i<width>`. Requires `c` to fit into width (unsigned) -/
def emitArithConstant (rewriter : PatternRewriter OpCode) (c : Int) (width : Nat)
    (ip : InsertPoint) 
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) : Option (PatternRewriter.ValueResult rewriter) := do
  let ty : TypeAttr := IntegerType.signless width
  let props : ArithConstantProperties := .int (IntegerAttr.ofInt c (IntegerType.signless width))
  rewriter.createValue (.arith .constant) ty #[] props ip

/-- Emit a binary Arith op `arithOp` on `a` and `b` -/
def emitArithBinOp (rewriter : PatternRewriter OpCode) (arithOp : Arith)
    (props : propertiesOf (OpCode.arith arithOp)) (a b : ValuePtr) (ip : InsertPoint) 
    (hAIn : a.InBounds rewriter.ctx.raw := by grind)
    (hBIn : b.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  let ty := a.getType rewriter.ctx.raw
  rewriter.createValue (.arith arithOp) ty #[a, b] props ip


/-! ## Reduction Helpers -/

def ReductionBuilder :=
  (legalizeWidth : Nat → Nat) →
  (rewriter : PatternRewriter OpCode) →
  (r : ValuePtr) →
  (modulus : Int) →
  (width : Nat) →
  (ip : InsertPoint) →
  r.InBounds rewriter.ctx.raw → ip.InBounds rewriter.ctx.raw →
  Option (PatternRewriter.ValueResult rewriter)

/-- Emit full reduction using `arith.remui` -/
def emitFullReduction (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode)
    (r : ValuePtr) (modulus : Int) (width : Nat) (ip : InsertPoint) 
    (hRIn : r.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  let bw := legalizeWidth width
  let ⟨rewriter, q, hPreserves, hValue⟩ ← emitArithConstant rewriter modulus bw ip
  let ⟨rewriter, r, hPreserves, hValue⟩ ← emitArithBinOp rewriter .remui () r q ip
  return { rewriter, value := r }

/-- Barrett reduction: approximate `⌊r / modulus⌋` with a precomputed reciprocal
    `mu = ⌊2^(2*k) / modulus⌋` (`k = ceil(log2 modulus)`) via widen → multiply → shift → truncate,
    instead of emitting a runtime division. Note: this is the plain reciprocal-multiply approximation
    with a single correction step.

    func reduce(r uint) uint {
    reduced := (r * mu) >> k
    r := r - reduced * q
    if r >= q {
        r := r - q
    }
    return r
    }
-/
def emitBarrettReduction (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode)
    (r : ValuePtr) (modulus : Int) (width : Nat) (ip : InsertPoint) 
    (hRIn : r.InBounds rewriter.ctx.raw := by grind)
    (hIpIn : ip.InBounds rewriter.ctx.raw := by bounds) :
    Option (PatternRewriter.ValueResult rewriter) := do
  let k : Nat := (modulus - 1).toNat.log2 + 1     -- ceil(log2 modulus)
  let shift : Nat := 2 * k
  let mu : Int := (2 ^ shift) / modulus           -- floor(2^shift / modulus)
  let bw := legalizeWidth (max width (3 * k))     -- width required for r * mu
  let ty : TypeAttr := IntegerType.signless bw
  let ty_i1 : TypeAttr := IntegerType.signless 1

  -- Extend, multiply by the reciprocal, and shift to approximate the quotient.
  let ⟨rewriter, r, hPreserves, hValue⟩ ←
    if bw > width then
      rewriter.createValue (.arith .extui) ty #[r] { nneg := false } ip
    else
      pure { rewriter, value := r }
  let ⟨rewriter, q, hPreserves, hValue⟩ ← emitArithConstant rewriter modulus bw ip
  let ⟨rewriter, m, hPreserves, hValue⟩ ← emitArithConstant rewriter mu bw ip
  let ⟨rewriter, sh, hPreserves, hValue⟩ ← emitArithConstant rewriter shift bw ip
  let ⟨rewriter, product, hPreserves, hValue⟩ ← rewriter.createValue (.arith .muli)
    ty #[r, m] { attr := { nsw := false, nuw := true } } ip
  let ⟨rewriter, reduced, hPreserves, hValue⟩ ← rewriter.createValue (.arith .shrui)
    ty #[product, sh] { exact := false } ip
  -- Subtract the estimated multiple and perform one correction step.
  let ⟨rewriter, product, hPreserves, hValue⟩ ← rewriter.createValue (.arith .muli)
    ty #[reduced, q] { attr := { nsw := false, nuw := true } } ip
  let ⟨rewriter, remainder, hPreserves, hValue⟩ ← rewriter.createValue (.arith .subi)
    ty #[r, product] { attr := { nsw := false, nuw := true } } ip
  let ⟨rewriter, corr, hPreserves, hValue⟩ ← rewriter.createValue (.arith .cmpi)
    ty_i1 #[remainder, q] { predicate := .uge } ip
  let ⟨rewriter, sub, hPreserves, hValue⟩ ← rewriter.createValue (.arith .subi)
    ty #[remainder, q] { attr := { nsw := false, nuw := true } } ip
  let ⟨rewriter, result, hPreserves, hValue⟩ ← rewriter.createValue (.arith .select)
    ty #[corr, sub, remainder] () ip
  if bw > width then
    let ⟨rewriter, narrowed, hPreserves, hValue⟩ ← rewriter.createValue (.arith .trunci)
      (IntegerType.signless width) #[result] { attr := { nsw := false, nuw := true } } ip
    return { rewriter, value := narrowed, preserves := by intro ptr hp; bounds }
  else
    return { rewriter, value := result, preserves := by intro ptr hp; bounds }

def getReductionKind (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) : Option ReductionKind := do
  rlet some (_, .stringAttr reductionAttr) :=
      (op.getAttributes rewriter.ctx.raw opInBounds).entries.find?
        (fun entry => entry.1 == "reduction".toUTF8)
    | none
  if reductionAttr.value == "none".toUTF8 then
    return .none
  else if reductionAttr.value == "barrett".toUTF8 then
    return .barrett
  else if reductionAttr.value == "full".toUTF8 then
    return .full
  else
    none

/-! ## Binary op lowering Template -/

abbrev Builder :=
  (rewriter : PatternRewriter OpCode) →
  (lhs rhs modulus : ValuePtr) →
  (ip : InsertPoint) →
  lhs.InBounds rewriter.ctx.raw → rhs.InBounds rewriter.ctx.raw →
  modulus.InBounds rewriter.ctx.raw → ip.InBounds rewriter.ctx.raw →
  Option (PatternRewriter.ValueResult rewriter)

/-- Lower a binary `mod_arith` op `modOp`,
    using intermediate Type iM given storage type iN, with M = `legalizeWidth` (`widen` N),
    and using Builder `build` to determine the exact `arith` operations to emit -/
def lowerModArithBinOp (modOp : Mod_Arith) (widen : Nat → Nat) (legalizeWidth : Nat → Nat)
    (build : Builder) (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  -- match op and extract operands:
  rlet some (operands, _) := matchOp op rewriter.ctx.raw modOp 2
    | return rewriter
  let lhs := (operands[0]'(by grind))
  let rhs := (operands[1]'(by grind))
  have hleft : lhs.InBounds rewriter.ctx.raw := by grind
  have hright : rhs.InBounds rewriter.ctx.raw := by grind
  rlet! reduction ← getReductionKind rewriter op opInBounds
  let emitReduction : ReductionBuilder := match reduction with
    | .none => fun _ rewriter r _ _ _ hr _ => pure { rewriter, value := r, valueIn := hr }
    | .barrett => fun lw rw r modulus width ip hr hip =>
        emitBarrettReduction lw rw r modulus width ip hr hip
    | .full => fun lw rw r modulus width ip hr hip =>
        emitFullReduction lw rw r modulus width ip hr hip
  -- type setup
  let .modArithType modArithType@⟨⟨modulus, storageType⟩⟩ := ((op.getResult 0 : ValuePtr).getType rewriter.ctx.raw).val
    | return rewriter
  let intermediateWidth := legalizeWidth (widen storageType.bitwidth)
  let intermediateType : IntegerType := IntegerType.signless intermediateWidth
  -- actual lowering:
  let ip := InsertPoint.before op
  let ⟨rewriter, a, hPreserves, hValue⟩ ← unpackValue legalizeWidth rewriter lhs intermediateType ip
  let ⟨rewriter, b, hPreserves, hValue⟩ ← unpackValue legalizeWidth rewriter rhs intermediateType ip
  let ⟨rewriter, q, hPreserves, hValue⟩ ← emitArithConstant rewriter modulus intermediateWidth ip
  let ⟨rewriter, r, hPreserves, hValue⟩ ← build rewriter a b q ip (by bounds) (by bounds) (by bounds) (by bounds)
  let ⟨rewriter, r, hPreserves, hValue⟩ ← emitReduction legalizeWidth rewriter r modulus intermediateWidth ip (by bounds) (by bounds)
  let ⟨rewriter, r, hPreserves, hValue⟩ ← packValue legalizeWidth rewriter r modArithType ip
  return ← rewriter.replaceOpWithValues op #[r] (by bounds) (by bounds)

/-! ## Binary op lowering Patterns -/

def emitAdd : Builder :=
  fun rewriter a b _ ip ha hb _ hip =>
  emitArithBinOp rewriter .addi { attr := { nsw := false, nuw := false } } a b ip

def lowerModArithAddOp (legalizeWidth : Nat → Nat) :=
  lowerModArithBinOp .add (· + 1) legalizeWidth emitAdd

def emitMul : Builder :=
  fun rewriter a b _ ip ha hb _ hip =>
  emitArithBinOp rewriter .muli { attr := { nsw := false, nuw := false } } a b ip

def lowerModArithMulOp (legalizeWidth : Nat → Nat) :=
  lowerModArithBinOp .mul (2 * ·) legalizeWidth emitMul

def emitSub : Builder :=
  fun (rewriter : PatternRewriter OpCode) (a b q : ValuePtr) (ip : InsertPoint) ha hb hq hip => do
    -- we compute a - b (mod q) as ((a+q) - b) % q to avoid unsigned underflow when a < b.
    let ⟨rewriter, aq, hPreserves, hValue⟩ ← emitArithBinOp rewriter .addi
      { attr := { nsw := false, nuw := false } } a q ip
    let ⟨rewriter, value, hPreserves, hValue⟩ ←
      emitArithBinOp rewriter .subi { attr := { nsw := false, nuw := false } } aq b ip
    return { rewriter, value }

def lowerModArithSubOp (legalizeWidth : Nat → Nat) :=
  lowerModArithBinOp .sub (· + 1) legalizeWidth emitSub

/-! ## Constant lowering Pattern -/

/-- Lower `mod_arith.constant` to an `arith.constant`. -/
def lowerModArithConstantOp (legalizeWidth : Nat → Nat) (rewriter : PatternRewriter OpCode)
    (op : OperationPtr) (_opInBounds : op.InBounds rewriter.ctx.raw) :
    Option (PatternRewriter OpCode) := do
  -- match op and extract attribute:
  rlet some (_, props) := matchOp op rewriter.ctx.raw Mod_Arith.constant 0
    | return rewriter
  let c := props.value.value
  -- type setup
  let .modArithType modArithType@⟨⟨q, storageType⟩⟩ := ((op.getResult 0 : ValuePtr).getType rewriter.ctx.raw).val
    | return rewriter
  -- actual lowering:
  let ip := InsertPoint.before op
  let ⟨rewriter, r, hPreserves, hValue⟩ ← emitArithConstant rewriter (c % q) (legalizeWidth storageType.bitwidth) ip
  let ⟨rewriter, out, hPreserves, hValue⟩ ← castToModArith rewriter (r : ValuePtr) modArithType ip
  return ← rewriter.replaceOpWithValues op #[out] (by bounds) (by bounds)

/-! ## Attribute Annotation Pattern -/

def tagModArithOpsWithReduction (reduction : ReductionKind)
    (rewriter : PatternRewriter OpCode) (op : OperationPtr)
    (opInBounds : op.InBounds rewriter.ctx.raw) : Option (PatternRewriter OpCode) := do
  let .mod_arith _ := op.getOpType rewriter.ctx.raw
    | return rewriter
  let reductionName := match reduction with
    | .none => "none"
    | .barrett => "barrett"
    | .full => "full"
  let key := "reduction".toUTF8
  let value : Attribute := StringAttr.mk reductionName.toUTF8
  let oldAttrs := op.getAttributes rewriter.ctx.raw opInBounds
  if oldAttrs.entries.any (fun entry => entry = (key, value)) then
    return rewriter
  let newAttrs := DictionaryAttr.fromArray
    (oldAttrs.entries.push (key, value))
  return { rewriter with
    ctx := WfRewriter.setAttributes rewriter.ctx op newAttrs opInBounds
    hasDoneAction := true
    worklistIn := by grind
    anchorIn := by grind }

/-! ## Pass implementation -/

def ModArithToArithPass.impl (legalizeWidth : Nat → Nat) (reduction : ReductionKind) (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) : ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do

  -- First, we tag each mod_arith operation with a `reduction` attribute,
  -- to indicate which reduction should be applied after the arithmetic is performed.
  -- Valid values are `none`,`barrett` (for Barrett reduction), or `full` (for `arith.remui`).
  -- Eventually, an analysis should determine which is necessary where,
  -- for now we base this on the pass "option".

  let taggingPattern := RewritePattern.GreedyRewritePattern #[
    tagModArithOpsWithReduction reduction
  ]
  let some ctx := RewritePattern.applyInContext taggingPattern ctx op
    | throw "Error while tagging mod_arith operations with their reduction kind"

  -- Now apply the actual "lowering" part, via RewritePatterns
  let pattern := RewritePattern.GreedyRewritePattern #[
    lowerModArithConstantOp legalizeWidth,
    lowerModArithAddOp legalizeWidth,
    lowerModArithSubOp legalizeWidth,
    lowerModArithMulOp legalizeWidth
  ]
  match RewritePattern.applyInContext pattern ctx op with
  | none => throw "Error while applying mod-arith-to-arith lowering"
  | some ctx => pure ctx

public def ModArithToArithPass : Pass OpCode :=
  { name := "mod-arith-to-arith"
    description := "Lower mod_arith operations to the arith dialect."
    options := .ofList [
      ("barrett", { description := "Use Barrett reduction instead of `arith.remui` for reduction." }),
      ("pow2-width", { description := "Use power-of-two bitwidths for the lowered integer types." })]
    run := fun options =>
      ModArithToArithPass.impl
        (if (options.get? "pow2-width").getD false then Nat.nextPowerOfTwo else id)
        (if (options.get? "barrett").getD false then .barrett else .full) }

end Veir
