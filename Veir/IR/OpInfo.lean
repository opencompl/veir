module

public import Veir.IR.OpCode
public import Veir.IR.WellFormed
public import Veir.FoldDecision

namespace Veir

public section

inductive RegionKind where
| SSACFG
| Graph
deriving Inhabited, Repr, DecidableEq

/-- The memory effects an operation may have. -/
structure MemoryEffects where
  /-- The operation may dereference memory, without necessarily mutating it. -/
  reads : Bool
  /-- The operation may mutate memory, without necessarily dereferencing it. -/
  writes : Bool
  /--
  The operation may allocate memory, without necessarily reading or writing it.
  -/
  allocates : Bool
deriving Inhabited, Repr, DecidableEq

namespace MemoryEffects

def none : MemoryEffects := { reads := false, writes := false, allocates := false }

def read : MemoryEffects := { reads := true, writes := false, allocates := false }

def write : MemoryEffects := { reads := false, writes := true, allocates := false }

def readWrite : MemoryEffects := { reads := true, writes := true, allocates := false }

def allocate : MemoryEffects := { reads := false, writes := false, allocates := true }

/-- A conservative summary for an operation whose memory effects are unknown. -/
def unknown : MemoryEffects :=
  { reads := true, writes := true, allocates := true }

end MemoryEffects

/-- Information exposed by operations that define a symbol. -/
structure SymbolOpInterface (Properties : Type) where
  /-- Return the name of the symbol, or `none` for an optional symbol without a name. -/
  getSymName : Properties → Option StringAttr

/--
Default implementation of `FunctionOpInterface.verifyBody`.

Asserts the entry block of the function has one argument per function argument, of the same
type. External functions have no entry block and always pass.

This is equivalent to the default `FunctionOpInterface::verifyBody` in MLIR.
-/
def FunctionOpInterface.defaultVerifyBody {OpInfo : Type} [IsOpCode OpInfo]
    (functionType : FunctionType) (op : OperationPtr) (ctx : IRContext OpInfo) :
    Except String Unit := do
  let some region := (op.getRegions! ctx)[0]? | return
  let some entry := region.getFirstBlock! ctx | return
  let inputs := functionType.inputs
  if entry.getNumArguments! ctx ≠ inputs.size then
    throw s!"entry block must have {inputs.size} arguments to match function signature"
  for h : i in [0:inputs.size] do
    let argType := ((entry.getArgument i : ValuePtr).getType! ctx).val
    if argType ≠ inputs[i] then
      throw s!"type of entry block argument #{i}({argType}) must match the type of the \
        corresponding argument in function signature({inputs[i]})"

/-- Information exposed by operations that behave like functions. -/
structure FunctionOpInterface (Properties : Type) where
  /-- Return the type of the function. -/
  getFunctionType : Properties → FunctionType
  /-- Return the properties with the function type replaced. -/
  setFunctionType : Properties → FunctionType → Properties
  /--
  Verify that the function body matches its type.

  The default assumes every function argument must have an
  entry block argument of the same type.
  -/
  verifyBody : {OpInfo : Type} → [IsOpCode OpInfo] → Properties → OperationPtr → IRContext OpInfo
      → Except String Unit :=
    fun props => FunctionOpInterface.defaultVerifyBody (getFunctionType props)

/-- The callee of a call: a symbol, or one of its operands. -/
inductive CallInterfaceCallable (α : Type) where
  | symbol (ref : FlatSymbolRefAttr)
  | value (value : α)
deriving Inhabited, Repr, DecidableEq

/--
Information exposed by call-like operations. It only selects among the operands, so it works for
any operand type `α`: the IR uses it on SSA values, and the interpreter on runtime values.
-/
structure CallOpInterface (Properties : Type) where
  /-- Return the callee of the call, given its operands. -/
  getCallableForCallee? : {α : Type} → Properties → Array α → Option (CallInterfaceCallable α)
  /-- Return the operands passed as arguments to the callee. -/
  getArgOperands : {α : Type} → Properties → Array α → Array α

/-- The SSA values forwarded from a branch operation to one of its successors. -/
structure SuccessorOperands where
  /-- The SSA values forwarded to the successor. -/
  forwardedOperands : Array ValuePtr
  /-- The index of the first forwarded operand in the operands of the branch operation. -/
  beginOperandIndex : Nat := 0
deriving Inhabited, Repr, DecidableEq

/-- The index of the branch operand forwarded to block argument `blockArgumentIndex`. -/
def SuccessorOperands.getOperandIndex (operands : SuccessorOperands) (blockArgumentIndex : Nat) :
    Nat :=
  operands.beginOperandIndex + blockArgumentIndex

instance : GetElem SuccessorOperands Nat ValuePtr
    (fun operands blockArgumentIndex => blockArgumentIndex < operands.forwardedOperands.size) where
  getElem := fun operands blockArgumentIndex h => operands.forwardedOperands[blockArgumentIndex]'h

instance : GetElem? SuccessorOperands Nat ValuePtr
    (fun operands blockArgumentIndex => blockArgumentIndex < operands.forwardedOperands.size) where
  getElem? := fun operands blockArgumentIndex => operands.forwardedOperands[blockArgumentIndex]?

/-- Information exposed by operations that branch to successor blocks. -/
structure BranchOpInterface (Properties : Type) where
  /-- Return the operands passed to the indexed successor. -/
  getSuccessorOperandsImpl? :
    Properties → Array ValuePtr → Nat → Option SuccessorOperands
  /-- Return the index of the successor selected by the known constant operands. -/
  getSuccessorIndexForOperandsImpl? :
    Properties → Array (Option RuntimeValue) → Option Nat :=
      fun _ _ => none

class HasOpInfo (opCode: Type)
    extends IsOpCode opCode where
  /--
  Verify the local invariants of an operation. This typically includes checking
  that the number of operands, successors, results, and regions match the
  expected values for the operation type, as well as checking that referenced
  types are in bounds.
  -/
  verifyLocalInvariants :
    (opType : opCode) → (op : OperationPtr) → (ctx : WfIRContext opCode) →
    (opIn : op.InBounds ctx.raw) → Except String PUnit :=
      fun _ _ _ _ => pure ()
  /--
  Apply this opcode set's dialect-local fold table. The input array contains
  the known constant value of each operand, or `none` for a nonconstant
  operand. The output array holds one decision per result, in result order: an
  operation folds entirely or not at all, so a table entry for a multi-result
  operation must decide every result. Implementations are responsible for
  returning an in-range operand or a constant conforming to the corresponding
  result type.
  -/
  tryFold : (op : opCode) → propertiesOf op → Array TypeAttr →
    Array (Option RuntimeValue) → Option (Array FoldDecision) := fun _ _ _ _ => none
  /--
  The memory effects of an operation with this opcode and these properties,
  mirroring MLIR's `MemoryEffectOpInterface::getEffects`.
  -/
  getEffects : (op : opCode) → propertiesOf op → MemoryEffects :=
    fun _ _ => .unknown
  /--
  Whether an operation with this opcode materializes a literal constant
  value: no operands, one result, no side effects, and a result that is
  always determined by the operation's properties. Defaults to `false`
  for every opcode, which conservatively treats nothing as constant.
  -/
  isConstantLike : opCode → Bool := fun _ => false
  /--
  Whether permuting an operation's operands preserves all its results with
  its properties unchanged. For binary operations this means `op x y` and
  `op y x` compute the same results, including poison behavior. Defaults to
  `false` for opcodes whose commutativity has not been declared.
  -/
  isCommutative : opCode → Bool := fun _ => false
  /--
  Whether an operation with this opcode produces a wholly poisoned result
  whenever any one of its operands is wholly poison, mirroring LLVM's
  `propagatesPoison`. Defaults to `false` for every opcode, which
  conservatively propagates nothing.
  -/
  propagatesPoison : opCode → Bool := fun _ => false
  /--
  Information about operations that define a symbol.
  -/
  symbolInterface? : (op : opCode) → Option (SymbolOpInterface (propertiesOf op)) :=
    fun _ => none
  /--
  Information about operations that act like functions.
  -/
  functionInterface? : (op : opCode) → Option (FunctionOpInterface (propertiesOf op)) :=
    fun _ => none
  /--
  Operations that act like functions must define a symbol.
  -/
  functionInterface_requires_symbol :
      ∀ {op f}, functionInterface? op = some f → (symbolInterface? op).isSome := by
    intro op f hf
    cases op <;> cases hf <;> rfl
  /--
  Operations that act like functions always have a symbol name: as in MLIR, a function is never
  an optional symbol.
  -/
  functionInterface_getSymName_isSome :
      ∀ {op f symbolInterface}, functionInterface? op = some f →
        symbolInterface? op = some symbolInterface →
        ∀ {props}, (symbolInterface.getSymName props).isSome := by
    intro op f symbolInterface hf hs props
    cases op <;> cases hf <;> cases hs <;> rfl
  /--
  Information about call-like operations.
  -/
  callOpInterface? : (op : opCode) → Option (CallOpInterface (propertiesOf op)) :=
    fun _ => none
  /--
  Information about operations that branch to successor blocks.
  -/
  branchOpInterface? : (op : opCode) → Option (BranchOpInterface (propertiesOf op)) :=
    fun _ => none
  /--
  The unconditional branch and properties to use when a branch's selected
  successor is known. The caller supplies that successor and its forwarded
  operands. Preserve properties that still apply to the unconditional branch;
  return `none` for non-branches or unsupported conversions.
  -/
  unconditionalBranch? : (op : opCode) → propertiesOf op → Option (OpKind opCode) :=
    fun _ _ => none
  /--
  Return the kind of the indexed region inside an operation with this opcode.
  This mirrors MLIR's `RegionKindInterface` default: regions are SSACFG unless
  the operation is known to define graph regions.
  -/
  getRegionKind : opCode → Nat → RegionKind := fun _ _ => .SSACFG
  /--
  Whether definitions in the indexed region must dominate their uses. A false
  result denotes graph-style semantics, where only a single block can be in the
  region, and operation order does not impose SSA dominance.
  -/
  hasSSADominance : opCode → Nat → Bool
  /--
  Whether the indexed region is exempt from the requirement that each of its
  blocks ends in a terminator, mirroring MLIR's `NoTerminator` trait.

  This is deliberately separate from the region kind. A graph region implies
  no terminator, but the converse does not hold: MLIR gives `pdl.rewrite` a
  body that is an ordinary SSACFG region and yet carries `NoTerminator`.
  Encoding such a region as a graph region would silently drop SSA dominance
  from the model in order to relax an unrelated requirement.

  Defaults to `false` for every opcode, which conservatively keeps the
  terminator requirement.
  -/
  hasNoTerminator : opCode → Nat → Bool := fun _ _ => false
  /--
  Does this OpCode count as an MLIR basic block terminator?
  -/
  isTerminator : opCode → Bool := fun _ => false
  /--
  Whether this operation has MLIR's `IsolatedFromAbove` trait. Operations in
  each of its regions may only use values defined in that region or one of its
  nested regions.
  -/
  isIsolatedFromAbove : opCode → Bool := fun _ => false
  /--
  Whether this operation has MLIR's `SymbolTable` trait: the symbols in its single region can be
  looked up by name.
  -/
  isSymbolTable : opCode → Bool := fun _ => false

  /--
  Called by the parser each time a type is parsed immediately within a an op
  of the implementing dialect (operands, results, block args, etc.). Dialects
  which need to parse types that have the same printed name but are represented
  differently can override this to apply the required refinement.
  -/
  refineParsedType : opCode → TypeAttr → TypeAttr := fun _ t => t

attribute [get_effects] HasOpInfo.getEffects
attribute [is_terminator] HasOpInfo.isTerminator

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-- Verify the local invariants of an operation using its opcode interface. -/
@[inline]
abbrev OperationPtr.verifyLocalInvariants (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit :=
  HasOpInfo.verifyLocalInvariants (op.getOpType ctx.raw opIn) op ctx opIn

/--
  Whether this region is exempt from the requirement that each of its blocks
  ends in a terminator.
-/
@[expose, inline]
public def RegionPtr.hasNoTerminator (region : RegionPtr) (ctx : WfIRContext OpInfo) : Bool :=
  match region.getParent! ctx.raw with
  | some parentOp =>
    HasOpInfo.hasNoTerminator (parentOp.getOpType! ctx.raw) ((parentOp.getRegions! ctx.raw).idxOf region)
  | none => false

/--
  Reject the properties of an operation whose schema has none. `name` prefixes the
  error message, e.g. `"tensor"` or `"pdl.erase"`.
-/
def expectNoProperties (name : String) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String Unit :=
  if attrDict.size > 0 then
    let plural := if attrDict.size = 1 then "property" else "properties"
    .error s!"{name}: expected no properties, but got {attrDict.size} {plural}"
  else
    .ok ()

end -- public section

end Veir
