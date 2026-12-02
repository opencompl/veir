module

public import Veir.GlobalOpInfo
public import Veir.PatternRewriter.Puddle.Definitions

/-!
# Legalization Rules

This file defines how a target specifies which GMIR operations it can select, and how the others
are legalized.

Also see:
https://github.com/llvm/llvm-project/blob/main/llvm/include/llvm/CodeGen/GlobalISel/LegalizerInfo.h
-/

namespace Veir

public section

variable {opcode : GMIR} {Properties : Type}

/-!
## Legality queries

The legality of a gMIR operation depends on its opcode, on the type of each of its type groups (see
`GMIR.genericOpInfo`), and on its properties.
-/

/--
`LegalityQuery` bundles all the information that's needed to decide whether an operation with
`Properties` is legal or not. LLVM's query has the immediate operands, which VeIR keeps in the
properties.
-/
structure LegalityQuery (Properties : Type) where
  /-- The type of each type group of the operation. -/
  types : Array LLT
  /-- The properties of the operation. -/
  properties : Properties

/--
The type of each type group of `op`, indexed by the type group.
The type groups in `GMIR.genericOpInfo` are expected to be numbered by the order in which they first appear.
-/
def GMIR.getTypeGroupTypes (opCode : GMIR) (op : OperationPtr) (ctx : IRContext OpCode)
    (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind) :
    Array TypeAttr := Id.run do
  let mut types := #[]
  for (.type group, type) in opCode.getTypedGroups op ctx hop hctx do
    if group == types.size then
      types := types.push type
  return types

/--
The legality query of an operation whose type groups have `types` and whose properties are
`properties`. Returns `none` if one of the types has no low-level type.
TODO: Support the byte type.
-/
def LegalityQuery.ofTypes? (types : Array TypeAttr) (properties : Properties) :
    Option (LegalityQuery Properties) := do
  return { types := ← types.mapM LLT.ofType?, properties }

/-- The legality query of `op`. Returns `none` if one of its types has no low-level type. -/
def LegalityQuery.of? (ctx : IRContext OpCode) (op : OperationPtr) (opcode : GMIR)
    (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind)
    (hcode : op.getOpType ctx hop = opcode := by grind) :
    Option (LegalityQuery (GMIR.propertiesOf opcode)) :=
  LegalityQuery.ofTypes? (opcode.getTypeGroupTypes op ctx hop hctx) (op.getProperties ctx opcode hop hcode)

/-- The numeric index of a type group. -/
@[expose]
def TypeGroup.index : TypeGroup → Nat
  | .type idx => idx

/-- The common LLT of an existing type group. -/
def LegalityQuery.getLLT (query : LegalityQuery Properties) (typeIdx : TypeGroup)
    (h : typeIdx.index < query.types.size) : LLT :=
  query.types[typeIdx.index]'h

/-- Missing type groups reject a legality rule rather than supplying a default type. -/
def LegalityQuery.getLLT? (query : LegalityQuery Properties) (typeIdx : TypeGroup) : Option LLT :=
  if h : typeIdx.index < query.types.size then some (query.getLLT typeIdx h) else none

/-- A condition on a legality query. -/
abbrev LegalityPredicate (Properties : Type) := LegalityQuery Properties → Bool

namespace LegalityPredicate

/-- True if type group `typeIdx` is `type`. -/
def typeIs (typeIdx : TypeGroup) (type : LLT) : LegalityPredicate Properties :=
  fun query => query.getLLT? typeIdx == some type

/-- True if type group `typeIdx` is a scalar narrower than `width` bits. -/
def scalarNarrowerThan (typeIdx : TypeGroup) (width : Nat) : LegalityPredicate Properties :=
  fun query => match query.getLLT? typeIdx with
    | some (.scalar width') => width' < width
    | _ => false

/-- True if type group `typeIdx` is a scalar wider than `width` bits. -/
def scalarWiderThan (typeIdx : TypeGroup) (width : Nat) : LegalityPredicate Properties :=
  fun query => match query.getLLT? typeIdx with
    | some (.scalar width') => width < width'
    | _ => false

/-- True if all of `predicates` hold. -/
def all (predicates : List (LegalityPredicate Properties)) : LegalityPredicate Properties :=
  fun query => predicates.all (· query)

end LegalityPredicate

/-!
## Legalization rules

A target gives a list of rules for each opcode. The legalizer takes the action of the first rule
that applies, and the operation is unsupported when no rule applies.
-/

/-- The action the legalizer takes on an operation. -/
inductive LegalizeAction where
  /--
  The operation is expected to be selectable directly by the target, and no transformation is
  necessary.
  -/
  | legal
  /-- The operation should be implemented with type group `typeIdx` widened to `width` bits. -/
  | widenScalar (typeIdx : TypeGroup) (width : Nat)
  /--
  The operation should be implemented with several operations on type group `typeIdx` narrowed to
  `width` bits. For example, a 128-bit add can be implemented with 64-bit adds with carry.
  -/
  | narrowScalar (typeIdx : TypeGroup) (width : Nat)
  /-- The operation is expanded into legal operations, as in `LegalizerHelper::lower`. -/
  | lower
  /-- The operation is legalized by the target's `legalizeCustom` pattern. -/
  | custom
  /-- This operation is completely unsupported on the target. -/
  | unsupported

/-- A single legalization rule. Returns the action to take, or `none` if the rule does not apply. -/
abbrev LegalizeRule (Properties : Type) := LegalityQuery Properties → Option LegalizeAction

namespace LegalizeRule

/-- The operation is legal if `predicate` is true. -/
def legalIf (predicate : LegalityPredicate Properties) : LegalizeRule Properties :=
  fun query => if predicate query then some .legal else none

/-- The operation is legal when type group 0 is any type in `types`. -/
def legalFor (types : List LLT) : LegalizeRule Properties :=
  legalIf fun query => (query.getLLT? (.type 0)).any types.contains

/-- The operation is legal when type groups 0 and 1 are any type pair in `pairs`. -/
def legalForTypePairs (pairs : List (LLT × LLT)) : LegalizeRule Properties :=
  legalIf fun query => match query.getLLT? (.type 0), query.getLLT? (.type 1) with
    | some lhs, some rhs => pairs.contains (lhs, rhs)
    | _, _ => false

/-- The operation is always legal. -/
def alwaysLegal : LegalizeRule Properties :=
  legalIf fun _ => true

/-- Lower the operation if `predicate` is true. -/
def lowerIf (predicate : LegalityPredicate Properties) : LegalizeRule Properties :=
  fun query => if predicate query then some .lower else none

/-- Always lower the operation. -/
def lower : LegalizeRule Properties :=
  lowerIf fun _ => true

/-- Use the target's `legalizeCustom` pattern if `predicate` is true. -/
def customIf (predicate : LegalityPredicate Properties) : LegalizeRule Properties :=
  fun query => if predicate query then some .custom else none

/-- Use the target's `legalizeCustom` pattern when type group 0 is any type in `types`. -/
def customFor (types : List LLT) : LegalizeRule Properties :=
  customIf fun query => (query.getLLT? (.type 0)).any types.contains

/--
Use the target's `legalizeCustom` pattern when type groups 0 and 1 are any type pair in `pairs`.
-/
def customForTypePairs (pairs : List (LLT × LLT)) : LegalizeRule Properties :=
  customIf fun query => match query.getLLT? (.type 0), query.getLLT? (.type 1) with
    | some lhs, some rhs => pairs.contains (lhs, rhs)
    | _, _ => false

/-- Widen the scalar to the width selected by `mutation` if `predicate` is true. -/
def widenScalarIf (predicate : LegalityPredicate Properties)
    (mutation : LegalityQuery Properties → TypeGroup × Nat) : LegalizeRule Properties :=
  fun query => if predicate query then
    let (typeIdx, width) := mutation query
    some (.widenScalar typeIdx width)
  else none

/-- Ensure the scalar of type group `typeIdx` is at least `width` bits wide. -/
def minScalar (typeIdx : TypeGroup) (width : Nat) : LegalizeRule Properties :=
  widenScalarIf (.scalarNarrowerThan typeIdx width) fun _ => (typeIdx, width)

/-- Widen the scalar of type group `typeIdx` to the next power of two, if it is not one. -/
def widenScalarToNextPow2 (typeIdx : TypeGroup) : LegalizeRule Properties :=
  fun query => match query.getLLT? typeIdx with
    | some (.scalar width) =>
      if width.nextPowerOfTwo = width then none
      else some (.widenScalar typeIdx width.nextPowerOfTwo)
    | _ => none

/--
Ensure the scalar of type group `typeIdx` is as wide as the scalar of type group `sameAs`.
Unlike LLVM's `scalarSameSizeAs`, this only widens.
-/
def scalarSameSizeAs (typeIdx sameAs : TypeGroup) : LegalizeRule Properties :=
  fun query => match query.getLLT? sameAs with
    | some (.scalar width) => minScalar typeIdx width query
    | _ => none

/-- Narrow the scalar to the width selected by `mutation` if `predicate` is true. -/
def narrowScalarIf (predicate : LegalityPredicate Properties)
    (mutation : LegalityQuery Properties → TypeGroup × Nat) : LegalizeRule Properties :=
  fun query => if predicate query then
    let (typeIdx, width) := mutation query
    some (.narrowScalar typeIdx width)
  else none

/-- Ensure the scalar of type group `typeIdx` is at most `width` bits wide. -/
def maxScalar (typeIdx : TypeGroup) (width : Nat) : LegalizeRule Properties :=
  narrowScalarIf (.scalarWiderThan typeIdx width) fun _ => (typeIdx, width)

/-- Ensure the scalar of type group `typeIdx` is between `minWidth` and `maxWidth` bits wide. -/
def clampScalar (typeIdx : TypeGroup) (minWidth maxWidth : Nat) : LegalizeRule Properties :=
  fun query => (minScalar typeIdx minWidth query).or (maxScalar typeIdx maxWidth query)

end LegalizeRule

/--
A legal memory access, as LLVM's `TypePairAndMemDesc`. The sizes are in bits.
-/
structure TypePairAndMemDesc where
  /-- The type of the loaded or stored value (type group 0). -/
  valueType : LLT
  /-- The type of the address (type group 1). -/
  pointerType : LLT
  memSize : Nat
  minAlign : Nat

/-- The memory access is legal if it matches one of `descs`, as LLVM's `legalForTypesWithMemDesc`. -/
def LegalizeRule.legalForTypesWithMemDesc (descs : List TypePairAndMemDesc) :
    LegalizeRule MachineMemOperand :=
  legalIf fun query => descs.any fun desc =>
    query.getLLT? (.type 0) == some desc.valueType && query.getLLT? (.type 1) == some desc.pointerType &&
      query.properties.size.toNat == desc.memSize &&
      -- The memory operand's alignment is in bytes.
      desc.minAlign ≤ 8 * query.properties.alignment.toNat

/-- The legalization rules of a target. -/
structure LegalizerInfo where
  /-- The rules of each opcode, in the order they are tried. -/
  rules : (opcode : GMIR) → List (LegalizeRule (GMIR.propertiesOf opcode))
  /-- The rules for block arguments, which take the place of LLVM's `G_PHI`. -/
  blockArgumentRules : List (LegalizeRule Unit) := []
  /-- The pattern that legalizes an operation whose action is `custom`, if any. -/
  legalizeCustom : (opcode : GMIR) → Option (Puddle.Pattern OpCode) := fun _ => none

/-- The action of the first rule of `opcode` that applies to `query`. -/
def LegalizerInfo.getActionFor (info : LegalizerInfo) (opcode : GMIR)
    (query : LegalityQuery (GMIR.propertiesOf opcode)) : LegalizeAction :=
  (info.rules opcode).findSome? (· query) |>.getD .unsupported

/-- The action of the first block-argument rule that applies to `query`. -/
def LegalizerInfo.getBlockArgumentAction (info : LegalizerInfo) (query : LegalityQuery Unit) :
    LegalizeAction :=
  info.blockArgumentRules.findSome? (· query) |>.getD .unsupported

/--
Determine what action should be taken to legalize `op`, using the first rule of `opcode` that
applies.
-/
def LegalizerInfo.getAction (info : LegalizerInfo) (ctx : IRContext OpCode) (op : OperationPtr)
    (opcode : GMIR) (hop : op.InBounds ctx := by grind) (hctx : ctx.FieldsInBounds := by grind)
    (hcode : op.getOpType ctx hop = opcode := by grind) : LegalizeAction :=
  match LegalityQuery.of? ctx op opcode hop hctx hcode with
  | some query => info.getActionFor opcode query
  | none => .unsupported

/--
Whether an `opcode` operation whose type groups have `types` and whose properties are `properties`
is legal.
-/
def LegalizerInfo.isLegal (info : LegalizerInfo) (opcode : GMIR) (types : Array TypeAttr)
    (properties : GMIR.propertiesOf opcode) : Bool :=
  match LegalityQuery.ofTypes? types properties with
  | none => false
  | some query => info.getActionFor opcode query matches .legal

end

end Veir
