module

public import Veir.PatternRewriter.Puddle.Definitions
public import Veir.PatternRewriter.Basic


/-!
# Execution of Puddle Patterns

This file defines the runtime representation and execution of a Puddle pattern. It matches a pattern
against a root operation, creates replacement operations, resolves replacement values, and compiles
the complete rule to the local rewrite-pattern interface.
-/

namespace Veir.Puddle

public section

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-!
## Assignment and Bindings

This section defines the runtime representation of a Puddle pattern match, which consists of an
assignment of handles (`Assignment`) to concrete IR entities (`Binding`).

Note that the assignment between handles and IR entities does not prevent a handle from being bound
to a different kind of entity than its handle type. So, each getter need to check that the binding
is of the expected kind, and return `none` if it is not. This is a design choice to keep the
assignment representation simple and uniform, at the cost of some runtime checks that should be
eliminated by the compiler when the pattern is known at compile time.
-/

/-- Runtime values bound by Puddle handles. -/
inductive Binding (OpInfo : Type) [HasOpInfo OpInfo] where
| op (operation : OperationPtr)
| value (value : ValuePtr)
| type (type : TypeAttr)
| property (opCode : OpInfo) (value : propertiesOf opCode)
deriving DecidableEq

/--
Runtime bindings associating handles (with their IDs) to concrete IR entities.

Its data structure is an array of optional bindings, where the index corresponds to the handle ID.
This is equivalent to a map from handle IDs to bindings, but is more efficient for the case where
the handle IDs are dense, which is the common case when building Puddle patterns. The array is
extended as needed when new handles are created, and out-of-bounds accesses are treated as unbound
handles.
-/
structure Assignment (OpInfo : Type) [HasOpInfo OpInfo] where
  /-- Slots allocated by the matcher and extended as creation introduces new handles. -/
  bindings : Array (Option (Binding OpInfo))

namespace Assignment

/-- An empty assignment with a specified number of pre-allocated slots for handles. -/
@[expose]
def empty (OpInfo : Type) [HasOpInfo OpInfo] (size : Nat := 0) : Assignment OpInfo :=
  ⟨Array.replicate size none⟩

/-- Get the binding for a given handle. -/
@[expose]
def getBinding (assignment : Assignment OpInfo) {handleType : HandleType OpInfo}
    (handle : Handle OpInfo handleType) : Option (Binding OpInfo) :=
  assignment.bindings[handle.id]?.join

@[simp]
theorem getBinding_eq_some_iff (assignment : Assignment OpInfo)
    {handleType : HandleType OpInfo} (handle : Handle OpInfo handleType)
    (binding : Binding OpInfo) :
    assignment.getBinding handle = some binding ↔
      assignment.bindings[handle.id]? = some (some binding) := by
  unfold getBinding
  cases assignment.bindings[handle.id]? <;> simp_all

/-- Get the binding for a given operation handle. -/
@[expose]
def getOp (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .op) : Option OperationPtr :=
  match assignment.getBinding handle with
  | some (.op operation) => some operation
  | _ => none

/-- Get the binding for a given value handle. -/
@[expose]
def getValue (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .value) : Option ValuePtr :=
  match assignment.getBinding handle with
  | some (.value value) => some value
  | _ => none

/-- Get the binding for a given type handle. -/
@[expose]
def getType (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .type) : Option TypeAttr :=
  match assignment.getBinding handle with
  | some (.type type) => some type
  | _ => none

/-- Get the binding for a given property handle. -/
@[expose]
def getProperty (assignment : Assignment OpInfo)
    (handle : Handle OpInfo (.prop opCode)) : Option (propertiesOf opCode) :=
  match assignment.getBinding handle with
  | some (.property actualOpCode value) =>
    if h : actualOpCode = opCode then some (h ▸ value) else none
  | _ => none

/-- Get the bindings for an array of type handles. -/
@[expose]
def getTypes (assignment : Assignment OpInfo)
    (types : Array (Handle OpInfo .type)) : Option (Array TypeAttr) :=
  types.mapM (Assignment.getType assignment)

/-- Get the bindings for an array of value handles. -/
@[expose]
def getValues (assignment : Assignment OpInfo)
    (values : Array (Handle OpInfo .value)) : Option (Array ValuePtr) :=
  values.mapM (Assignment.getValue assignment)

/--
Binds a handle. If it is already bound, check that its existing binding agrees, otherwise fail.
-/
@[expose]
def bind (assignment : Assignment OpInfo) {handleType : HandleType OpInfo}
    (handle : Handle OpInfo handleType) (binding : Binding OpInfo) : Option (Assignment OpInfo) :=
  if h : handle.id < assignment.bindings.size then
    match assignment.bindings[handle.id] with
    | none => some ⟨assignment.bindings.set handle.id (some binding)⟩
    | some existing => if existing = binding then some assignment else none
  else
    /- The backing array is extended when the handle is out of bounds. -/
    some ⟨(assignment.bindings ++
      Array.replicate (handle.id - assignment.bindings.size) none).push (some binding)⟩

/-- Bind an operation handle, or check that it already denotes the same operation. -/
@[expose, inline]
def bindOp (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .op) (operation : OperationPtr) : Option (Assignment OpInfo) :=
  Assignment.bind assignment handle (.op operation)

/-- Bind a value handle, or check that it already denotes the same value. -/
@[expose, inline]
def bindValue (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .value) (value : ValuePtr) : Option (Assignment OpInfo) :=
  Assignment.bind assignment handle (.value value)

/-- Bind a type handle, or check that it already denotes the same type. -/
@[expose, inline]
def bindType (assignment : Assignment OpInfo)
    (handle : Handle OpInfo .type) (type : TypeAttr) : Option (Assignment OpInfo) :=
  Assignment.bind assignment handle (.type type)

/-- Bind a property handle, or check that it already denotes the same property. -/
@[expose, inline]
def bindProperty (assignment : Assignment OpInfo)
    (handle : Handle OpInfo (.prop opCode)) (value : propertiesOf opCode) :
    Option (Assignment OpInfo) :=
  Assignment.bind assignment handle (.property opCode value)

/--
Bind a list of value handles to values, or check that it already denotes the same values.
Return `none` if the lists have different lengths.
-/
@[expose, inline, specialize handles]
def bindValues (assignment : Assignment OpInfo)
    (handles : List (Handle OpInfo .value)) (values : List ValuePtr) :
    Option (Assignment OpInfo) :=
  match handles, values with
  | [], [] => some assignment
  | handle :: handles, value :: values => do
    let assignment ← Assignment.bindValue assignment handle value
    Assignment.bindValues assignment handles values
  | _, _ => none

/--
Bind a list of type handles to types, or check that it already denotes the same types.
Return `none` if the lists have different lengths.
-/
@[expose, inline, specialize handles]
def bindTypes (assignment : Assignment OpInfo)
    (handles : List (Handle OpInfo .type)) (types : List TypeAttr) : Option (Assignment OpInfo) :=
  match handles, types with
  | [], [] => some assignment
  | handle :: handles, type :: types => do
    let assignment ← Assignment.bindType assignment handle type
    Assignment.bindTypes assignment handles types
  | _, _ => none

/--
Given a possibly bound operation handle and a list of possibly bound result handles, try to find
the operation that is bound to the operation handle, or that produces one of the bound result
handles.

This function is used during the execution of a `MatchDecl.operation` to find the operation that is
being matched. Since any matched operation should be accessible from the root (either because they
are the root, or because one of their results is used by an operation accessible from the root),
this function should always succeed for any well-formed match program. If it fails, it indicates
that the match program is invalid because the operation is unreachable from the root.
-/
@[expose, inline_if_reduce]
def findOp (assignment : Assignment OpInfo) (opHandle : Handle OpInfo .op)
    (results : Array (Handle OpInfo .value)) : Option OperationPtr :=
  match Assignment.getOp assignment opHandle with
  | some operation => some operation
  | none => do
    let firstBoundResult ← results.findSome? assignment.getValue
    let .opResult resultPtr := firstBoundResult | none
    return resultPtr.op

end Assignment

namespace MetadataTuple.Atom

/-- Resolve a metadata atom's handle against a concrete assignment. -/
@[expose]
def resolve (metadataAtom : MetadataTuple.Atom OpInfo T) (assignment : Assignment OpInfo)
    (handle : T) : Option metadataAtom.Value :=
  match metadataAtom with
  | .type => assignment.getType handle
  | .property _ => assignment.getProperty handle

/-- Bind a metadata atom's handle in a concrete assignment. -/
@[expose]
def bind (metadataAtom : MetadataTuple.Atom OpInfo T) (assignment : Assignment OpInfo)
    (handle : T) (value : metadataAtom.Value) : Option (Assignment OpInfo) :=
  match metadataAtom with
  | .type => assignment.bindType handle value
  | .property _ => assignment.bindProperty handle value

end MetadataTuple.Atom

namespace MetadataTuple.Shape

/-- Resolve every handle in a metadata-tuple shape against a concrete assignment. -/
@[expose]
def resolve (shape : MetadataTuple.Shape OpInfo Handles) (assignment : Assignment OpInfo)
  (handles : Handles) : Option shape.Values :=
match shape with
| .unit => some ()
| .atom metadataAtom => metadataAtom.resolve assignment handles
| .cons head tail => do
    let headValue ← head.resolve assignment handles.1
    let tailValues ← tail.resolve assignment handles.2
    return (headValue, tailValues)

/-- Bind every handle in a metadata-tuple shape in a concrete assignment. -/
@[expose]
def bind (shape : MetadataTuple.Shape OpInfo Handles) (assignment : Assignment OpInfo)
    (handles : Handles) (values : shape.Values) : Option (Assignment OpInfo) :=
match shape with
| .unit => some assignment
| .atom metadataAtom => metadataAtom.bind assignment handles values
| .cons head tail => do
    let assignment ← head.bind assignment handles.1 values.1
    tail.bind assignment handles.2 values.2

end MetadataTuple.Shape

namespace MetadataTuple

/-- Resolve all handles in a metadata tuple against a concrete assignment. -/
@[expose]
def resolve {Handles : Type} [self : IsMetadataTuple OpInfo Handles]
    (assignment : Assignment OpInfo) (handles : Handles) : Option (MetadataValues OpInfo Handles) :=
  self.shape.resolve assignment handles

/-- Bind all handles in a metadata tuple in a concrete assignment. -/
@[expose]
def bind {Handles : Type} [self : IsMetadataTuple OpInfo Handles]
    (assignment : Assignment OpInfo) (handles : Handles) (values : MetadataValues OpInfo Handles) :
    Option (Assignment OpInfo) :=
  self.shape.bind assignment handles values


/-! Canonical tuple equations used when reducing inline native declarations in proofs. -/

@[simp]
theorem resolve_unit (assignment : Assignment OpInfo) (handles : Unit) :
    resolve assignment handles = some () := by
  rfl

@[simp]
theorem resolve_type (assignment : Assignment OpInfo) (handle : Handle OpInfo .type) :
    resolve assignment handle = assignment.getType handle := by
  rfl

@[simp]
theorem resolve_property (assignment : Assignment OpInfo) {opCode : OpInfo}
    (handle : Handle OpInfo (.prop opCode)) :
    resolve assignment handle = assignment.getProperty handle := by
  rfl

@[simp]
theorem resolve_type_cons {Tail : Type} [IsMetadataTuple OpInfo Tail]
    (assignment : Assignment OpInfo) (handles : Handle OpInfo .type × Tail) :
    resolve assignment handles = do
      let headValue ← assignment.getType handles.1
      let tailValues ← resolve assignment handles.2
      return (headValue, tailValues) := by
  rfl

@[simp]
theorem resolve_property_cons {Tail : Type} [IsMetadataTuple OpInfo Tail]
    (assignment : Assignment OpInfo) {opCode : OpInfo}
    (handles : Handle OpInfo (.prop opCode) × Tail) :
    resolve assignment handles = do
      let headValue ← assignment.getProperty handles.1
      let tailValues ← resolve assignment handles.2
      return (headValue, tailValues) := by
  rfl

@[simp]
theorem bind_unit (assignment : Assignment OpInfo) (handles values : Unit) :
    bind assignment handles values = some assignment := by
  rfl

@[simp]
theorem bind_type (assignment : Assignment OpInfo) (handle : Handle OpInfo .type)
    (value : TypeAttr) :
    bind assignment handle value = assignment.bindType handle value := by
  rfl

@[simp]
theorem bind_property (assignment : Assignment OpInfo) {opCode : OpInfo}
    (handle : Handle OpInfo (.prop opCode)) (value : propertiesOf opCode) :
    bind assignment handle value = assignment.bindProperty handle value := by
  rfl

end MetadataTuple

def Binding.InBounds (binding : Binding OpInfo) (ctx : IRContext OpInfo) : Prop :=
  match binding with
  | .op ptr => ptr.InBounds ctx
  | .value ptr => ptr.InBounds ctx
  | _ => True

def Assignment.InBounds (assignment : Assignment OpInfo) (ctx : IRContext OpInfo) : Prop :=
  ∀ (i : Nat) (binding : Binding OpInfo), assignment.bindings[i]? = some (some binding) → binding.InBounds ctx

section Bounds

variable {assignment result : Assignment OpInfo} {ctx ctx' : IRContext OpInfo}
variable {binding : Binding OpInfo} {op : OperationPtr} {value : ValuePtr}

@[grind →]
theorem Assignment.getOp_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.getOp handle = some op) : op.InBounds ctx := by
  unfold getOp getBinding at heq
  grind [Assignment.InBounds, Binding.InBounds]

@[grind →]
theorem Assignment.getValue_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.getValue handle = some value) : value.InBounds ctx := by
  unfold getValue getBinding at heq
  grind [Assignment.InBounds, Binding.InBounds]

@[grind →]
theorem Assignment.bind_inBounds (h : assignment.InBounds ctx) (hb : binding.InBounds ctx)
    (heq : assignment.bind handle binding = some result) : result.InBounds ctx := by
  unfold bind at heq
  unfold InBounds at *
  split at heq
  · split at heq <;> grind
  · grind

@[grind →]
theorem Assignment.bindValue_inBounds (h : assignment.InBounds ctx)
    (hv : value.InBounds ctx) (heq : assignment.bindValue handle value = some result) :
    result.InBounds ctx :=
  Assignment.bind_inBounds (binding := .value value) h hv heq

@[grind →]
theorem Assignment.bindOp_inBounds (h : assignment.InBounds ctx)
    (hop : op.InBounds ctx) (heq : assignment.bindOp handle op = some result) :
    result.InBounds ctx :=
  Assignment.bind_inBounds (binding := .op op) h hop heq

@[grind →]
theorem Assignment.bindType_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.bindType handle type = some result) : result.InBounds ctx :=
  Assignment.bind_inBounds h (by trivial) heq

@[grind →]
theorem Assignment.bindProperty_inBounds {code : OpInfo} {property : propertiesOf code}
    {handle : Handle OpInfo (.prop code)} (h : assignment.InBounds ctx)
    (heq : assignment.bindProperty handle property = some result) : result.InBounds ctx :=
  Assignment.bind_inBounds h (by trivial) heq

@[grind →]
theorem Assignment.bindValues_inBounds {values : List ValuePtr} (h : assignment.InBounds ctx)
    (hvalues : ∀ value ∈ values, value.InBounds ctx)
    (heq : assignment.bindValues handles values = some result) : result.InBounds ctx := by
  induction handles generalizing assignment values result with
  | nil => cases values <;> simp_all [bindValues]
  | cons handle handles ih =>
    cases values with
    | nil => simp [bindValues] at heq
    | cons value values =>
      simp only [bindValues, Bind.bind, Pure.pure, Option.bind_eq_some_iff] at heq
      obtain ⟨next, hbind, hrec⟩ := heq
      have hv : value.InBounds ctx := hvalues value (by simp)
      have hnext := Assignment.bindValue_inBounds h hv hbind
      exact ih hnext (fun value hv => hvalues value (by simp [hv])) hrec

@[grind →]
theorem Assignment.bindTypes_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.bindTypes handles types = some result) : result.InBounds ctx := by
  fun_induction bindTypes assignment handles types generalizing result <;>
    (try simp_all only [Bind.bind, Pure.pure, Option.bind_eq_some_iff]) <;>
    grind [bindType, Binding.InBounds]

@[grind →]
theorem Assignment.findOp_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.findOp handle results = some op) : op.InBounds ctx := by
  unfold findOp at heq
  split at heq
  · grind
  · simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff] at heq
    obtain ⟨value, hfind, hvalue⟩ := heq
    obtain ⟨before, handle, after, _, hget, _⟩ := Array.findSome?_eq_some_iff.mp hfind
    have hv := Assignment.getValue_inBounds h hget
    cases value <;> grind

@[grind →]
theorem Assignment.getValues_inBounds (h : assignment.InBounds ctx)
    (heq : assignment.getValues handles = some values) :
    ∀ value ∈ values, value.InBounds ctx := by
  unfold getValues at heq
  intro value hmem
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
  have hsize := Array.size_eq_of_mapM_eq_some heq
  have hget := Array.mapM_option_eq_some_implies heq i (by grind)
  exact Assignment.getValue_inBounds h hget

@[grind →]
theorem MetadataTuple.Atom.bind_inBounds {atom : MetadataTuple.Atom OpInfo T}
    {handle : T} {value : atom.Value} (h : assignment.InBounds ctx)
    (heq : atom.bind assignment handle value = some result) : result.InBounds ctx := by
  cases atom <;> simp only [bind, Assignment.bindType, Assignment.bindProperty] at heq
  all_goals exact Assignment.bind_inBounds h (by trivial) heq

@[grind →]
theorem MetadataTuple.Shape.bind_inBounds {shape : MetadataTuple.Shape OpInfo T}
    {handles : T} {values : shape.Values} (h : assignment.InBounds ctx)
    (heq : shape.bind assignment handles values = some result) : result.InBounds ctx := by
  fun_induction MetadataTuple.Shape.bind shape assignment handles values generalizing result <;>
    (try simp_all only [Bind.bind, Pure.pure, Option.bind_eq_some_iff]) <;> grind

@[grind →]
theorem MetadataTuple.bind_inBounds {Handles : Type} [IsMetadataTuple OpInfo Handles]
    {handles : Handles} {values : MetadataValues OpInfo Handles} (h : assignment.InBounds ctx)
    (heq : MetadataTuple.bind assignment handles values = some result) : result.InBounds ctx := by
  exact MetadataTuple.Shape.bind_inBounds h heq

/--
Interpret a single declarative match instruction, returning `none` if the match fails, or an updated
assignment if it succeeds.
-/
@[expose, inline_if_reduce]
def MatchDecl.run (decl : MatchDecl OpInfo) (ctx : WfIRContext OpInfo)
    (assignment : Assignment OpInfo) (hassignment : assignment.InBounds ctx.raw) : Option (Assignment OpInfo) := do
  match decl with
  | .operation opCode operands resultTypes property propertyHandle opHandle results _ =>
    /- First, find the matched operation through its handle or one of its result handles. -/
    rlet! matchedOp ← Assignment.findOp assignment opHandle results
    /- Then, bind the operation and result handles. -/
    rlet! assignment ← Assignment.bindOp assignment opHandle matchedOp
    rlet! assignment ←
      Assignment.bindValues assignment results.toList (matchedOp.getResults ctx.raw).toList
    /- Check that the opcode is valid. -/
    rlet true := decide (matchedOp.getOpType ctx.raw (by grind) = opCode) | none
    let actualProperties := matchedOp.getProperties ctx.raw opCode
    /- Check that the properties are valid, and bind them. -/
    guard (property actualProperties)
    rlet! assignment ← Assignment.bindProperty assignment propertyHandle actualProperties
    let actualResultTypes := matchedOp.getResultTypes ctx.raw
    /- Check that the result types are valid and bind them. -/
    guard (actualResultTypes.size = resultTypes.size)
    rlet! assignment ← Assignment.bindTypes assignment
      resultTypes.toList actualResultTypes.toList
    /- Check that the operands are valid and bind them. -/
    let actualOperands := matchedOp.getOperands ctx.raw
    guard (actualOperands.size = operands.size)
    Assignment.bindValues assignment operands.toList actualOperands.toList
  | .value typeHandle valueHandle =>
    /- Get the value from the assignment (as it should already be bound), and bind its type. -/
    rlet! value ← Assignment.getValue assignment valueHandle
    Assignment.bindType assignment typeHandle (value.getType ctx.raw (by grind))
  | .type matcher typeHandle =>
    /-
    Get the type from the assignment (as it should already be bound), and check that it satisfies
    the matcher.
    -/
    let actual ← Assignment.getType assignment typeHandle
    guard (matcher actual)
    return assignment
  | inspectOperation opHandle inspect outputs =>
    rlet! inspectedOp ← Assignment.getOp assignment opHandle
    let values ← inspect ctx inspectedOp (by grind)
    MetadataTuple.bind assignment outputs values
  | applyNative inputs predicate =>
    let values ← MetadataTuple.resolve assignment inputs
    guard (predicate values)
    return assignment

@[grind →]
theorem MatchDecl.run_inBounds {ctx : WfIRContext OpInfo} {decl : MatchDecl OpInfo}
    (h : assignment.InBounds ctx.raw)
    (heq : decl.run ctx assignment h = some result) : result.InBounds ctx.raw := by
  cases decl <;> simp only [MatchDecl.run] at heq
  all_goals repeat' split at heq
  all_goals try simp_all only [Bind.bind, Pure.pure, Option.bind_eq_some_iff,
    Option.some.injEq, reduceCtorEq]
  all_goals grind [Assignment.bindOp, Assignment.bindProperty,
    Assignment.bindType, Binding.InBounds, OperationPtr.getResults_mem_inBounds]

/--
Interpret a list of declarative match instructions, returning `none` if any match fails, or an
updated assignment if all matches succeed.
-/
@[expose, inline_if_reduce]
def MatchProg.runDecls (decls : List (MatchDecl OpInfo)) (ctx : WfIRContext OpInfo)
    (assignment : Assignment OpInfo) (hassignment : assignment.InBounds ctx.raw) : Option (Assignment OpInfo) :=
  match decls with
  | [] => some assignment
  | decl :: decls => do
    rlet! next ← decl.run ctx assignment hassignment
    runDecls decls ctx next (by grind)

@[grind →]
theorem MatchProg.runDecls_inBounds {ctx : WfIRContext OpInfo} {decls : List (MatchDecl OpInfo)}
    (h : assignment.InBounds ctx.raw)
    (heq : MatchProg.runDecls decls ctx assignment h = some result) : result.InBounds ctx.raw := by
  induction decls generalizing assignment <;>
    simp_all only [MatchProg.runDecls, Bind.bind, Pure.pure, Option.bind_eq_some_iff] <;> grind

/--
Interpret a match program, returning `none` if any match fails, or an updated assignment if the
match succeeds.
-/
@[expose, inline]
def MatchProg.run (prog : MatchProg OpInfo α) (ctx : WfIRContext OpInfo)
    (root : OperationPtr) (hop : root.InBounds ctx.raw) : Option (Assignment OpInfo) :=
  do
    /- Early exit speeds things up substantially, but remove this when we get
       per-opcode dispatch -/
    if let .operation opCode .. :: _ := prog.decls then
      guard (root.getOpType ctx.raw hop = opCode)
    have hempty : (Assignment.empty OpInfo prog.numHandles).InBounds ctx.raw := by
      grind [Assignment.empty, Assignment.InBounds]
    rlet! assignment ← Assignment.bindOp
      (Assignment.empty OpInfo prog.numHandles) prog.rootHandle root
    MatchProg.runDecls prog.decls ctx assignment (by grind)

/-- Successful matching of `root` by `prog`. -/
@[expose]
def MatchProg.Matches (prog : MatchProg OpInfo α) (ctx : WfIRContext OpInfo)
    (root : OperationPtr) (assignment : Assignment OpInfo) (hop : root.InBounds ctx.raw) : Prop :=
  prog.run ctx root hop = some assignment

@[grind →]
theorem MatchProg.run_inBounds {ctx : WfIRContext OpInfo} {prog : MatchProg OpInfo α}
    (hop : root.InBounds ctx.raw) (heq : prog.run ctx root hop = some result) :
    result.InBounds ctx.raw := by
  have hempty : (Assignment.empty OpInfo prog.numHandles).InBounds ctx.raw := by
    grind [Assignment.empty, Assignment.InBounds]
  simp only [MatchProg.run] at heq
  split at heq <;>
    (try simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff] at heq) <;> grind

end Bounds

structure CreationResultOf (oldBounds : GenericPtr → Prop) where
  ctx : WfIRContext OpInfo
  operations : Array OperationPtr
  assignment : Assignment OpInfo
  preserves : ∀ ptr : GenericPtr, oldBounds ptr → ptr.InBounds ctx.raw := by grind
  operationsIn : ∀ op ∈ operations, op.InBounds ctx.raw := by grind
  assignmentIn : assignment.InBounds ctx.raw := by grind

abbrev CreationResult (oldCtx : WfIRContext OpInfo) :=
  CreationResultOf (OpInfo := OpInfo) (fun ptr => ptr.InBounds oldCtx.raw)

@[grind .]
theorem Assignment.InBounds.mono {assignment : Assignment OpInfo} {ctx ctx' : IRContext OpInfo}
    (h : assignment.InBounds ctx)
    (hmono : ∀ ptr : GenericPtr, ptr.InBounds ctx → ptr.InBounds ctx') : assignment.InBounds ctx' := by
  unfold Assignment.InBounds at *
  intro i binding heq
  have hb := h i binding heq
  cases binding <;> simp only [Binding.InBounds] at * <;> grind

/--
Execute one creation declaration, returning any operations it creates and the updated assignment.
-/
@[expose]
def CreateDecl.run (decl : CreateDecl OpInfo) (assignment : Assignment OpInfo)
    (ctx : WfIRContext OpInfo) (hassignment : assignment.InBounds ctx.raw) :
    Option (CreationResult ctx) := do
  match decl with
  | .property _ value result =>
    rlet! assignment ← Assignment.bindProperty assignment result value
    return { ctx, operations := #[], assignment }
  | .operation opCode operandHandles resultTypeHandles properties opHandle resultHandles =>
    /- Get the operands, result types, and properties of the new operation. -/
    rlet! operands ← Assignment.getValues assignment operandHandles
    let resultTypes ← Assignment.getTypes assignment resultTypeHandles
    let properties ← Assignment.getProperty assignment properties
    _root_.guard (resultHandles.size = resultTypes.size)
    have hoper : ∀ operand ∈ operands, operand.InBounds ctx.raw := by grind
    rlet! (newCtx, newOp) ←
      WfRewriter.createOp ctx opCode resultTypes operands #[] #[] properties none hoper
    have hmono : ∀ ptr : GenericPtr, ptr.InBounds ctx.raw → ptr.InBounds newCtx.raw := by grind
    have hassignment' := Assignment.InBounds.mono hassignment hmono
    rlet! assignment ← Assignment.bindOp assignment opHandle newOp
    rlet! assignment ← Assignment.bindValues assignment resultHandles.toList
      (newOp.getResults newCtx.raw).toList
    return { ctx := newCtx, operations := #[newOp], assignment }
  | .type value result =>
    rlet! assignment ← Assignment.bindType assignment result value
    return { ctx, operations := #[], assignment }
  | @CreateDecl.applyNative _ _ _ _ inputBundle outputBundle inputs rewrite outputs =>
    let values ← MetadataTuple.resolve (self := inputBundle) assignment inputs
    let outputValues ← rewrite values
    rlet! assignment ← MetadataTuple.bind (self := outputBundle) assignment outputs outputValues
    return { ctx, operations := #[], assignment }

/--
Execute creation declarations in program order, returning newly created operations as well as the
updated assignment.
-/
@[expose]
def CreateProg.runDecls (decls : List (CreateDecl OpInfo)) (ctx : WfIRContext OpInfo)
    (assignment : Assignment OpInfo) (hassignment : assignment.InBounds ctx.raw) :
    Option (CreationResult ctx) :=
  match decls with
  | [] => some { ctx, operations := #[], assignment }
  | decl :: decls => do
    let first ← decl.run assignment ctx hassignment
    let rest ← CreateProg.runDecls decls first.ctx first.assignment first.assignmentIn
    return {
      ctx := rest.ctx, operations := first.operations ++ rest.operations,
      assignment := rest.assignment,
      preserves := fun ptr hptr => rest.preserves ptr (first.preserves ptr hptr),
      operationsIn := by
        intro op hmem
        rcases Array.mem_append.mp hmem with hfirst | hrest
        · have h := rest.preserves (.operation op) (by simpa using first.operationsIn op hfirst)
          simpa using h
        · exact rest.operationsIn op hrest,
      assignmentIn := rest.assignmentIn }

/--
Execute a Puddle creation program. Operations that are created in the process are left uninserted.
-/
@[expose]
def CreateProg.run (prog : CreateProg OpInfo α) (assignment : Assignment OpInfo)
    (ctx : WfIRContext OpInfo) (hassignment : assignment.InBounds ctx.raw) :
    Option (CreationResult ctx) :=
  CreateProg.runDecls prog.decls ctx assignment hassignment

/-- Interpret a Puddle pattern.

Matcher rejection returns a nonfatal no-match result. After matching succeeds, any failure
is a fatal rewrite error. -/
@[expose, specialize rule]
def Pattern.interpret (rule : Pattern OpInfo) : LocalRewritePattern OpInfo :=
  fun ctx root hop => do
    match hmatch : rule.matcher.run ctx root hop with
    | none => return { ctx, replacements := none }
    | some assignment =>
      have hassignment := MatchProg.run_inBounds hop hmatch
      let created ← rule.creation.run assignment ctx hassignment
      rlet! newValues ← created.assignment.getValues rule.replacement.values
      return {
        ctx := created.ctx, replacements := some (created.operations, newValues),
        preserves := created.preserves, operationsIn := by grind [created.operationsIn],
        valuesIn := by grind [created.assignmentIn] }

/--
A compiled Puddle pattern stored as data rather than exposed directly as a function-valued
definition. Closed values of this type can be initialized once and their rewrite closure reused
for every operation visited by a rewrite driver.
-/
structure CompiledPattern (OpInfo : Type) [HasOpInfo OpInfo] where
  /-- The reusable pattern-rewriter entry point. -/
  run : RewritePattern OpInfo

/--
Compile a Puddle rule into a reusable rewrite-pattern value.
This function is more efficient than `Pattern.interpret` because it allows the Lean compiler to
initialize things only once, rather than reinitializing them for each application of the pattern.
-/
@[expose, specialize rule]
def Pattern.compile (rule : Pattern OpInfo) : CompiledPattern OpInfo :=
  ⟨RewritePattern.fromLocalRewrite (Pattern.interpret rule)⟩

end

end Veir.Puddle
