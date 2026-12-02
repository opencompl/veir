module

public import Veir.PatternRewriter.Puddle.Definitions

/-!
# Puddle Builders

This file contains author-facing builders for constructing declarative Puddle rewrite patterns
without having to manually manage handles for matched IR elements. The builders are based on a state
monad that automatically allocates handles, allowing the use of do-notations for authoring
match programs. In particular, the programs are built in the reverse order of the final match
program, so the root operation is declared last, and the leaves are declared first.
-/

namespace Veir.Puddle

public section

variable {OpInfo : Type} [HasOpInfo OpInfo]

/-!
## Matcher builder

`MatchProg.Builder` provides a monadic interface for authoring the matching phase of a Puddle
pattern. Each builder operation adds one constraint and returns fresh handles for later constraints
or for export to the following phases. Although the source reads from leaves to root, declarations
are prepended so the finished program can be interpreted from root to leaves, with native guards
deferred at the end.
-/

/-- Internal accumulator used by `MatchProg.Builder`. -/
structure MatchProg.BuilderState where
  /-- The next free identifier for a handle. -/
  nextId : Nat := 0
  /-- Structural declarations in reverse authoring order. -/
  decls : List (MatchDecl OpCode) := []
  /-- Native guards and contextual inspections in reverse authoring order,
  executed after structural declarations. -/
  guardDecls : List (MatchDecl OpCode) := []
  /-- The most recently designated root. -/
  root? : Option (Handle OpCode .op) := none
  /-- Number of root designations, used to reject missing or duplicate roots structurally. -/
  numRoots : Nat := 0

/--
A stateful builder for a match program that exports a value of type `α`.
The exported value should consist of handles needed by the creation or replacement phase.
-/
structure MatchProg.Builder (α : Type) where
  /--
  Run the builder from an explicit internal state. Should not be used directly, use
  `MatchProg.build` instead.
  -/
  run : MatchProg.BuilderState → α × MatchProg.BuilderState

/--
The handles allocated for a matched operation. It contains the operation handle, an array of
handles for its SSA results, and a handle for its concrete properties.
-/
structure OpHandle (opCode : OpCode) (numResults : Nat := 1) where
  /-- The operation handle. -/
  op : Handle OpCode .op
  /-- The handles for each return value. -/
  res : Array (Handle OpCode .value)
  /-- The matched operation's concrete properties. -/
  properties : Handle OpCode (.prop opCode)
  /-- The result arity fixed by the matching declaration. -/
  resSize : res.size = numResults

attribute [simp, grind =] OpHandle.resSize

/-- Handles exported by a matched root without exposing the root's SSA results. -/
structure RootHandle (opCode : OpCode) where
  /-- The root operation handle. -/
  op : Handle OpCode .op
  /-- The matched root's concrete properties. -/
  properties : Handle OpCode (.prop opCode)

/-- Monadic support for building match patterns. -/
@[inline]
instance MatchProg.instMonadBuilder : Monad MatchProg.Builder where
  pure value := ⟨fun state => (value, state)⟩
  bind action next := ⟨fun state =>
    let (value, state) := action.run state
    (next value).run state⟩

/--
Match a type with a given constraint.
For ease of use, the constraint can just be expressed as a predicate on a specific type attribute,
which can be `Attribute` if needed.
-/
@[expose, inline]
def MatchProg.type (Attr : Type) [IsTypeAttr Attr] (matcher : Attr → Bool := fun _ => true) :
    MatchProg.Builder (Handle OpCode .type) :=
  ⟨fun state =>
    let result := Handle.mk (OpInfo := OpCode) state.nextId
    let matcher := fun (attr : TypeAttr) => ((attr.cast? Attr).map matcher).getD false
    (result, { state with
      nextId := state.nextId + 1
      decls := .type matcher result :: state.decls
    })⟩

/--
Match a value with a given type. This should be used to match values where their kind
(i.e. whether they are block arguments or operation results) do not matter.
-/
@[expose, inline]
def MatchProg.value (type : Handle OpCode .type) : MatchProg.Builder (Handle OpCode .value) :=
  ⟨fun state =>
    let result := Handle.mk (OpInfo := OpCode) state.nextId
    (result, { state with
      nextId := state.nextId + 1
      decls := .value type result :: state.decls
    })⟩

/--
Match a non-root operation given its opcode, operands, result types, and properties. The operation
is assumed to have no block arguments or regions, but can have any attribute dictionary. Returns a
bundle containing the operation, its SSA results, and its concrete properties.
-/
@[expose, inline]
def MatchProg.operation (opCode : OpCode) (operands : Array (Handle OpCode .value))
    (resultTypes : Array (Handle OpCode .type))
    (property : PropertyMatcher opCode := fun _ => true) :
    MatchProg.Builder (OpHandle opCode resultTypes.size) :=
  ⟨fun state =>
    let op := Handle.mk (OpInfo := OpCode) state.nextId
    let res := (Array.range resultTypes.size).map fun index =>
      Handle.mk (OpInfo := OpCode) (state.nextId + index + 1)
    let properties := Handle.mk (OpInfo := OpCode) (state.nextId + resultTypes.size + 1)
    have hresults : res.size = resultTypes.size := by grind
    (⟨op, res, properties, hresults⟩, { state with
      nextId := state.nextId + resultTypes.size + 2
      decls := .operation opCode operands resultTypes property properties op res hresults ::
        state.decls
    })⟩

/--
Match with a predicate over matched type/property metadata. Returns `true` if the match was
successful, and `false` otherwise.
-/
@[expose, inline]
protected def MatchProg.matchNative {Inputs : Type} [IsMetadataTuple OpCode Inputs]
    (inputs : Inputs) (predicate : MetadataValues OpCode Inputs → Bool) :
    MatchProg.Builder Unit :=
  ⟨fun state =>
    ((), {
      state with
      guardDecls := .applyNative inputs predicate :: state.guardDecls
    })⟩

/--
Match a root operation given its opcode, operands, result types, and properties. This should be the
last structural declaration in a Puddle match (besides guards), and should be called exactly once.
At runtime, this is the entry point of the matcher. It returns a handle for accessing its concrete
properties, but in particular does not return handles for its results or the operation itself, since
those are accessible from the root through already-bound handles.
-/
@[expose, inline]
def MatchProg.root (opCode : OpCode) (operands : Array (Handle OpCode .value))
    (resultTypes : Array (Handle OpCode .type))
    (property : PropertyMatcher opCode := fun _ => true) :
    MatchProg.Builder (RootHandle opCode) :=
  ⟨fun state =>
    let op := Handle.mk (OpInfo := OpCode) state.nextId
    let results := (Array.range resultTypes.size).map fun index =>
      Handle.mk (OpInfo := OpCode) (state.nextId + index + 1)
    let properties := Handle.mk (OpInfo := OpCode) (state.nextId + resultTypes.size + 1)
    have hresults : results.size = resultTypes.size := by grind
    (⟨op, properties⟩, { state with
      nextId := state.nextId + resultTypes.size + 2
      root? := some op
      decls :=
        .operation opCode operands resultTypes property properties op results hresults ::
          state.decls
      numRoots := state.numRoots + 1
    })⟩

/-- Build a match program, panicking unless exactly one call to `MatchProg.root` was made. -/
@[expose, inline]
def MatchProg.build (builder : MatchProg.Builder α) : MatchProg OpCode α :=
  let (exports, state) := builder.run {}
  let rootHandle :=
    match state.numRoots, state.root? with
    | 1, some root => root
    | _, _ => panic! "MatchProg.build requires exactly one call to MatchProg.root"
  {
    rootHandle
    decls := state.decls ++ state.guardDecls.reverse
    numHandles := state.nextId
    exports
  }

/-!
## Creation builder

`CreateProg.Builder` provides `do` notation for the creation phase. Each call to
`CreateProg` builder functions appends a logical step and returns fresh handles that later steps may
consume.
-/

namespace MetadataTuple.Atom

/-- Allocate the handle denoted by a metadata atom. -/
@[expose]
def fresh {Handle : Type} : MetadataTuple.Atom OpCode Handle → Nat → Handle × Nat
| .type, nextId => (⟨nextId⟩, nextId + 1)
| .property _, nextId => (⟨nextId⟩, nextId + 1)

end MetadataTuple.Atom

namespace MetadataTuple.Shape

/-- Allocate every handle in a metadata-tuple shape. -/
@[expose]
def fresh : (shape : MetadataTuple.Shape OpCode Handles) → Nat → Handles × Nat
| .unit, nextId => ((), nextId)
| .atom metadataAtom, nextId => metadataAtom.fresh nextId
| .cons head tail, nextId =>
    let (headHandle, nextId) := head.fresh nextId
    let (tailHandles, nextId) := tail.fresh nextId
    ((headHandle, tailHandles), nextId)

end MetadataTuple.Shape

namespace MetadataTuple

/-- Allocate all handles in a metadata tuple. -/
@[expose]
def fresh {Handles : Type} [self : IsMetadataTuple OpCode Handles] (nextId : Nat) : Handles × Nat :=
  self.shape.fresh nextId

end MetadataTuple

/-- Inspect a matched operation without changing the IR, optionally rejecting the match.
Derived metadata is bound during matching and can be consumed by later guards or creation. -/
@[expose, inline]
def MatchProg.inspectOperation {Outputs : Type} [IsMetadataTuple OpCode Outputs]
    (operation : Handle OpCode .op)
    (inspect : (ctx : WfIRContext OpCode) → (operation : OperationPtr) →
      operation.InBounds ctx.raw → Option (MetadataValues OpCode Outputs)) :
    MatchProg.Builder Outputs :=
  ⟨fun state =>
    let (outputs, nextId) := MetadataTuple.fresh (Handles := Outputs) state.nextId
    (outputs, { state with
      nextId
      guardDecls := .inspectOperation operation inspect outputs :: state.guardDecls
    })⟩

/-- The operation and SSA-result handles introduced by a creation declaration. -/
structure CreatedOpHandle (numResults : Nat := 1) where
  /-- The newly-created operation. -/
  op : Handle OpCode .op
  /-- Its result values, in result order. -/
  res : Array (Handle OpCode .value)
  /-- The result arity fixed by the creation declaration. -/
  resSize : res.size = numResults

attribute [simp, grind =] CreatedOpHandle.resSize

/-- Coerce an operation-and-results bundle to its operation handle. -/
instance {n : Nat} : CoeOut (CreatedOpHandle n) (Handle OpCode .op) where
  coe := fun handle => handle.op

/-- Internal accumulator used by `CreateProg.Builder`. -/
structure CreateProg.BuilderState where
  /-- The next free pattern-wide handle identifier. -/
  nextId : Nat := 0
  /-- Declarations in reverse construction order. -/
  decls : List (CreateDecl OpCode) := []

/-- A stateful builder for an ordered creation program that exports a value of type `α`. -/
structure CreateProg.Builder (α : Type) where
  /-- Run the builder from an explicit internal state. -/
  run : CreateProg.BuilderState → α × CreateProg.BuilderState

/-- Monadic support for composing creation declarations in program order. -/
@[inline]
instance CreateProg.instMonadBuilder : Monad CreateProg.Builder where
  pure value := ⟨fun state => (value, state)⟩
  bind action next := ⟨fun state =>
    let (value, state) := action.run state
    (next value).run state⟩

/--
Append a concrete type to the creation program and return the handle bound to it.
-/
@[expose, inline]
def CreateProg.type {Attr : Type} [IsTypeAttr Attr] (value : Attr) :
    CreateProg.Builder (Handle OpCode .type) :=
  ⟨fun state =>
    let result := Handle.mk (OpInfo := OpCode) state.nextId
    (result, {
      nextId := state.nextId + 1
      decls := .type (value : TypeAttr) result :: state.decls
    })⟩

/--
Append a concrete property record to the creation program and return the handle bound to it.
-/
@[expose, inline]
def CreateProg.property (opCode : OpCode) (value : propertiesOf opCode) :
    CreateProg.Builder (Handle OpCode (.prop opCode)) :=
  ⟨fun state =>
    let result := Handle.mk (OpInfo := OpCode) state.nextId
    (result, {
      nextId := state.nextId + 1
      decls := .property opCode value result :: state.decls
    })⟩

/-- Either raw properties, or a properties handle -/
abbrev PropertiesOrHandle opCode := propertiesOf opCode ⊕ Handle OpCode (.prop opCode)

instance : Coe (propertiesOf op) (PropertiesOrHandle op) where
  coe := .inl

instance : Coe (Handle OpCode (.prop op)) (PropertiesOrHandle op) where
  coe := .inr

/-- Append an operation to the creation program and return handles for it and its results. -/
@[expose, inline]
def CreateProg.operation (opCode : OpCode) (operands : Array (Handle OpCode .value))
    (resultTypes : Array (Handle OpCode .type))
    (properties : PropertiesOrHandle opCode := .inl default) :
    CreateProg.Builder (CreatedOpHandle resultTypes.size) :=
  ⟨fun state =>
    let (properties, state) := match properties with
    | .inl properties => (CreateProg.property opCode properties).run state
    | .inr properties => (properties, state)
    let op := Handle.mk (OpInfo := OpCode) state.nextId
    let res := (Array.range resultTypes.size).map fun index =>
      Handle.mk (OpInfo := OpCode) (state.nextId + index + 1)
    (⟨op, res, by simp [res]⟩, {
      nextId := state.nextId + resultTypes.size + 1
      decls :=
        .operation opCode operands resultTypes properties op res :: state.decls
    })⟩

/--
Apply an inline native metadata function to a tuple of type/property handles.

Both `Inputs` and `Outputs` are tuple of type and property handles, and `rewrite` is a function that
takes the values of those handles and returns a new tuple of type/property values. Returning `none`
from `rewrite` rejects creation and invalidates the entire IR.
-/
@[expose, inline]
def CreateProg.applyNative {Inputs Outputs : Type}
    [IsMetadataTuple OpCode Inputs] [IsMetadataTuple OpCode Outputs]
    (inputs : Inputs)
    (rewrite : MetadataValues OpCode Inputs → Option (MetadataValues OpCode Outputs)) :
    CreateProg.Builder Outputs :=
  ⟨fun state =>
    let (outputs, nextId) := MetadataTuple.fresh (Handles := Outputs) state.nextId
    (outputs, {
      nextId
      decls := .applyNative inputs rewrite outputs :: state.decls
    })⟩

/-- Build a creation program using the matcher's exports and continuing its handle numbering. -/
@[expose, inline]
def CreateProg.build (matcher : MatchProg OpCode α)
    (builder : α → CreateProg.Builder β) : CreateProg OpCode β :=
  let (exports, state) := (builder matcher.exports).run { nextId := matcher.numHandles }
  ⟨state.decls.reverse, state.nextId, exports⟩

/-- Build a creation program with no declarations, forwarding `matcher.exports` unchanged. -/
@[expose, inline]
def CreateProg.empty (matcher : MatchProg OpCode α) : CreateProg OpCode α :=
  CreateProg.build matcher pure

/-! ## Replacement and pattern builders -/

/-- Allow passing a single value handle directly as a replacement. -/
instance : Coe (Handle OpInfo .value) (Replacement OpInfo) where
  coe := fun value => ⟨#[value]⟩

/-- Allow passing an array of value handles directly as a replacement. -/
instance : Coe (Array (Handle OpInfo .value)) (Replacement OpInfo) where
  coe := Replacement.mk

/-- Allow replacing the root with all results of a newly-created operation. -/
instance {n : Nat} : CoeOut (CreatedOpHandle n) (Replacement OpCode) where
  coe := fun operation => ⟨operation.res⟩

/--
Build a puddle pattern by composing its three phases.

`matcherBuilder` is executed first. Its exported `α` is passed to `creationBuilder`, whose exported
`β` is then passed to `replacementBuilder`.
-/
@[expose, inline]
def Pattern.Builder (matcherBuilder : MatchProg.Builder α)
    (creationBuilder : α → CreateProg.Builder β)
    (replacementBuilder : β → Replacement OpCode) : Pattern OpCode :=
  let matcher := MatchProg.build matcherBuilder
  let creation := CreateProg.build matcher creationBuilder
  {
    Exports := α
    matcher := matcher
    CreationExports := β
    creation := creation
    replacement := replacementBuilder creation.exports
  }

end

end Veir.Puddle
