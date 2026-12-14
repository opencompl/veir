module

public import Veir.PatternRewriter.Puddle.ScopedIR
public import Veir.PatternRewriter.Puddle.CTreeValidity

/-!
# Symbolic interpretation of scoped operands

Use the same non-root CTree hypotheses as `CTree.MatchDecl.Models`. The continuation
receives the collected operand types, operand values and exports. This avoids a second
pass over the graph to resolve handles. Keep the root separate so its CTree is compared
directly with the replacement.

`ScopedLowering` proves that `Root.Preserves` is equivalent to semantic preservation
of the lowered pattern for any creation builder realizing the specified replacement.
See `UnitTest.ScopedPuddleIR` for forwarding and single-operation examples.
-/

namespace Veir.Puddle.Scoped.IR

public section

/-- Quantify the results of one successful producer execution together. -/
@[expose, puddle]
def allResults : (ts : List TypeAttr) → ((bundle ts).Values RuntimeValue → Prop) → Prop
  | [], k => k ()
  | _ :: ts, k => ∀ v : RuntimeValue, allResults ts fun vs => k (v, vs)

/-- Give the continuation every possible successful interpretation of the operands.
The two arrays are accumulated in operand order. Nested operations start with fresh arrays. -/
@[expose, puddle]
def Args.Models (env : Γ.Values RuntimeValue) (types : Array TypeAttr) (values : Array RuntimeValue) :
    Args Γ α → (Array TypeAttr → Array RuntimeValue → α.Values RuntimeValue → Prop) → Prop
  | .value ty, k =>
    ∀ x : RuntimeValue, x.Conforms ty → k (types.push ty) (values.push x) x
  | .same (ty := ty) ref, k =>
    let x := ref.eval env
    k (types.push ty) (values.push x) x
  | .producerAt op index args, k =>
    args.Models env #[] #[] fun argTypes args exports =>
      ∀ p, op.accepts p = true →
        IsFromVerifiedOp op.code argTypes op.types.toArray p →
        allResults op.types fun vs =>
          CTree.CanInterpretTo op.code p op.types.toArray args (.ok (flatten op.types vs).toArray) →
          k (types.push op.types[index]) (values.push (select op.types index vs)) (vs, exports)
  | .ret ref, k => k types values (ref.eval env)
  | .bind first body, k =>
    first.Models env types values fun ts vs x => body.Models (x, env) ts vs k

/-- Interpret the replacement on the symbolic exports of this matcher. -/
@[expose]
def Root.Preserves (p : Root α) (target : α.Values RuntimeValue → MemoryState →
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)) : Prop :=
  p.args.Models () #[] #[] fun types values x =>
    ∀ prop, p.op.accepts prop = true →
      IsFromVerifiedOp p.op.code types p.op.types.toArray prop →
      ∀ memory, _root_.CTree.Sim (fun target source => OperationResult.isRefinedBy source target)
        (target x memory)
        (Veir.CTree.interpretOp' p.op.code prop p.op.types.toArray values #[] memory)

/-- The single-result root can be replaced by the value exported by the matcher. -/
@[expose]
def Root.PreservesForward (p : Root (.value ty)) : Prop :=
  p.Preserves fun x memory => pure (#[x], memory, none)

end

end Veir.Puddle.Scoped.IR
