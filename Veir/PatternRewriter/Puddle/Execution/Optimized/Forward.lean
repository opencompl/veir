module

public import Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Forward
import all Veir.PatternRewriter.Puddle.Execution.Rewrite
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.PatternRewriter.Basic
import all Veir.IR.Basic
import all Veir.PatternRewriter.Puddle.Execution.Optimized.Creation

namespace Veir.Puddle.Scoped.Optimized.Forward

open Many Execution

public structure Plan where
  private index : Many.Index

public def Plan.size (p : Plan) := p.index.size
public def Plan.applyInContext (p : Plan) (ctx : WfIRContext OpCode) (op : OperationPtr) :=
  p.index.applyInContext ctx op

private inductive Mode where
  | general (precompile : Bool)
  | fused

private def reuse (r : Recipe) (src : Source) (follow : Option Follow)
    (tests : Array Step) : Residual :=
  ⟨direct r src follow tests, Single.replace, by
    intro x rw o
    simp [Single.replace, Executable.applyHit, direct, guard] <;> rfl, none⟩

private def prepare (mode : Mode) (p : PatternDef) : Row :=
  let r := recipe p.rule
  let plan := r.prefix
  let instructions := optimize plan.steps.toList 1
  let exec := match directData? r plan instructions, mode with
    | some (result, follow, tests), .fused => reuse r result follow tests
    | some (result, follow, tests), .general _ => .general (direct r result follow tests)
    | none, .fused => Optimized.Creation.fused r plan instructions
    | none, .general b => .general (Optimized.Creation.executable r plan instructions b)
  ⟨exec, Many.collect instructions #[some ([], r.inputs.size)]⟩

public def compile (ps : List PatternDef) : Plan :=
  ⟨Many.index {strategy := .explicit} (ps.map (prepare (.general false)))⟩

end Veir.Puddle.Scoped.Optimized.Forward
