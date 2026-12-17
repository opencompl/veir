import Veir.Interpreter.CTreeInterpreter

/-!
The interpreter's `Code` programs denote the CTrees written out here. Each proof is the `code_den`
tactic: it pushes `Code.den` through every construct, and splits a `match` that `den` cannot pass
on both sides of the goal.
-/

open CTree Veir Veir.CTree

namespace CTreeCodeTest

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E]

/-- `interpretFunction` runs the function's single region on an empty variable state. -/
example (interpOpCode : OpCodeInterpreter E) (op : OperationPtr)
    (values : Array RuntimeValue) (mem : MemoryState) {ctx : WfIRContext OpCode}
    (opIn : op.InBounds ctx.raw) :
    Veir.CTree.interpretFunction interpOpCode op values mem opIn = (do
      let some funcOp := FunctionOp.of? op ctx.raw | Veir.fail
      if h : op.getNumRegions ctx.raw ≠ 1 then
        Veir.fail
      else
        let (state, results) ← Veir.CTree.interpretRegion interpOpCode funcOp.getFunctionBody
          values ⟨.empty ctx, mem⟩
        return (state.memory, results) : CTree E FreezeC _) := by
  unfold Veir.CTree.interpretFunction Exec.interpretFunction Veir.CTree.interpretRegion
  code_den

/-- `interpretCFG.iter` interprets one block entry or operation, and says where to go next. -/
example (interpOpCode : OpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (location : interpretCFG.StateLocation ctx) (state : InterpreterState ctx) :
    Veir.CTree.interpretCFG.iter interpOpCode location state = (do
      match location with
      | .inl (⟨block, blockInBounds⟩, values) =>
        if values.size != block.getNumArguments ctx.raw then
          return ← Veir.fail
        let some variables := state.variables.setArgumentValues? block values | Veir.fail
        rlet some firstOp := block.getFirstOp ctx.raw | Veir.fail
        return .inl (.inr ⟨firstOp, by grind⟩, ⟨variables, state.memory⟩)
      | .inr ⟨op, opInBounds⟩ =>
        let (state, action) ← Veir.CTree.interpretOp interpOpCode op state opInBounds
        match action with
        | some (.return results) => return .inr (state, results)
        | some (.branch args dest) =>
          if h : dest.InBounds ctx.raw then
            return .inl (.inl (⟨dest, h⟩, args), state)
          else
            Veir.fail
        | none =>
          rlet some nextOp := op.getNextOp ctx.raw | Veir.fail
          return .inl (.inr ⟨nextOp, by grind⟩, state) : RegionTree E ctx _ _) := by
  unfold Veir.CTree.interpretCFG.iter Exec.interpretCFG.iter Veir.CTree.interpretOp
  rcases location with ⟨⟨block, hb⟩, values⟩ | ⟨op, hop⟩
  · rcases hf : block.getFirstOp ctx.raw hb with _ | firstOp <;>
      rcases hv : state.variables.setArgumentValues? block values hb with _ | variables <;>
      code_den
  · simp only [code_den]
    congr 1
    funext x
    rcases x with ⟨st, action⟩
    rcases action with _ | (res | ⟨args, dest⟩) <;> code_den

end CTreeCodeTest
