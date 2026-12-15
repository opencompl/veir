module

public import Veir.Interpreter.Basic

public section

namespace Veir

attribute [local grind norm ←] List.eq_toArray_iff

/-- `llvm.br` succeeds exactly when it has one successor, which it branches to with its operands. -/
theorem interpretOp'_llvm_br_eq_ok_iff :
    interpretOp' (.llvm .br) properties resultTypes operands successors mem layout =
        .ok (results, mem', action) ↔
      ∃ dest, successors = #[dest] ∧ results = #[] ∧ mem' = mem ∧
        action = some (.branch operands dest) := by
  grind [interpretOp', Llvm.interpretOp']

/--
  `llvm.cond_br` succeeds exactly when it has two successors, a condition that is
  not poison and a count of the operands of its first successor. It then branches
  to the first successor with those operands when the condition is set, and to
  the second with the rest otherwise.
-/
theorem interpretOp'_llvm_cond_br_eq_ok_iff :
    interpretOp' (.llvm .cond_br) properties resultTypes operands successors mem layout =
        .ok (results, mem', action) ↔
      ∃ destTrue destFalse cond n, successors = #[destTrue, destFalse] ∧
        operands[0]? = some (.int 1 (.val cond)) ∧
        properties.operandSegmentSizes.values[1]? = some n ∧
        results = #[] ∧ mem' = mem ∧
        action = some (if cond = 1#1 then .branch (operands.extract 1 (n.toNat + 1)) destTrue
          else .branch (operands.extract (n.toNat + 1) operands.size) destFalse) := by
  simp only [interpretOp', Llvm.interpretOp']
  grind

/-- `llvm.load` from a defined address checks its alignment, then reads the memory. -/
theorem Llvm.interpretOp'_load_val (props : propertiesOf .load) (type : TypeAttr)
    (p : Data.Pointer) (successors : Array BlockPtr) (mem : MemoryState) (layout : DataLayout) :
    Llvm.interpretOp' .load props #[type] #[.addr (.val p)] successors mem layout = (do
      p.checkAlignment (Llvm.accessAlignment layout props.alignment type.val)
      let v ← mem.llvmLoad p type
      return (#[v], mem, none)) := by
  rfl

/-- `llvm.load` from a poison address is undefined behavior. -/
theorem Llvm.interpretOp'_load_poison (props : propertiesOf .load) (type : TypeAttr)
    (successors : Array BlockPtr) (mem : MemoryState) (layout : DataLayout) :
    Llvm.interpretOp' .load props #[type] #[.addr .poison] successors mem layout = .ub none := by
  rfl

/--
  `llvm.load` succeeds exactly when its address is defined and aligned, and the memory holds a
  value of the loaded type there. It returns that value and leaves the memory unchanged.
-/
theorem Llvm.interpretOp'_load_eq_ok_iff {props : propertiesOf .load}
    {type : TypeAttr} {a : Data.LLVM.Ptr} {successors : Array BlockPtr} {mem : MemoryState}
    {layout : DataLayout} {r : Array RuntimeValue × MemoryState × Option ControlFlowAction} :
    Llvm.interpretOp' .load props #[type] #[.addr a] successors mem layout = .ok r ↔
      ∃ p v, a = .val p ∧
        p.checkAlignment (Llvm.accessAlignment layout props.alignment type.val) = .ok () ∧
        mem.llvmLoad p type = .ok v ∧ r = (#[v], mem, none) := by
  cases a
  case poison => simp [Llvm.interpretOp'_load_poison]
  case val p =>
    rw [Llvm.interpretOp'_load_val]
    grind

end Veir
