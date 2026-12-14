module

public import Veir.Passes.LLVMToGMIR.Validity
public import Veir.Passes.LLVMToGMIR.BranchPass
public import Veir.Passes.Pipeline.Soundness
import Veir.Passes.LLVMToGMIR.Simp
import all Veir.Passes.LLVMToGMIR
import all Veir.Passes.LLVMToGMIR.Validity

/-! # Soundness of the `llvm-to-gmir` pass -/

public section
namespace Veir.LLVMToGMIR.CTreeProofs

open Puddle.CTree

set_option maxRecDepth 10000 in
/-- Every pattern the pass applies is valid. -/
theorem llvmToGMIRPatternList_valid :
    ∀ rule ∈ llvmToGMIRPatternList, Pattern.Valid rule := by
  simp [llvmToGMIRPatternList, llvm_to_gmir_valid]

/-- The greedy combination of the patterns is pointwise valid. -/
theorem llvmToGMIRPatterns_pointwise :
    RewritePattern.PointwiseValid (RewritePattern.GreedyRewritePattern
      (llvmToGMIRPatternList.map fun rule => rule.compile.run).toArray) :=
  RewritePattern.PointwiseValid.greedy fun pattern member => by
    obtain ⟨rule, ruleMember, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp member)
    exact RewritePattern.PointwiseValid.compile (llvmToGMIRPatternList_valid rule ruleMember)

/-- The `llvm-to-gmir` pass refines the module and leaves it verified.

TODO: prove. The branch step has its own theorem
(`LLVMToGMIRBranches.run_strict_isModuleRefinedByCTree`) and the Puddle patterns are pointwise
valid (`llvmToGMIRPatterns_pointwise`), composed by the checked drivers
(`applyToFunctionsChecked_moduleRoot`, `applyInContextChecked_moduleRoot`). The steps main adds
have no refinement proof: `convertLLVMSwitches`, `convertLLVMOverflowIntrinsics`,
`splitAggregates`, the local rewrite `normalizeGEPIndices` and `eliminateDeadOp`. -/
theorem LLVMToGMIRPass.run_sound : LLVMToGMIRPass.run.Sound := by
  sorry

/-- The pass with its IO returns what `LLVMToGMIRPass.run` does. -/
theorem LLVMToGMIRPass.impl_eq_run (ctx : WfIRContext OpCode) (op : OperationPtr)
    (opIn : op.InBounds ctx.raw) :
    LLVMToGMIRPass.impl ctx op opIn = ExceptT.mk (pure (LLVMToGMIRPass.run ctx op)) := by
  rw [LLVMToGMIRPass.impl]

end Veir.LLVMToGMIR.CTreeProofs
end
