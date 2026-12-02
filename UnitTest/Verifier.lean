import Veir.Verifier

open Veir

/--
Build a well-formed IR context with one deliberately invalid CFG edge. The
source and target blocks belong to distinct regions, which cannot be expressed
through the MLIR parser because block references are region-scoped.

The resulting IR has this shape (the dashed arrow is the invalid successor):

```text
module
└─ moduleRegion
   └─ moduleBlock
      ├─ test.test op
      │  └─ sourceRegion
      │     └─ sourceBlock
      │        └─ cf.br ─ ─ ─ ┐
      └─ test.test op         │
         └─ targetRegion      │ invalid cross-region edge
            └─ targetBlock ◀─ ┘
```
-/
private def contextWithCrossRegionSuccessor :
    Except String ((ctx : WfIRContext OpCode) × {op : OperationPtr // op.InBounds ctx.raw}) := do
  rlet some (ctx, moduleOp) := WfIRContext.create OpCode | throw "cannot create module"
  have hmodule : moduleOp.InBounds ctx.raw := by grind
  rlet some moduleRegion := (moduleOp.getRegions ctx.raw)[0]? | throw "missing module region"
  have hregion : (moduleRegion : RegionPtr).InBounds ctx.raw := by
    grind [OperationPtr.getRegions.mem_iff_exists_index, Array.mem_of_getElem?]
  rlet some moduleBlock := moduleRegion.getFirstBlock ctx.raw | throw "missing module block"
  have hblock : (moduleBlock : BlockPtr).InBounds ctx.raw := by grind
  rlet some (ctx, sourceRegion) := WfRewriter.createRegion ctx | throw "cannot create source region"
  rlet some (ctx, sourceBlock) := WfRewriter.createBlock ctx #[] (some (.atEnd sourceRegion)) (by grind)
    | throw "cannot create source block"
  have hsource : (sourceBlock : BlockPtr).InBounds ctx.raw := by grind
  rlet some (ctx, targetRegion) := WfRewriter.createRegion ctx | throw "cannot create target region"
  rlet some (ctx, targetBlock) := WfRewriter.createBlock ctx #[] (some (.atEnd targetRegion)) (by grind)
    | throw "cannot create target block"
  have htarget : (targetBlock : BlockPtr).InBounds ctx.raw := by grind
  have hsourceNow : sourceBlock.InBounds ctx.raw := by
    have hSource := (GenericPtr.iff_block sourceBlock).mpr hsource
    apply (GenericPtr.iff_block sourceBlock).mp
    grind only [WfRewriter.createBlock_inBounds_mono, WfRewriter.createRegion_inBounds_mono]
  have htargetRegionNow : targetRegion.InBounds ctx.raw := by grind
  have hmoduleNow : moduleBlock.InBounds ctx.raw := by
    have hm := (GenericPtr.iff_block moduleBlock).mpr hblock
    apply (GenericPtr.iff_block moduleBlock).mp
    grind only [WfRewriter.createBlock_inBounds_mono, WfRewriter.createRegion_inBounds_mono]
  rlet some (ctx, _) := WfRewriter.createOp ctx Test.test #[] #[] #[] #[sourceRegion] ()
      (some (.atEnd moduleBlock)) (hregions := by grind (ematch := 10)) (hins := by grind (ematch := 10))
    | throw "cannot create source operation"
  have hmoduleAfter : moduleBlock.InBounds ctx.raw := by
    have hm := (GenericPtr.iff_block moduleBlock).mpr hmoduleNow
    apply (GenericPtr.iff_block moduleBlock).mp
    grind only [WfRewriter.createOp_inBounds_mono]
  have htargetRegionAfter : targetRegion.InBounds ctx.raw := by
    have ht := (GenericPtr.iff_region targetRegion).mpr htargetRegionNow
    apply (GenericPtr.iff_region targetRegion).mp
    grind only [WfRewriter.createOp_inBounds_mono]
  rlet some (ctx, _) := WfRewriter.createOp ctx Test.test #[] #[] #[] #[targetRegion] ()
      (some (.atEnd moduleBlock))
      (hregions := by
        intro reg hmem
        simp only [Array.mem_singleton] at hmem
        subst reg
        exact htargetRegionAfter)
      (hins := by grind (ematch := 10))
    | throw "cannot create target operation"
  have hsourceFinal : sourceBlock.InBounds ctx.raw := by
    have hs := (GenericPtr.iff_block sourceBlock).mpr hsourceNow
    apply (GenericPtr.iff_block sourceBlock).mp
    grind only [WfRewriter.createOp_inBounds_mono]
  have htargetFinal : targetBlock.InBounds ctx.raw := by
    have ht := (GenericPtr.iff_block targetBlock).mpr htarget
    apply (GenericPtr.iff_block targetBlock).mp
    grind only [WfRewriter.createOp_inBounds_mono]
  rlet some (ctx, _) := WfRewriter.createOp ctx Cf.br #[] #[] #[targetBlock] #[] ()
      (some (.atEnd sourceBlock)) (hblockOperands := by
        intro operand hoperand
        simp only [Array.mem_singleton] at hoperand
        subst operand
        exact htargetFinal)
      (hins := by simpa using hsourceFinal)
    | throw "cannot create branch"
  have hmoduleNow : moduleOp.InBounds ctx.raw := by
    have hRoot := (GenericPtr.iff_operation moduleOp).mpr hmodule
    apply (GenericPtr.iff_operation moduleOp).mp
    grind only [WfRewriter.createOp_inBounds_mono, WfRewriter.createBlock_inBounds_mono,
      WfRewriter.createRegion_inBounds_mono]
  return ⟨ctx, moduleOp, hmoduleNow⟩

private def verifyCrossRegionSuccessor : Except String Unit := do
  let created ← contextWithCrossRegionSuccessor
  created.1.verify created.2.val created.2.property

#guard verifyCrossRegionSuccessor =
  .error "Block successors must belong to the same region as their predecessor"

private def verifyConstant (opType : OpCode) (props : propertiesOf opType)
    (type : IntegerType) : Except String Unit := do
  rlet some (ctx, op) := WfRewriter.createOp (default : WfIRContext OpCode) opType #[type] #[] #[] #[] props none
    | throw "cannot create constant"
  ctx.verify op (by grind)

/--
Construct attributes directly: the parser normalizes or rejects these spellings
before verification. Each dialect must reject noncanonical values and accept
the normalized boundary values.
-/
private def testConstantNormalization : Bool := Id.run do
  for (width, value, valid) in ([
      (1, -1, false), (1, 2, false), (8, 128, false),
      (8, -129, false), (8, 256, false),
      (1, 0, true), (1, 1, true), (8, -128, true), (8, 127, true)
    ] : List (Nat × Int × Bool)) do
    let attr := IntegerAttr.mk value (IntegerType.signless width)
    let checks := #[
      ("arith.constant", verifyConstant (.arith .constant) (.int attr) attr.type),
      ("llvm.mlir.constant", verifyConstant (.llvm .mlir__constant) ⟨.integer attr⟩ attr.type),
      ("hw.constant", verifyConstant (.hw .constant) ⟨attr⟩ attr.type)
    ]
    for (name, result) in checks do
      let expected : Except String Unit := if valid then .ok ()
        else .error s!"{name}: value {value} is not normalized for i{width}"
      if result ≠ expected then return false
  return true

#guard testConstantNormalization
