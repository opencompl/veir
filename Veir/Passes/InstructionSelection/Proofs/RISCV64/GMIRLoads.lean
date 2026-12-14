module

import all Veir.Passes.Legalization.RISCV64LegalizerInfoLemmas
import all Veir.Passes.InstructionSelection.Proofs.RISCV64.LoadCTreeLemmas
import all Veir.Dialects.RISCV.Interpreter
import all Veir.Passes.InstructionSelection.Proofs.RISCV64.Common
import all Veir.Interpreter.Memory
import all Veir.Dialects.RISCV.OpInfo
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Passes.Legalization.RISCV64LegalizerInfo
import all Veir.Passes.Legalization.LegalizerInfo

namespace Veir
open Puddle
open _root_.CTree
attribute [local isel]
  Riscv.interpretOpCTree
  OperationResult.isRefinedBy Veir.interpretOp' Veir.CTree.interpretOp' CTree.CanInterpretTo
  Riscv.interpretOp' Llvm.interpretOp' GMIR.interpretOp'
  Builtin.interpretOpCTree Llvm.interpretOpCTree GMIR.interpretOpCTree
attribute [local implicit_reducible] TypeAttr

/- Keep the register casts folded, so that the `isel` lemmas about them apply. -/
attribute [-simp]
  Builtin.interpretUnrealizedConversionCastCTree_reg_int
  Builtin.interpretUnrealizedConversionCastCTree_reg_byte
  Builtin.interpretUnrealizedConversionCastCTree_int_reg
  Builtin.interpretUnrealizedConversionCastCTree_byte_reg
  Builtin.interpretUnrealizedConversionCastCTree_reg_addr
  Builtin.interpretUnrealizedConversionCastCTree_addr_reg

/- Keep the register that a cast introduces a variable, for the proofs to `intro`. -/
attribute [-simp] Data.RISCV.forall_val_eq

theorem intLoad_loadByte (memory : MemoryState) (p : Data.Pointer)
    (bytes : Nat) (value : Data.LLVM.Int (8 * bytes))
    (h : memory.intLoad p (8 * bytes) = .ok value) :
    ∃ b, memory.loadByte p (8 * bytes) = .ok b ∧
      ∀ choice, value ⊒ Data.LLVM.Int.val (b.val ||| (b.poison &&& choice)) := by
  unfold MemoryState.intLoad at h
  split at h
  · contradiction
  cases hb : memory.loadByte p (8 * bytes) <;> simp [hb] at h
  rename_i b
  subst value
  refine ⟨b, rfl, ?_⟩
  by_cases hz : b.poison = 0#(8 * bytes)
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.isRefinedBy]
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.isRefinedBy]


/-- The target memory read and result cast shared by all GMIR load addressing modes. -/
def gmirLoad_target (memory : MemoryState) (address : BitVec 64) (resultType : TypeAttr)
    (bytes : Nat) (ext : LoadExtension) :
    FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction) := do
  let b ← monadLift (memory.loadByte (memory.decode (UInt64.ofBitVec address)) (8 * bytes))
  let choice : FreezeC (.mk (8 * bytes)) ← CTree.choose (FreezeCIn.mk (8 * bytes))
  let bits := loadResolvedBits b choice ext
  let result ← Builtin.interpretUnrealizedConversionCastCTree #[resultType]
    #[RuntimeValue.reg ⟨bits⟩] memory
  pure (#[result.1[0]!], result.2.1, none)

private def loadHighBits {n : Nat} (bits : BitVec 64) : BitVec n :=
  bits.extractLsb' (64 - n) n

theorem gmirLoad_integer_sim (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (props : MachineMemOperand) (bytes : Nat)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)
    (hsize : props.size.toNat = 8 * bytes) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) => source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of IntegerType ⟨64,sign⟩) bytes ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of IntegerType ⟨64,sign⟩]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  rcases props with ⟨size,alignment,volatile_,nontemporal,invariant⟩
  have hs : size = BitVec.ofNat 64 (8 * bytes) := by
    apply BitVec.eq_of_toNat_eq
    rcases hbytes with rfl | rfl | rfl | rfl <;> simpa using hsize
  subst size
  rcases hbytes with rfl | rfl | rfl | rfl
  all_goals
    simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
    cases ha : p.checkAlignment alignment.toNat <;>
      simp [monadLift, MonadLift.monadLift, Bind.bind, isel, ←Attribute.integerType_eq_of]
    cases hl : memory.intLoad p _ <;>
      simp [isel]
    rename_i value
    obtain ⟨b,hload,href⟩ := (by
      first
      | exact intLoad_loadByte memory p 1 value hl
      | exact intLoad_loadByte memory p 2 value hl
      | exact intLoad_loadByte memory p 4 value hl
      | exact intLoad_loadByte memory p 8 value hl)
    simp [gmirLoad_target, MemoryState.decode, hload, isel,
      ←Attribute.integerType_eq_of, Builtin.interpretUnrealizedConversionCastCTree,
      Bind.bind, CTree.choose_def, CTree.tau_def]
    intro choice
    have href := href choice
    have href' : value ⊒ Data.LLVM.Int.val ((loadResolvedBits b choice ext).setWidth _) := by
      simpa only [loadResolvedBits_low b choice ext (by decide)] using href
    clear href
    generalize loadResolvedBits b choice ext = bits at *
    cases value <;> simp_all [isel, Data.LLVM.Int.isRefinedBy]
    all_goals simp [isel, RISCV.Reg.toInt,
      Data.LLVM.Int.trunc, Data.LLVM.Int.ext, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
    all_goals refine ⟨loadHighBits bits, ?_⟩
    all_goals simp [Id.run, loadHighBits]
    all_goals veir_bv_decide

/-- A one-bit load reads one byte. It is poison unless the byte is defined and its padding is
zero, so the low bit of the byte, with its poison resolved in any way, refines it. -/
theorem intLoad_bit_loadByte (memory : MemoryState) (p : Data.Pointer)
    (value : Data.LLVM.Int 1) (h : memory.intLoad p 1 = .ok value) :
    ∃ b, memory.loadByte p 8 = .ok b ∧
      ∀ choice, value ⊒ Data.LLVM.Int.val ((b.val ||| (b.poison &&& choice)).setWidth 1) := by
  unfold MemoryState.intLoad at h
  split at h
  · contradiction
  simp only [Nat.reduceMod, Nat.one_ne_zero, ↓reduceDIte] at h
  cases hb : memory.loadByte p 8 <;> simp [hb] at h
  rename_i b
  subst value
  refine ⟨b, rfl, ?_⟩
  intro choice
  by_cases hz : b.poison = 0#8
  · simp only [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.trunc, Data.LLVM.Int.isRefinedBy]
    split <;> simp_all [Id.run, pure] <;> grind
  · simp [Data.LLVM.Byte.toInt, hz, Data.LLVM.Int.trunc, Data.LLVM.Int.isRefinedBy, Id.run]

/-- A one-bit `g_load` into an `i64` is refined by a one-byte load: the high bits of the result
are unspecified, and nonzero or poison padding makes the `g_load` poison. -/
theorem gmirLoad_bit_sim (memory : MemoryState) (p : Data.Pointer)
    (sign : IntegerType.Signedness) (props : MachineMemOperand)
    (hsize : props.size.toNat = 1) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) => source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of IntegerType ⟨64,sign⟩) 1 ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of IntegerType ⟨64,sign⟩]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  rcases props with ⟨size,alignment,volatile_,nontemporal,invariant⟩
  have hs : size = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simpa using hsize
  subst size
  simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
  cases ha : p.checkAlignment alignment.toNat <;>
    simp [monadLift, MonadLift.monadLift, Bind.bind, isel, ←Attribute.integerType_eq_of]
  cases hl : memory.intLoad p _ <;>
    simp [isel]
  rename_i value
  obtain ⟨b, hload, href⟩ := intLoad_bit_loadByte memory p value hl
  simp [gmirLoad_target, MemoryState.decode, hload, isel,
    ←Attribute.integerType_eq_of, Builtin.interpretUnrealizedConversionCastCTree,
    Bind.bind, CTree.choose_def, CTree.tau_def]
  intro choice
  have href := href choice
  have href' : value ⊒ Data.LLVM.Int.val ((loadResolvedBits b choice ext).setWidth 1) := by
    rw [← BitVec.setWidth_setWidth_of_le (loadResolvedBits b choice ext) (show 1 ≤ 8 by decide),
      loadResolvedBits_low b choice ext (by decide)]
    exact href
  clear href
  generalize loadResolvedBits b choice ext = bits at *
  cases value <;> simp_all [isel, Data.LLVM.Int.isRefinedBy]
  all_goals simp [isel, RISCV.Reg.toInt,
    Data.LLVM.Int.trunc, Data.LLVM.Int.ext, RuntimeValue.isRefinedBy, Data.LLVM.Int.isRefinedBy]
  all_goals refine ⟨loadHighBits bits, ?_⟩
  all_goals simp [Id.run, loadHighBits]
  all_goals veir_bv_decide

theorem gmirLoad_pointer_sim (memory : MemoryState) (p : Data.Pointer)
    (ptr : LLVM.PointerType) (props : MachineMemOperand) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) =>
      source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec (TypeAttr.of LLVM.PointerType ptr) 8 ext)
      (GMIR.interpretOpCTree .g_load props #[TypeAttr.of LLVM.PointerType ptr]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  simp only [GMIR.interpretOpCTree, GMIR.interpretOp']
  cases ha : p.checkAlignment props.alignment.toNat <;>
    simp [monadLift, MonadLift.monadLift, Bind.bind, isel,
      ←Attribute.llvmPointerType_eq_of]
  cases hl : memory.llvmLoad p (TypeAttr.of LLVM.PointerType ptr) <;>
    simp [isel]
  rename_i value
  obtain ⟨b, hload, href⟩ := llvmLoad_pointer_loadByte memory p ptr value hl
  cases value <;> simp [RuntimeValue.isRefinedBy] at href
  simp [gmirLoad_target, MemoryState.decode, hload, isel,
    Builtin.interpretUnrealizedConversionCastCTree, ←Attribute.llvmPointerType_eq_of,
    Bind.bind, CTree.choose_def, CTree.tau_def]
  cases ext <;> simpa [loadResolvedBits, isel, RuntimeValue.isRefinedBy] using href


theorem gmirLoad_sim (memory : MemoryState) (p : Data.Pointer)
    (resultType addrType : TypeAttr) (props : MachineMemOperand) (bytes : Nat)
    (hbytes : bytes = 1 ∨ bytes = 2 ∨ bytes = 4 ∨ bytes = 8)
    (hlegal : riscv64LegalizerInfo.isLegal .g_load #[resultType,addrType] props = true)
    (hsize : (props.size.toNat + 7) / 8 = bytes) (ext : LoadExtension) :
    Sim (fun (target source : Array RuntimeValue × MemoryState × Option ControlFlowAction) =>
      source.1 ⊒ target.1 ∧ source.2.1 ⊒ target.2.1 ∧
      ControlFlowAction.optionIsRefinedBy source.2.2 target.2.2)
      (gmirLoad_target memory p.address.toBitVec resultType bytes ext)
      (GMIR.interpretOpCTree .g_load props #[resultType]
        #[RuntimeValue.addr (.val p)] #[] memory) := by
  obtain ⟨htypes, _⟩ := isLegal_g_load_types resultType addrType props hlegal
  /- A legal load of `bytes` bytes reads `8 * bytes` bits, or one bit of one byte. -/
  have hlegalSize := isLegal_g_load_size resultType addrType props hlegal
  have hbits : props.size.toNat = 8 * bytes ∨ (props.size.toNat = 1 ∧ bytes = 1) := by omega
  rcases htypes with ⟨sign,rfl⟩ | ⟨ptr,hptr,rfl⟩
  · rcases hbits with hbits | ⟨hbit, rfl⟩
    · exact gmirLoad_integer_sim memory p sign props bytes hbytes hbits ext
    · exact gmirLoad_bit_sim memory p sign props hbit ext
  · have hs := isLegal_g_load_pointer_size ptr addrType props hlegal
    obtain rfl : bytes = 8 := by omega
    exact gmirLoad_pointer_sim memory p ptr props ext

theorem gmirLoad_target_expanded (memory : MemoryState) (imm : BitVec 12) (reg : Data.RISCV.Reg)
    (resultType : TypeAttr) (bytes : Nat) (ext : LoadExtension) :
    CTree.bind (riscvLoadCTree imm #[.reg reg] memory bytes ext)
      (fun r => CTree.bind (Builtin.interpretUnrealizedConversionCastCTree #[resultType] #[r.1[0]!] r.2.1)
        (fun r => pure (#[r.1[0]!],r.2.1,none))) =
      gmirLoad_target memory (riscvEffectiveAddr reg.val imm) resultType bytes ext := by
  have hassoc {α β γ : Type} (x : FunctionTree α) (f : α → FunctionTree β) (g : β → FunctionTree γ) :
      CTree.bind (CTree.bind x f) g = CTree.bind x (fun x => CTree.bind (f x) g) :=
    _root_.CTree.bind_assoc x f g
  simp [riscvLoadCTree, gmirLoad_target, riscvEffectiveAddr, loadResolvedBits,
    Data.LLVM.Byte.fillPoison, Bind.bind, hassoc]
  rfl


theorem gmirLoad_reg_lbu_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 1 .lbu) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 1
      (by simp) hlegal hsize .zeroExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_lh_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 2 .lh) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 2
      (by simp) hlegal hsize .signExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_lw_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 4 .lw) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 4
      (by simp) hlegal hsize .signExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

theorem gmirLoad_reg_ld_valid :
    Puddle.CTree.Pattern.Valid (gmirLoad_pattern .reg 8 .ld) := by
  simpIselSemantics
  intro argType arg hc resultType props hv hlegal hsize memory
  obtain ⟨_, p, hp, rfl⟩ := isLegal_g_load_types resultType argType props hlegal
  simp only [RuntimeValue.Conforms.llvmPointerType] at hc
  rcases hc with ⟨pointer,rfl⟩
  cases pointer with
  | poison => simp [isel, Bind.bind, monadLift, MonadLift.monadLift]
  | val p =>
    simp [isel, Data.LLVM.Ptr.toInt]
    intro reg hr
    have hs := gmirLoad_sim memory p resultType (TypeAttr.of LLVM.PointerType _) props 8
      (by simp) hlegal hsize .zeroExt
    cases reg with
    | mk regVal =>
      change regVal = p.address.toBitVec at hr
      subst regVal
      simp only [RISCVMemProperties.imm12]
      simp only [BitVec.setWidth_zero]
      rw [gmirLoad_target_expanded]
      simpa [isel, riscvEffectiveAddr] using hs

end Veir
