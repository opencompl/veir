import Veir.Passes.ArithCanonicalize.CastSupport
import Veir.Passes.ArithCanonicalize.ShiftSupport

/-! Scalar integer instances of upstream `SelectCommonElementwiseOp`. -/
namespace Veir.ArithCanonicalize.CP014

open Veir Veir.Puddle Veir.Data Veir.ArithPuddle
open Veir.ArithCanonicalize.SelectSupport Veir.ArithCanonicalize.CastSupport

/-- Pure binary integer operations with a single result. -/
inductive BinaryOp where
  | addi | subi | muli | andi | ori | xori | shli | shrsi | shrui
  | maxsi | maxui | minsi | minui | cmpi

def BinaryOp.opcode : BinaryOp → Arith
  | .addi => .addi
  | .subi => .subi
  | .muli => .muli
  | .andi => .andi
  | .ori => .ori
  | .xori => .xori
  | .shli => .shli
  | .shrsi => .shrsi
  | .shrui => .shrui
  | .maxsi => .maxsi
  | .maxui => .maxui
  | .minsi => .minsi
  | .minui => .minui
  | .cmpi => .cmpi

private def BinaryOp.resultType (op : BinaryOp) (ty : IntegerType) : IntegerType :=
  match op with
  | .cmpi => IntegerType.signless 1
  | _ => ty

/-- The common producer consumes zero, one or two freshly selected operands. -/
inductive Sharing where
  | neither | left | right | both | samePair
deriving DecidableEq

/-- Each producer must have one use and share the root's block. Puddle can
    forward properties, but cannot clone an additional attribute dictionary. -/
private def producers (ctx : IRContext OpCode)
    (root : OperationPtr) : Option (OperationPtr × OperationPtr) := do
  let .opResult l := root.getOperand! ctx 1 | none
  let .opResult r := root.getOperand! ctx 2 | none
  let lhs := l.getOwner! ctx
  let rhs := r.getOwner! ctx
  guard (lhs != rhs)
  for op in [lhs, rhs] do
    guard (op.getParent! ctx == root.getParent! ctx)
    guard (op.getNumRegions! ctx == 0 && op.getNumSuccessors! ctx == 0)
    guard (op.getAttributes! ctx == DictionaryAttr.empty)
    let some use := (op.getResult 0).getFirstUse! ctx | none
    guard ((use.getNextUse! ctx).isNone)
  return (lhs, rhs)

private def checkBinary (sharing : Sharing) (ctx : IRContext OpCode)
    (root : OperationPtr) : Option Unit := do
  let (lhs, rhs) ← producers ctx root
  let a := lhs.getOperand! ctx 0
  let b := lhs.getOperand! ctx 1
  let x := rhs.getOperand! ctx 0
  let y := rhs.getOperand! ctx 1
  let kind :=
    if a == x then
      if b == y then Sharing.both else .left
    else if b == y then .right
    else if a == b && x == y then .samePair
    else .neither
  guard (kind == sharing)

/-- `select(c, F(a,b), F(x,y)) → F(select(c,a,x), select(c,b,y))`
    with shared operands forwarded and repeated operand pairs selected once. -/
def pattern (op : BinaryOp) (sharing : Sharing) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let resultTy ← MatchProg.type (Attr := IntegerType)
      MatchProg.matchNative (ty, resultTy) (fun (ty, resultTy) =>
        match ty.cast? IntegerType, resultTy.cast? IntegerType with
        | some a, some b => b == op.resultType a
        | _, _ => false)
      let condTy ← MatchProg.type (Attr := IntegerType) (fun t => t.bitwidth = 1)
      let c ← MatchProg.value condTy
      let a ← MatchProg.value ty
      let b ← match sharing with
        | .samePair => pure a
        | _ => MatchProg.value ty
      let x ← match sharing with
        | .left | .both => pure a
        | _ => MatchProg.value ty
      let y ← match sharing with
        | .right | .both => pure b
        | .samePair => pure x
        | _ => MatchProg.value ty
      let lhs ← MatchProg.operation (.arith op.opcode) #[a, b] #[resultTy]
      let rhs ← MatchProg.operation (.arith op.opcode) #[x, y] #[resultTy]
      MatchProg.matchNative (lhs.properties, rhs.properties) (fun (p, q) => decide (p = q))
      let root ← MatchProg.root (.arith .select) #[c, lhs.res[0]!, rhs.res[0]!] #[resultTy]
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op (checkBinary sharing)
      return (ty, resultTy, c, a, b, x, y, lhs.properties))
    (fun (ty, resultTy, c, a, b, x, y, props) => do
      let sel ← CreateProg.property (.arith .select) ()
      let first ← match sharing with
        | .left | .both => pure a
        | _ => do
          let ax ← CreateProg.operation (.arith .select) #[c, a, x] #[ty] sel
          pure ax.res[0]!
      let second ← match sharing with
        | .right | .both => pure b
        | .samePair => pure first
        | _ => do
          let by' ← CreateProg.operation (.arith .select) #[c, b, y] #[ty] sel
          pure by'.res[0]!
      CreateProg.operation (.arith op.opcode) #[first, second] #[resultTy] props)
    (fun result => result)

private theorem semantics (op : BinaryOp) (props : propertiesOf (.arith op.opcode : OpCode))
    (w : Nat) (s : IntegerType.Signedness) :
    let resultTy := op.resultType (IntegerType.mk w s)
    ∃ f : LLVM.Int w → LLVM.Int w → LLVM.Int resultTy.bitwidth, ∀ x y v,
      InterpretsTo (.arith op.opcode) props #[resultTy] #[.int w x, .int w y] #[v] ↔
        v = .int resultTy.bitwidth (f x y) := by
  cases op
  · exact ⟨_, addi_iff w props⟩
  · exact ⟨_, subi_iff w props⟩
  · exact ⟨_, muli_iff w props⟩
  · exact ⟨_, andi_iff w⟩
  · exact ⟨_, ori_iff w props⟩
  · exact ⟨_, xori_iff w⟩
  · exact ⟨_, shli_iff w props⟩
  · exact ⟨_, shrsi_iff w props⟩
  · exact ⟨_, shrui_iff w props⟩
  · exact ⟨_, maxsi_iff w⟩
  · exact ⟨_, maxui_iff w⟩
  · exact ⟨_, minsi_iff w⟩
  · exact ⟨_, minui_iff w⟩
  · exact ⟨_, cmpi_iff w props⟩

/- A defined condition selects the same operands as the corresponding producer.
    With a poison condition the original result is poison, even when forwarding
    common operands makes the replacement defined. -/
set_option maxHeartbeats 1200000 in
theorem pattern_valid (op : BinaryOp) (sharing : Sharing) : Pattern.Valid (pattern op sharing) := by
  cases sharing <;> simp only [pattern] <;> provePuddleValid
  all_goals
    rintro ⟨w, s⟩ resultTy _ ⟨n, cs⟩ rfl hWidth
    dsimp at hWidth
    subst n
    simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
    intro c
  case' neither => intro a b x y
  case' left => intro a b y
  case' right => intro a b x
  case' both => intro a b
  case' samePair => intro a x
  all_goals
    rintro props lhs _ hL _ rhs _ hR _ root _ hRoot hTy rfl _
    simp only [IsTypeAttr.cast?_of, beq_iff_eq] at hTy
    subst resultTy
    obtain ⟨f, hf⟩ := semantics op props w s
    obtain rfl := (hf _ _ _).mp hL
    obtain rfl := (hf _ _ _).mp hR
    obtain rfl := (select_iff _ _ _ _ _).mp hRoot
    simp only [select_iff, hf, exists_eq_left]
    cases c with
    | poison =>
      simp [BinaryOp.resultType, LLVM.Int.select, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]
    | val v =>
      by_cases h : v = 1#1 <;> simp [LLVM.Int.select, Id.run, h, BinaryOp.resultType]

/-- Integer casts have a different input width from the result width. -/
inductive CastOp where
  | extsi | extui | trunci

def CastOp.opcode : CastOp → Arith
  | .extsi => .extsi
  | .extui => .extui
  | .trunci => .trunci

private def CastOp.widths (op : CastOp) (w n : Nat) : Bool :=
  match op with
  | .extsi | .extui => w < n
  | .trunci => n < w

/-- `select(c, F(x), F(y)) → F(select(c, x, y))`. When both casts have the
    same operand, it is forwarded directly. -/
def castPattern (op : CastOp) (shared : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let ty ← MatchProg.type (Attr := IntegerType)
      let resultTy ← MatchProg.type (Attr := IntegerType)
      MatchProg.matchNative (ty, resultTy) (fun (ty, resultTy) =>
        match ty.cast? IntegerType, resultTy.cast? IntegerType with
        | some a, some b => op.widths a.bitwidth b.bitwidth
        | _, _ => false)
      let condTy ← MatchProg.type (Attr := IntegerType) (fun t => t.bitwidth = 1)
      let c ← MatchProg.value condTy
      let x ← MatchProg.value ty
      let y ← if shared then pure x else MatchProg.value ty
      let lhs ← MatchProg.operation (.arith op.opcode) #[x] #[resultTy]
      let rhs ← MatchProg.operation (.arith op.opcode) #[y] #[resultTy]
      MatchProg.matchNative (lhs.properties, rhs.properties) (fun (p, q) => decide (p = q))
      let root ← MatchProg.root (.arith .select) #[c, lhs.res[0]!, rhs.res[0]!] #[resultTy]
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op (fun ctx root => do
        let (l, r) ← producers ctx root
        guard ((l.getOperand! ctx 0 == r.getOperand! ctx 0) == shared))
      return (ty, resultTy, c, x, y, lhs.properties))
    (fun (ty, resultTy, c, x, y, props) => do
      let operand ← if shared then pure x else do
        let sel ← CreateProg.property (.arith .select) ()
        let xy ← CreateProg.operation (.arith .select) #[c, x, y] #[ty] sel
        pure xy.res[0]!
      CreateProg.operation (.arith op.opcode) #[operand] #[resultTy] props)
    (fun result => result)

private theorem castSemantics (op : CastOp) (props : propertiesOf (.arith op.opcode : OpCode))
    (w n : Nat) (s : IntegerType.Signedness) (h : op.widths w n) :
    ∃ f : LLVM.Int w → LLVM.Int n, ∀ x v,
      InterpretsTo (.arith op.opcode) props #[IntegerType.mk n s] #[.int w x] #[v] ↔
        v = .int n (f x) := by
  cases op <;> simp only [CastOp.widths, decide_eq_true_eq] at h
  · exact ⟨_, extsi_iff w n h⟩
  · exact ⟨_, extui_iff w n h props⟩
  · exact ⟨_, trunci_iff n w h props⟩

set_option maxHeartbeats 600000 in
theorem castPattern_valid (op : CastOp) (shared : Bool) :
    Pattern.Valid (castPattern op shared) := by
  cases shared <;> simp only [castPattern, Bool.false_eq_true, ↓reduceIte] <;> provePuddleValid
  all_goals
    rintro ⟨w, s⟩ ⟨n, t⟩ _ ⟨cw, cs⟩ rfl hc
    dsimp at hc
    subst cw
    simp only [RuntimeValue.Conforms.integerType, forall_exists_index, forall_eq_apply_imp_iff]
    intro c x
  case' false => intro y
  all_goals
    rintro props lhs _ hL _ rhs _ hR _ root _ hRoot hTy rfl _
    simp only [IsTypeAttr.cast?_of] at hTy
    obtain ⟨f, hf⟩ := castSemantics op props w n t hTy
    obtain rfl := (hf _ _).mp hL
    obtain rfl := (hf _ _).mp hR
    obtain rfl := (select_iff _ _ _ _ _).mp hRoot
    simp only [select_iff, hf, exists_eq_left]
    cases c with
    | poison => simp [LLVM.Int.select, RuntimeValue.isRefinedBy, LLVM.Int.isRefinedBy, Id.run]
    | val v =>
      by_cases h : v = 1#1 <;> simp [LLVM.Int.select, Id.run, h]

end Veir.ArithCanonicalize.CP014
