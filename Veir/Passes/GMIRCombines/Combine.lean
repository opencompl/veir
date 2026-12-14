module

public import Veir.Passes.Legalization.LegalizerInfo
public import Veir.PatternRewriter.Puddle.Execution
public import Veir.PatternRewriter.Puddle.Builders
import Veir.Interfaces.ConstantLikeInterfaces
import Veir.Passes.Legalization.LegalizerHelper
import Veir.Passes.GMIRCombines.Simp
import Veir.Passes.GlobalISel.MachineIRBuilder
import Veir.Passes.Matching.GMIR.Basic

/-!
# Combines

This file implements the target-independent gMIR combines as Puddle patterns. The combines that
depend on the legality of operations take the `LegalizerInfo` of the target. LLVM's
`commute_constant_to_rhs` is the canonicalizer's `commutativeConstantRHS`.

Besides LLVM's `RISCVPostLegalizerCombiner` combines, this file has combines from LLVM's
`all_combines`, which LLVM runs before legalization. Here most of them run after legalization, so
they only match legal operations, and the operations they create only use the types of the values
they match.

TODO: Add the other combines of LLVM's `RISCVPostLegalizerCombiner` (`combines_for_extload` and
`shift_immed_chain`), and the rest of `redundant_and`.

Also see:
https://github.com/llvm/llvm-project/blob/main/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp
-/

namespace Veir

open Puddle

public section

/-! ### Helpers -/

/-- Match a `g_constant` of `type` whose properties satisfy `pred`. The constant's attribute has
`type`, as the verifier requires, so `pred` reads the constant at the width of its result. -/
@[gmir_pattern]
def matchConstant (type : Handle OpCode .type)
    (pred : GMIRConstantProperties → Bool := fun _ => true) :
    MatchProg.Builder (OpHandle (.gmir .g_constant)) := do
  let constant ← MatchProg.operation (.gmir .g_constant) #[] #[type] pred
  MatchProg.matchNative (type, constant.properties) fun (type, props) =>
    .integerType props.value.type == type.val
  return constant

/-! ### sub_to_add : (sub x, C) → (add x, -C) -/

/--
`g_sub x, C` becomes `g_add x, -C` if `g_add` and `g_constant` are legal for the type. As in LLVM,
the result drops `nuw`, and drops `nsw` when `C` is the minimum signed value.

https://github.com/llvm/llvm-project/blob/bcb89020f2953e414ff525cbf04e9c35be50ece4/llvm/include/llvm/Target/GlobalISel/Combine.td#L397-L403
https://github.com/llvm/llvm-project/blob/bcb89020f2953e414ff525cbf04e9c35be50ece4/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L2209
-/
@[gmir_pattern]
def sub_to_add_pattern (info : LegalizerInfo) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let constant ← matchConstant type
      let root ← MatchProg.root (.gmir .g_sub) #[x, constant.res[0]!] #[type]
      MatchProg.matchNative (type, constant.properties) fun (ty, props) =>
        info.isLegal .g_add #[ty] { nsw := false, nuw := false } &&
          info.isLegal .g_constant #[ty] props.neg
      return (type, x, constant.properties, root.properties))
    (fun (type, x, constantProps, subProps) => do
      let negOp ← createConstantWith type constantProps fun c => -c.bits.toInt
      -- `x - C` and `x + -C` wrap as signed integers in the same cases, unless `C` is the
      -- minimum signed value, which is its own negation. As unsigned integers, a nonzero `C`
      -- negates to the large value `2^n - C`, so `x + -C` wraps whenever `x - C` does not, and
      -- `nuw` is dropped.
      let addProps ← CreateProg.applyNative
          (Outputs := Handle OpCode (.prop (.gmir .g_add))) (constantProps, subProps)
          fun (constant, sub) => some { nsw := sub.nsw && !constant.isMinSigned, nuw := false }
      CreateProg.operation (.gmir .g_add) #[x, negOp.res[0]!] #[type] addProps)
    (fun addOp => addOp)

def sub_to_add (info : LegalizerInfo) : CompiledPattern OpCode := (sub_to_add_pattern info).compile

/-! ### redundant_and : (and (icmp x, y), C) → (icmp x, y) -/

/--
`g_and (g_icmp x, y), C` becomes the `g_icmp` when the low bit of `C` is set: the `g_icmp` yields 0
or 1, so the mask keeps it. LLVM's `redundant_and` finds this, and other redundant masks, with known
bits, which we do not have; the `g_icmp` is the case that legalizing a `g_brcond` leaves behind.

https://github.com/llvm/llvm-project/blob/bcb89020f2953e414ff525cbf04e9c35be50ece4/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L3497
-/
@[gmir_pattern]
def redundant_and_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let operandType ← MatchProg.type (Attr := TypeAttr)
      let lhs ← MatchProg.value operandType
      let rhs ← MatchProg.value operandType
      let type ← matchLegalInt
      let icmp ← MatchProg.operation (.gmir .g_icmp) #[lhs, rhs] #[type]
      let constant ← matchConstant type (·.value.value % 2 = 1)
      let _ ← MatchProg.root (.gmir .g_and) #[icmp.res[0]!, constant.res[0]!] #[type]
      return icmp.res[0]!)
    pure (fun x => x)

def redundant_and : CompiledPattern OpCode := redundant_and_pattern.compile

/-- An arm of a `g_select` that yields 0 or 1: a `g_icmp`, or a `g_constant` 0 or 1. -/
inductive BoolArm where
  | icmp
  | constant

/-- Matches a value of `type` that is 0 or 1 because it is the `arm` (see `BoolArm`). -/
@[gmir_pattern]
def matchBoolArm (type : Handle OpCode .type) : BoolArm → MatchProg.Builder (Handle OpCode .value)
  | .icmp => do
    let operandType ← MatchProg.type (Attr := TypeAttr)
    let lhs ← MatchProg.value operandType
    let rhs ← MatchProg.value operandType
    let icmp ← MatchProg.operation (.gmir .g_icmp) #[lhs, rhs] #[type]
    return icmp.res[0]!
  | .constant => do
    let constant ← matchConstant type fun c => c.isZero || c.isOne
    return constant.res[0]!

/--
`g_and (g_select c, t, f), C` becomes the `g_select` when the low bit of `C` is set and both arms
yield 0 or 1 (see `BoolArm`): the `g_select` then yields 0 or 1, so the mask keeps it. LLVM's
`redundant_and` finds this with known bits, which for a `G_SELECT` are those both arms share; this
is the case that legalizing a `g_brcond` on a short-circuit `select i1 a, b, false` leaves behind.

https://github.com/llvm/llvm-project/blob/bcb89020f2953e414ff525cbf04e9c35be50ece4/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L3497
-/
@[gmir_pattern]
def redundant_and_select_pattern (tArm fArm : BoolArm) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let condType ← matchLegalInt
      let c ← MatchProg.value condType
      let t ← matchBoolArm type tArm
      let f ← matchBoolArm type fArm
      let select ← MatchProg.operation (.gmir .g_select) #[c, t, f] #[type]
      let constant ← matchConstant type (·.value.value % 2 = 1)
      let _ ← MatchProg.root (.gmir .g_and) #[select.res[0]!, constant.res[0]!] #[type]
      return select.res[0]!)
    pure (fun x => x)

/-- The `redundant_and` patterns of a `g_select` of booleans, one for each kind of arm. -/
def redundantAndSelectPatterns : Array (Pattern OpCode) :=
  #[(BoolArm.icmp, BoolArm.icmp), (.icmp, .constant), (.constant, .icmp), (.constant, .constant)].map
    fun (t, f) => redundant_and_select_pattern t f

/-- The `redundant_and` combines of a `g_select` of booleans, one for each kind of arm. -/
def redundant_and_select : Array (CompiledPattern OpCode) :=
  redundantAndSelectPatterns.map (·.compile)

/-! ### identity_combines -/

/-- `x op 0` → `x`, for `op` ∈ {`g_sub`, `g_add`, `g_or`, `g_xor`, `g_shl`, `g_ashr`, `g_lshr`}. -/
@[gmir_pattern]
def right_identity_zero_pattern (opcode : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let rhsType ← matchLegalInt
      let x ← MatchProg.value type
      let zero ← matchConstant rhsType (·.bits = 0)
      let _ ← MatchProg.root (.gmir opcode) #[x, zero.res[0]!] #[type]
      return x)
    pure (fun x => x)

/-- `x * 1` → `x`. -/
@[gmir_pattern]
def right_identity_one_int_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let one ← matchConstant type (·.bits.toNat = 1)
      let _ ← MatchProg.root (.gmir .g_mul) #[x, one.res[0]!] #[type]
      return x)
    pure (fun x => x)

/-- `x op x` → `x`, for `op` ∈ {`g_and`, `g_or`}. -/
@[gmir_pattern]
def binop_same_val_pattern (opcode : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let _ ← MatchProg.root (.gmir opcode) #[x, x] #[type]
      return x)
    pure (fun x => x)

/-- `x op x` → `0`, for `op` ∈ {`g_sub`, `g_xor`}. -/
@[gmir_pattern]
def same_val_zero_pattern (opcode : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let _ ← MatchProg.root (.gmir opcode) #[x, x] #[type]
      return type)
    (createConstant · 0) (fun zero => zero)

/-- `x * 0` → `0`. -/
@[gmir_pattern]
def binop_right_to_zero_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let zero ← matchConstant type (·.bits = 0)
      let _ ← MatchProg.root (.gmir .g_mul) #[x, zero.res[0]!] #[type]
      return zero.res[0]!)
    pure (fun zero => zero)

/-- `0 op x` → `0`, for `op` ∈ {`g_shl`, `g_lshr`, `g_ashr`, `g_mul`}. -/
@[gmir_pattern]
def binop_left_to_zero_pattern (opcode : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let rhsType ← matchLegalInt
      let x ← MatchProg.value rhsType
      let zero ← matchConstant type (·.bits = 0)
      let _ ← MatchProg.root (.gmir opcode) #[zero.res[0]!, x] #[type]
      return zero.res[0]!)
    pure (fun zero => zero)

/-- `x + (y - x)` → `y`. -/
@[gmir_pattern]
def add_sub_reg_0_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let sub ← MatchProg.operation (.gmir .g_sub) #[y, x] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[x, sub.res[0]!] #[type]
      return y)
    pure (fun y => y)

/-- `(y - x) + x` → `y`. -/
@[gmir_pattern]
def add_sub_reg_1_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let sub ← MatchProg.operation (.gmir .g_sub) #[y, x] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[sub.res[0]!, x] #[type]
      return y)
    pure (fun y => y)

/-! ### sub_add_reg -/

/-- `(x + y) - y` → `x`. -/
@[gmir_pattern]
def sub_add_reg_x_add_y_sub_y_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let add ← MatchProg.operation (.gmir .g_add) #[x, y] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[add.res[0]!, y] #[type]
      return x)
    pure (fun x => x)

/-- `(x + y) - x` → `y`. -/
@[gmir_pattern]
def sub_add_reg_x_add_y_sub_x_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let add ← MatchProg.operation (.gmir .g_add) #[x, y] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[add.res[0]!, x] #[type]
      return y)
    pure (fun y => y)

/-- `x - (y + x)` → `0 - y` when `xFirst` is false, and `x - (x + y)` → `0 - y` when it is set. -/
@[gmir_pattern]
def sub_add_reg_negate_pattern (xFirst : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let add ← MatchProg.operation (.gmir .g_add) (if xFirst then #[x, y] else #[y, x]) #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[x, add.res[0]!] #[type]
      return (type, y))
    (fun (type, y) => do
      let zero ← createConstant type 0
      CreateProg.operation (.gmir .g_sub) #[zero.res[0]!, y] #[type])
    (fun op => op)

/-! ### integer_reassoc_combines

The new operations get no overflow flags: the reassociated operations can overflow where the
original ones did not, as in LLVM, which builds them without flags.
-/

/-- `-1 - x` → `x ^ -1`. -/
@[gmir_pattern]
def sub_minus_one_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let allOnes ← matchConstant type (·.bits = -1)
      let _ ← MatchProg.root (.gmir .g_sub) #[allOnes.res[0]!, x] #[type]
      return (type, x, allOnes.res[0]!))
    (fun (type, x, allOnes) => CreateProg.operation (.gmir .g_xor) #[x, allOnes] #[type])
    (fun op => op)

/-- `(a + (b - c)) - b` → `a - c`. -/
@[gmir_pattern]
def APlusBMinusCMinusB_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let sub ← MatchProg.operation (.gmir .g_sub) #[b, c] #[type]
      let add ← MatchProg.operation (.gmir .g_add) #[a, sub.res[0]!] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[add.res[0]!, b] #[type]
      return (type, a, c))
    (fun (type, a, c) => CreateProg.operation (.gmir .g_sub) #[a, c] #[type])
    (fun op => op)

/-- `(a - (b - c)) - c` → `a - b`. -/
@[gmir_pattern]
def AMinusBMinusCMinusC_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let inner ← MatchProg.operation (.gmir .g_sub) #[b, c] #[type]
      let outer ← MatchProg.operation (.gmir .g_sub) #[a, inner.res[0]!] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[outer.res[0]!, c] #[type]
      return (type, a, b))
    (fun (type, a, b) => CreateProg.operation (.gmir .g_sub) #[a, b] #[type])
    (fun op => op)

/-- `(0 - a) + b` → `b - a`. -/
@[gmir_pattern]
def ZeroMinusAPlusB_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let zero ← matchConstant type (·.bits = 0)
      let neg ← MatchProg.operation (.gmir .g_sub) #[zero.res[0]!, a] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[neg.res[0]!, b] #[type]
      return (type, a, b))
    (fun (type, a, b) => CreateProg.operation (.gmir .g_sub) #[b, a] #[type])
    (fun op => op)

/-- `a + (0 - b)` → `a - b`. -/
@[gmir_pattern]
def APlusZeroMinusB_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let zero ← matchConstant type (·.bits = 0)
      let neg ← MatchProg.operation (.gmir .g_sub) #[zero.res[0]!, b] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[a, neg.res[0]!] #[type]
      return (type, a, b))
    (fun (type, a, b) => CreateProg.operation (.gmir .g_sub) #[a, b] #[type])
    (fun op => op)

/-- `(a - b) + (c - a)` → `c - b`. -/
@[gmir_pattern]
def AMinusBPlusCMinusA_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let lhs ← MatchProg.operation (.gmir .g_sub) #[a, b] #[type]
      let rhs ← MatchProg.operation (.gmir .g_sub) #[c, a] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[lhs.res[0]!, rhs.res[0]!] #[type]
      return (type, b, c))
    (fun (type, b, c) => CreateProg.operation (.gmir .g_sub) #[c, b] #[type])
    (fun op => op)

/-- `(a - b) + (b - c)` → `a - c`. -/
@[gmir_pattern]
def AMinusBPlusBMinusC_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let lhs ← MatchProg.operation (.gmir .g_sub) #[a, b] #[type]
      let rhs ← MatchProg.operation (.gmir .g_sub) #[b, c] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[lhs.res[0]!, rhs.res[0]!] #[type]
      return (type, a, c))
    (fun (type, a, c) => CreateProg.operation (.gmir .g_sub) #[a, c] #[type])
    (fun op => op)

/-- `a + (b - (a + c))` → `b - c` when `aFirst` is set, and `a + (b - (c + a))` → `b - c`
    otherwise. -/
@[gmir_pattern]
def APlusBMinusAPlusC_pattern (aFirst : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let add ← MatchProg.operation (.gmir .g_add) (if aFirst then #[a, c] else #[c, a]) #[type]
      let sub ← MatchProg.operation (.gmir .g_sub) #[b, add.res[0]!] #[type]
      let _ ← MatchProg.root (.gmir .g_add) #[a, sub.res[0]!] #[type]
      return (type, b, c))
    (fun (type, b, c) => CreateProg.operation (.gmir .g_sub) #[b, c] #[type])
    (fun op => op)

/-- `a - (0 - b)` → `a + b`. -/
@[gmir_pattern]
def AMinusZeroMinusB_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let zero ← matchConstant type (·.bits = 0)
      let neg ← MatchProg.operation (.gmir .g_sub) #[zero.res[0]!, b] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[a, neg.res[0]!] #[type]
      return (type, a, b))
    (fun (type, a, b) => CreateProg.operation (.gmir .g_add) #[a, b] #[type])
    (fun op => op)

/-- `a - (a - b)` → `b`. -/
@[gmir_pattern]
def AMinusBMinusA_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let sub ← MatchProg.operation (.gmir .g_sub) #[a, b] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[a, sub.res[0]!] #[type]
      return b)
    pure (fun b => b)

/-- `a - (b - c)` → `a + (c - b)`. -/
@[gmir_pattern]
def AMinusBMinusC_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value type
      let sub ← MatchProg.operation (.gmir .g_sub) #[b, c] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[a, sub.res[0]!] #[type]
      return (type, a, b, c))
    (fun (type, a, b, c) => do
      let cMinusB ← CreateProg.operation (.gmir .g_sub) #[c, b] #[type]
      CreateProg.operation (.gmir .g_add) #[a, cMinusB.res[0]!] #[type])
    (fun op => op)

/-- `(x - y) - 1` → `(y ^ -1) + x`. -/
@[gmir_pattern]
def sub_one_from_sub_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let one ← matchConstant type (·.bits.toInt = 1)
      let sub ← MatchProg.operation (.gmir .g_sub) #[x, y] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[sub.res[0]!, one.res[0]!] #[type]
      return (type, x, y))
    (fun (type, x, y) => do
      let allOnes ← createConstant type (-1)
      let not ← CreateProg.operation (.gmir .g_xor) #[y, allOnes.res[0]!] #[type]
      CreateProg.operation (.gmir .g_add) #[not.res[0]!, x] #[type])
    (fun op => op)

/--
A reassociation of two constants `c₁` and `c₂` around `a`: `root (inner a₁ a₂) c₂`, where `a₁ a₂` is
`a c₁` or, when `constFirst` is set, `c₁ a`, and `constOuterLeft` puts `c₂` on the left of `root`.
It becomes `result a (c₁ ∘ c₂)`, where `fold` computes `c₁ ∘ c₂`. When exactly one of `constFirst`
and `constOuterLeft` is set, `a` ends up subtracted and it becomes `result (c₁ ∘ c₂) a` instead.
-/
@[gmir_pattern]
def constant_reassoc_pattern (root inner result : GMIR) (constFirst constOuterLeft : Bool)
    (fold : Int → Int → Int) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let c₁ ← matchConstant type
      let c₂ ← matchConstant type
      let innerOp ← MatchProg.operation (.gmir inner)
          (if constFirst then #[c₁.res[0]!, a] else #[a, c₁.res[0]!]) #[type]
      let _ ← MatchProg.root (.gmir root)
          (if constOuterLeft then #[c₂.res[0]!, innerOp.res[0]!]
            else #[innerOp.res[0]!, c₂.res[0]!]) #[type]
      return (type, a, c₁.properties, c₂.properties))
    (fun (type, a, c₁, c₂) => do
      let folded ← createConstantWith type (c₁, c₂) fun (c₁, c₂) =>
        fold c₁.bits.toInt c₂.bits.toInt
      CreateProg.operation (.gmir result)
          (if constFirst != constOuterLeft then #[folded.res[0]!, a] else #[a, folded.res[0]!])
          #[type])
    (fun op => op)

/-- `(a + c₁) - c₂` → `a + (c₁ - c₂)`. -/
@[gmir_pattern]
def APlusC1MinusC2_pattern : Pattern OpCode :=
  constant_reassoc_pattern .g_sub .g_add .g_add false false (· - ·)

/-- `c₂ - (a + c₁)` → `(c₂ - c₁) - a`. -/
@[gmir_pattern]
def C2MinusAPlusC1_pattern : Pattern OpCode :=
  constant_reassoc_pattern .g_sub .g_add .g_sub false true (fun c₁ c₂ => c₂ - c₁)

/-- `(a - c₁) - c₂` → `a - (c₁ + c₂)`. -/
@[gmir_pattern]
def AMinusC1MinusC2_pattern : Pattern OpCode :=
  constant_reassoc_pattern .g_sub .g_sub .g_sub false false (· + ·)

/-- `(c₁ - a) - c₂` → `(c₁ - c₂) - a`. -/
@[gmir_pattern]
def C1MinusAMinusC2_pattern : Pattern OpCode :=
  constant_reassoc_pattern .g_sub .g_sub .g_sub true false (· - ·)

/-- `(a - c₁) + c₂` → `a + (c₂ - c₁)`. -/
@[gmir_pattern]
def AMinusC1PlusC2_pattern : Pattern OpCode :=
  constant_reassoc_pattern .g_add .g_sub .g_add false false (fun c₁ c₂ => c₂ - c₁)

/-- `a - (x * c)` → `a + (x * -c)`. -/
@[gmir_pattern]
def sub_of_mul_const_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let x ← MatchProg.value type
      let c ← matchConstant type
      let mul ← MatchProg.operation (.gmir .g_mul) #[x, c.res[0]!] #[type]
      let _ ← MatchProg.root (.gmir .g_sub) #[a, mul.res[0]!] #[type]
      return (type, a, x, c.properties))
    (fun (type, a, x, c) => do
      let negC ← createConstantWith type c fun c => -c.bits.toInt
      let mul ← CreateProg.operation (.gmir .g_mul) #[x, negC.res[0]!] #[type]
      CreateProg.operation (.gmir .g_add) #[a, mul.res[0]!] #[type])
    (fun op => op)

/-- `x * -1` → `0 - x`. `x * -1` overflows as a signed integer exactly when `0 - x` does, for
    `x` the minimum signed value, so `nsw` carries over; `nuw` does not. -/
@[gmir_pattern]
def mul_by_neg_one_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let allOnes ← matchConstant type (·.bits = -1)
      let root ← MatchProg.root (.gmir .g_mul) #[x, allOnes.res[0]!] #[type]
      return (type, x, root.properties))
    (fun (type, x, mulProps) => do
      let zero ← createConstant type 0
      let subProps ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_sub)))
          mulProps fun props => some { nsw := props.nsw, nuw := false }
      CreateProg.operation (.gmir .g_sub) #[zero.res[0]!, x] #[type] subProps)
    (fun op => op)

/-- `x * 2` → `x + x`. Both overflow in the same cases, so the flags carry over. -/
@[gmir_pattern]
def mulo_by_2_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let two ← matchConstant type (·.bits.toInt = 2)
      let root ← MatchProg.root (.gmir .g_mul) #[x, two.res[0]!] #[type]
      return (type, x, root.properties))
    (fun (type, x, mulProps) => do
      let addProps ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_add)))
          mulProps fun props => some { nsw := props.nsw, nuw := props.nuw }
      CreateProg.operation (.gmir .g_add) #[x, x] #[type] addProps)
    (fun op => op)

/-- `a + ((0 - b) << c)` → `a - (b << c)`, and the same with the operands of the addition swapped
    when `shiftFirst` is set. -/
@[gmir_pattern]
def add_shift_pattern (shiftFirst : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let amountType ← matchLegalInt
      let a ← MatchProg.value type
      let b ← MatchProg.value type
      let c ← MatchProg.value amountType
      let zero ← matchConstant type (·.bits = 0)
      let neg ← MatchProg.operation (.gmir .g_sub) #[zero.res[0]!, b] #[type]
      let shl ← MatchProg.operation (.gmir .g_shl) #[neg.res[0]!, c] #[type]
      let _ ← MatchProg.root (.gmir .g_add)
          (if shiftFirst then #[shl.res[0]!, a] else #[a, shl.res[0]!]) #[type]
      return (type, a, b, c))
    (fun (type, a, b, c) => do
      let shl ← CreateProg.operation (.gmir .g_shl) #[b, c] #[type]
      CreateProg.operation (.gmir .g_sub) #[a, shl.res[0]!] #[type])
    (fun op => op)

/-- `(x + -1) ^ -1` → `0 - x`. The addition and the subtraction overflow in the same cases, so the
    flags carry over. -/
@[gmir_pattern]
def NotAPlusNegOne_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let allOnes ← matchConstant type (·.bits = -1)
      let add ← MatchProg.operation (.gmir .g_add) #[x, allOnes.res[0]!] #[type]
      let notOnes ← matchConstant type (·.bits = -1)
      let _ ← MatchProg.root (.gmir .g_xor) #[add.res[0]!, notOnes.res[0]!] #[type]
      return (type, x, add.properties))
    (fun (type, x, addProps) => do
      let zero ← createConstant type 0
      let subProps ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_sub)))
          addProps fun props => some { nsw := props.nsw, nuw := props.nuw }
      CreateProg.operation (.gmir .g_sub) #[zero.res[0]!, x] #[type] subProps)
    (fun op => op)

/-! ### ptr_add_immed_chain and reassoc_ptradd

Unlike in LLVM, `g_ptr_add` has no flags to carry over. For LLVM's `isLegalAddressingMode`, a
RISC-V load or store takes any signed 12-bit offset.
-/

/-- Whether `offset` fits the signed 12-bit offset of a RISC-V load or store. -/
private def isSImm12 (offset : Int) : Bool := -2048 ≤ offset && offset ≤ 2047

/--
Rejects folding `ptr_add (ptr_add b, c₁), c₂` to `ptr_add b, (c₁ + c₂)` when a load or store would
lose its offset: `c₂` fits the 12-bit offset, `c₁ + c₂` does not, and `ptr_add b, c₁` has other
uses. LLVM folds in all other cases, through `ptr_add_immed_chain` or `reassoc_ptradd`.
-/
private def keepsAddressingMode (ctx : IRContext OpCode) (op : OperationPtr) : Option Unit := do
  let inner := op.getOperand! ctx 0
  let .opResult innerResult := inner | none
  let c₁ ← matchGConstantIntVal (innerResult.op.getOperand! ctx 1) ctx
  let c₂ ← matchGConstantIntVal (op.getOperand! ctx 1) ctx
  let folded := (BitVec.ofInt 64 (c₁ + c₂)).toInt
  let accessed := ((op.getResult 0 : ValuePtr).users! ctx).any fun user =>
    [OpCode.gmir .g_load, .gmir .g_store, .llvm .load, .llvm .store].contains (user.getOpType! ctx)
  guard (inner.hasOneUse! ctx || !accessed || !isSImm12 c₂ || isSImm12 folded)

/--
`ptr_add (ptr_add b, c₁), c₂` → `ptr_add b, (c₁ + c₂)`, unless a load or store would lose its
offset (see `keepsAddressingMode`). This covers LLVM's `ptr_add_immed_chain` and the
`matchReassocFoldConstantsInSubTree` case of `reassoc_ptradd`.
-/
def ptr_add_immed_chain_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ptrType ← MatchProg.type (Attr := TypeAttr)
      let offsetType ← MatchProg.type (Attr := IntegerType)
      let b ← MatchProg.value ptrType
      let c₁ ← matchConstant offsetType
      let inner ← MatchProg.operation (.gmir .g_ptr_add) #[b, c₁.res[0]!] #[ptrType]
      let c₂ ← matchConstant offsetType
      let root ← MatchProg.root (.gmir .g_ptr_add) #[inner.res[0]!, c₂.res[0]!] #[ptrType]
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op keepsAddressingMode
      return (ptrType, offsetType, b, c₁.properties, c₂.properties))
    (fun (ptrType, offsetType, b, c₁, c₂) => do
      let folded ← createConstantWith offsetType (c₁, c₂) fun (c₁, c₂) =>
        c₁.bits.toInt + c₂.bits.toInt
      CreateProg.operation (.gmir .g_ptr_add) #[b, folded.res[0]!] #[ptrType])
    (fun op => op)

/--
`ptr_add (ptr_add x, c), y` → `ptr_add (ptr_add x, y), c` if `ptr_add x, c` has one use, so that a
load or store can fold `c` into its immediate. This is the `matchReassocConstantInnerLHS` case of
LLVM's `reassoc_ptradd`.
-/
def reassoc_ptradd_inner_lhs_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ptrType ← MatchProg.type (Attr := TypeAttr)
      let offsetType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value ptrType
      let c ← matchConstant offsetType
      let inner ← MatchProg.operation (.gmir .g_ptr_add) #[x, c.res[0]!] #[ptrType]
      let y ← MatchProg.value offsetType
      let _ ← MatchProg.root (.gmir .g_ptr_add) #[inner.res[0]!, y] #[ptrType]
      let () ← MatchProg.inspectOperation (Outputs := Unit) inner.op fun ctx op =>
        guard ((op.getResult 0 : ValuePtr).hasOneUse! ctx)
      return (ptrType, x, c.res[0]!, y))
    (fun (ptrType, x, c, y) => do
      let sum ← CreateProg.operation (.gmir .g_ptr_add) #[x, y] #[ptrType]
      CreateProg.operation (.gmir .g_ptr_add) #[sum.res[0]!, c] #[ptrType])
    (fun op => op)

/--
`ptr_add b, (x + c)` → `ptr_add (ptr_add b, x), c`, so that a load or store can fold `c` into its
immediate. This is the `matchReassocConstantInnerRHS` case of LLVM's `reassoc_ptradd`.
-/
def reassoc_ptradd_inner_rhs_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let ptrType ← MatchProg.type (Attr := TypeAttr)
      let offsetType ← MatchProg.type (Attr := IntegerType)
      let b ← MatchProg.value ptrType
      let x ← MatchProg.value offsetType
      let c ← matchConstant offsetType
      let add ← MatchProg.operation (.gmir .g_add) #[x, c.res[0]!] #[offsetType]
      let _ ← MatchProg.root (.gmir .g_ptr_add) #[b, add.res[0]!] #[ptrType]
      return (ptrType, b, x, c.res[0]!))
    (fun (ptrType, b, x, c) => do
      let sum ← CreateProg.operation (.gmir .g_ptr_add) #[b, x] #[ptrType]
      CreateProg.operation (.gmir .g_ptr_add) #[sum.res[0]!, c] #[ptrType])
    (fun op => op)

/-! ### hoist_logic_op_with_same_opcode_hands

The new operations get no flags: the flags of the hands do not hold for the combined operand. For
example, `(x << z) | (y << z)` can be disjoint while `x | y` is not.
-/

/-- `(x hand z) logic (y hand z)` → `(x logic y) hand z`. -/
@[gmir_pattern]
def hoist_logic_op_pattern (logic hand : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let zType ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let z ← MatchProg.value zType
      let lhs ← MatchProg.operation (.gmir hand) #[x, z] #[type]
      let rhs ← MatchProg.operation (.gmir hand) #[y, z] #[type]
      let _ ← MatchProg.root (.gmir logic) #[lhs.res[0]!, rhs.res[0]!] #[type]
      return (type, x, y, z))
    (fun (type, x, y, z) => do
      let inner ← CreateProg.operation (.gmir logic) #[x, y] #[type]
      CreateProg.operation (.gmir hand) #[inner.res[0]!, z] #[type])
    (fun op => op)

/-! ### Bitwise combines -/

/-- `(x & y) ^ y` → `(x ^ -1) & y`. -/
@[gmir_pattern]
def xor_of_and_with_same_reg_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let and ← MatchProg.operation (.gmir .g_and) #[x, y] #[type]
      let _ ← MatchProg.root (.gmir .g_xor) #[and.res[0]!, y] #[type]
      return (type, x, y))
    (fun (type, x, y) => do
      let allOnes ← createConstant type (-1)
      let not ← CreateProg.operation (.gmir .g_xor) #[x, allOnes.res[0]!] #[type]
      CreateProg.operation (.gmir .g_and) #[not.res[0]!, y] #[type])
    (fun op => op)

/-- `(x & (y ^ -1)) | y` → `x | y` for `(outer, inner)` = `(g_or, g_and)`, and
    `(x | (y ^ -1)) & y` → `x & y` for `(g_and, g_or)`. -/
@[gmir_pattern]
def or_and_xor_to_or_pattern (outer inner : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let allOnes ← matchConstant type (·.bits = -1)
      let not ← MatchProg.operation (.gmir .g_xor) #[y, allOnes.res[0]!] #[type]
      let innerOp ← MatchProg.operation (.gmir inner) #[x, not.res[0]!] #[type]
      let _ ← MatchProg.root (.gmir outer) #[innerOp.res[0]!, y] #[type]
      return (type, x, y))
    (fun (type, x, y) => CreateProg.operation (.gmir outer) #[x, y] #[type])
    (fun op => op)

/-- `(x & y) | (y ^ -1)` → `x | (y ^ -1)` for `(outer, inner)` = `(g_or, g_and)`, and
    `(x | y) & (y ^ -1)` → `x & (y ^ -1)` for `(g_and, g_or)`. -/
@[gmir_pattern]
def or_and_xor_to_xor_or_pattern (outer inner : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let allOnes ← matchConstant type (·.bits = -1)
      let not ← MatchProg.operation (.gmir .g_xor) #[y, allOnes.res[0]!] #[type]
      let innerOp ← MatchProg.operation (.gmir inner) #[x, y] #[type]
      let _ ← MatchProg.root (.gmir outer) #[innerOp.res[0]!, not.res[0]!] #[type]
      return (type, x, not.res[0]!))
    (fun (type, x, not) => CreateProg.operation (.gmir outer) #[x, not] #[type])
    (fun op => op)

/-- `(x & y) | x` → `x`. `andLeft` puts the `g_and` on the left of the `g_or`, and `xFirst` puts `x`
    on the left of the `g_and`. -/
@[gmir_pattern]
def combine_or_of_and_pattern (andLeft xFirst : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let and ← MatchProg.operation (.gmir .g_and) (if xFirst then #[x, y] else #[y, x]) #[type]
      let _ ← MatchProg.root (.gmir .g_or)
          (if andLeft then #[and.res[0]!, x] else #[x, and.res[0]!]) #[type]
      return x)
    pure (fun x => x)

/-! ### simplify_neg_minmax -/

/-- `0 - (max a, (0 - a))` → `min a, (0 - a)` for `(max, min)` an opposite pair of `g_smax`,
    `g_smin`, `g_umax` and `g_umin`. -/
@[gmir_pattern]
def simplify_neg_minmax_pattern (minmax opposite : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let a ← MatchProg.value type
      let innerZero ← matchConstant type (·.bits = 0)
      let neg ← MatchProg.operation (.gmir .g_sub) #[innerZero.res[0]!, a] #[type]
      let minmaxOp ← MatchProg.operation (.gmir minmax) #[a, neg.res[0]!] #[type]
      let outerZero ← matchConstant type (·.bits = 0)
      let _ ← MatchProg.root (.gmir .g_sub) #[outerZero.res[0]!, minmaxOp.res[0]!] #[type]
      return (type, a, neg.res[0]!))
    (fun (type, a, neg) => CreateProg.operation (.gmir opposite) #[a, neg] #[type])
    (fun op => op)

/-! ### cmp_combines -/

/-- The predicate of `icmp pred y x` that is equivalent to `icmp pred x y`. -/
@[gmir_pattern]
def swapIntPred : Data.LLVM.IntPred → Data.LLVM.IntPred
  | .slt => .sgt | .sgt => .slt | .sle => .sge | .sge => .sle
  | .ult => .ugt | .ugt => .ult | .ule => .uge | .uge => .ule
  | pred => pred

/-- `icmp pred c, x` → `icmp (swapIntPred pred) x, c` for a constant `c` and a non-constant `x`. -/
@[gmir_pattern]
def canonicalize_icmp_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let resType ← matchLegalInt
      let x ← MatchProg.value type
      let c ← matchConstant type
      let root ← MatchProg.root (.gmir .g_icmp) #[c.res[0]!, x] #[resType]
      let () ← MatchProg.inspectOperation (Outputs := Unit) root.op fun ctx op =>
        guard !((op.getOperands! ctx)[1]!.isConstantLike ctx)
      return (resType, x, c.res[0]!, root.properties))
    (fun (resType, x, c, icmpProps) => do
      let swappedProps ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_icmp)))
          icmpProps fun props => some { predicate := swapIntPred props.predicate }
      CreateProg.operation (.gmir .g_icmp) #[x, c] #[resType] swappedProps)
    (fun op => op)

/-- `(icmp pred x, y) ^ true` → `icmp inverse x, y`. A `g_icmp` result wider than `i1` is `0` or `1`,
    so `true` is the constant `1` at any width. -/
@[gmir_pattern]
def not_cmp_fold_pattern (pred inverse : Data.LLVM.IntPred) : Pattern OpCode :=
  Pattern.Builder
    (do
      let opType ← matchLegalInt
      let type ← matchLegalInt
      let x ← MatchProg.value opType
      let y ← MatchProg.value opType
      let icmp ← MatchProg.operation (.gmir .g_icmp) #[x, y] #[type] (·.predicate = pred)
      let true_ ← matchConstant type (·.bits.toNat = 1)
      let _ ← MatchProg.root (.gmir .g_xor) #[icmp.res[0]!, true_.res[0]!] #[type]
      return (type, x, y))
    (fun (type, x, y) => do
      let props ← CreateProg.property (.gmir .g_icmp) { predicate := inverse }
      CreateProg.operation (.gmir .g_icmp) #[x, y] #[type] props)
    (fun op => op)

/-- `icmp pred (x op y), x` → `icmp pred y, 0` for `op` ∈ {`g_add`, `g_sub`, `g_xor`} and `pred`
    ∈ {`eq`, `ne`}. -/
@[gmir_pattern]
def redundant_binop_in_equality_pattern (opcode : GMIR) (pred : Data.LLVM.IntPred) :
    Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let resType ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let binop ← MatchProg.operation (.gmir opcode) #[x, y] #[type]
      let root ← MatchProg.root (.gmir .g_icmp) #[binop.res[0]!, x] #[resType]
          (·.predicate = pred)
      return (type, resType, y, root.properties))
    (fun (type, resType, y, icmpProps) => do
      let zero ← createConstant type 0
      CreateProg.operation (.gmir .g_icmp) #[y, zero.res[0]!] #[resType] icmpProps)
    (fun op => op)

/-- `(x == 0) & (y == 0)` → `(x | y) == 0` for `(logic, pred)` = `(g_and, eq)`, and
    `(x != 0) | (y != 0)` → `(x | y) != 0` for `(g_or, ne)`. -/
@[gmir_pattern]
def double_icmp_zero_pattern (logic : GMIR) (pred : Data.LLVM.IntPred) : Pattern OpCode :=
  Pattern.Builder
    (do
      let opType ← matchLegalInt
      let type ← matchLegalInt
      let x ← MatchProg.value opType
      let y ← MatchProg.value opType
      let zeroX ← matchConstant opType (·.bits = 0)
      let zeroY ← matchConstant opType (·.bits = 0)
      let cmpX ← MatchProg.operation (.gmir .g_icmp) #[x, zeroX.res[0]!] #[type]
          (·.predicate = pred)
      let cmpY ← MatchProg.operation (.gmir .g_icmp) #[y, zeroY.res[0]!] #[type]
          (·.predicate = pred)
      let _ ← MatchProg.root (.gmir logic) #[cmpX.res[0]!, cmpY.res[0]!] #[type]
      return (opType, type, x, y, zeroX.res[0]!, cmpX.properties))
    (fun (opType, type, x, y, zero, icmpProps) => do
      let or ← CreateProg.operation (.gmir .g_or) #[x, y] #[opType]
      CreateProg.operation (.gmir .g_icmp) #[or.res[0]!, zero] #[type] icmpProps)
    (fun op => op)

/-! ### cast_of_cast_combines -/

/-- `trunc (ext x)` → `x` when the result has the type of `x`, for `ext` ∈ {`g_zext`, `g_sext`}. -/
@[gmir_pattern]
def trunc_of_ext_pattern (ext : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let wideType ← matchLegalInt
      let x ← MatchProg.value type
      let extOp ← MatchProg.operation (.gmir ext) #[x] #[wideType]
      let _ ← MatchProg.root (.gmir .g_trunc) #[extOp.res[0]!] #[type]
      return x)
    pure (fun x => x)

/-- `ext (ext x)` → `ext x`, for `ext` ∈ {`g_zext`, `g_sext`}. The new extension has no `nneg`: the
    outer extension's `nneg` holds for the already extended operand, not for `x`. -/
@[gmir_pattern]
def ext_of_ext_pattern (ext : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let midType ← matchLegalInt
      let resType ← matchLegalInt
      let x ← MatchProg.value type
      let inner ← MatchProg.operation (.gmir ext) #[x] #[midType]
      let _ ← MatchProg.root (.gmir ext) #[inner.res[0]!] #[resType]
      return (resType, x))
    (fun (resType, x) => CreateProg.operation (.gmir ext) #[x] #[resType])
    (fun op => op)

/-! ### bitreverse_shift -/

/-- `bitreverse ((bitreverse x) shift y)` → `x opposite y`, for `(shift, opposite)` =
    `(g_shl, g_lshr)` or `(g_lshr, g_shl)`. -/
@[gmir_pattern]
def bitreverse_shift_pattern (shift opposite : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let amountType ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value amountType
      let inner ← MatchProg.operation (.gmir .g_bitreverse) #[x] #[type]
      let shiftOp ← MatchProg.operation (.gmir shift) #[inner.res[0]!, y] #[type]
      let _ ← MatchProg.root (.gmir .g_bitreverse) #[shiftOp.res[0]!] #[type]
      return (type, x, y))
    (fun (type, x, y) => CreateProg.operation (.gmir opposite) #[x, y] #[type])
    (fun op => op)

/-- Match the funnel shift `fsh x, y, amt` whose amount `amt` is a `g_constant`, returning `x`, `y`,
    the amount's type and properties, and the result type. The result has the type of `x`, as in
    LLVM: the funnel shift takes its amount modulo that width. -/
@[gmir_pattern]
def matchFunnelShiftConstAmt (fsh : GMIR) :
    MatchProg.Builder (Handle OpCode .value × Handle OpCode .value ×
      Handle OpCode .type × Handle OpCode (.prop (.gmir .g_constant)) ×
      Handle OpCode .type) := do
  let xType ← MatchProg.type (Attr := TypeAttr)
  let x ← MatchProg.value xType
  let yType ← MatchProg.type (Attr := TypeAttr)
  let y ← MatchProg.value yType
  let amtType ← MatchProg.type (Attr := TypeAttr)
  let amt ← matchConstant amtType
  let _ ← MatchProg.root (.gmir fsh) #[x, y, amt.res[0]!] #[xType]
  return (x, y, amtType, amt.properties, xType)

/-! ### funnel_shift_{right,left}_zero :  fshr x, y, 0 → y ,  fshl x, y, 0 → x -/

/-- `fsh x, y, 0` -> `y` if `keepRight`, and `x` otherwise. -/
@[gmir_pattern]
def funnel_shift_zero_pattern (fsh : GMIR) (keepRight : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let (x, y, _, amtProps, _) ← matchFunnelShiftConstAmt fsh
      MatchProg.matchNative amtProps fun props => props.bits = 0
      return if keepRight then y else x)
    pure
    (fun kept => kept)

def funnel_shift_right_zero : CompiledPattern OpCode :=
  (funnel_shift_zero_pattern .g_fshr true).compile

def funnel_shift_left_zero : CompiledPattern OpCode :=
  (funnel_shift_zero_pattern .g_fshl false).compile

/-! ### funnel_shift_overshift :  fshl/fshr x, y, C → fshl/fshr x, y, (C % bw)   (C ≥ bw)

  A funnel shift amount is taken modulo the bit-width, so an over-large constant
  amount is reduced to its residue. -/

/-- The properties of the amount `C % bw` that replaces the unsigned constant amount `C` of a funnel
    shift of type `type` (with `bw` its width), if `C ≥ bw`. -/
def overshiftAmount? (props : GMIRConstantProperties) (type : TypeAttr) :
    Option GMIRConstantProperties := do
  let c := props.bits.toNat
  let .integerType aty := type.val | none
  let bw := aty.bitwidth
  if c < bw then none
  return { value := .ofInt (c % bw : Nat) props.value.type }

@[gmir_pattern]
def funnel_shift_overshift_pattern (fsh : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let (x, y, amtType, amtProps, resultType) ← matchFunnelShiftConstAmt fsh
      MatchProg.matchNative (amtProps, resultType)
        fun (props, type) => (overshiftAmount? props type).isSome
      return (x, y, amtType, amtProps, resultType))
    (fun (x, y, amtType, amtProps, resultType) => do
      let newAmtProps ← CreateProg.applyNative
          (Outputs := Handle OpCode (.prop (.gmir .g_constant))) (amtProps, resultType)
          fun (props, type) => overshiftAmount? props type
      let newAmt ← CreateProg.operation (.gmir .g_constant) #[] #[amtType] newAmtProps
      CreateProg.operation (.gmir fsh) #[x, y, newAmt.res[0]!] #[resultType])
    (fun op => op)

def funnel_shift_overshift_l : CompiledPattern OpCode :=
  (funnel_shift_overshift_pattern .g_fshl).compile

def funnel_shift_overshift_r : CompiledPattern OpCode :=
  (funnel_shift_overshift_pattern .g_fshr).compile

/-! ### funnel_shift_or_shift_to_funnel_shift_{left,right}

  `(fshl x, z, y) | (shl x, y) → fshl x, z, y` and the mirror
  `(fshr z, x, y) | (lshr x, y) → fshr z, x, y`. The plain shift is subsumed by
  the funnel shift that already produces the wanted bits, so the OR collapses to
  the existing funnel-shift value. G_OR is commutative: both operand orders are
  handled. -/

/-- `or (fsh …) (shift x, y)` (or `or (shift x, y) (fsh …)` unless `fshFirst`) -> `fsh …`, where
    `fsh` is `fshl x, z, y` if `left` and `fshr z, x, y` otherwise. -/
@[gmir_pattern]
def funnel_shift_or_shift_pattern (fsh shift : GMIR) (left fshFirst : Bool) :
    Pattern OpCode :=
  Pattern.Builder
    (do
      let xType ← matchLegalInt
      let x ← MatchProg.value xType
      let yType ← matchLegalInt
      let y ← MatchProg.value yType
      let zType ← matchLegalInt
      let z ← MatchProg.value zType
      let fshType ← matchLegalInt
      let fshOp ← MatchProg.operation (.gmir fsh)
        (if left then #[x, z, y] else #[z, x, y]) #[fshType]
      let shiftType ← matchLegalInt
      let shiftOp ← MatchProg.operation (.gmir shift) #[x, y] #[shiftType]
      let orType ← matchLegalInt
      let _ ← MatchProg.root (.gmir .g_or)
        (if fshFirst then #[fshOp.res[0]!, shiftOp.res[0]!] else #[shiftOp.res[0]!, fshOp.res[0]!])
        #[orType]
      return fshOp.res[0]!)
    pure
    (fun kept => kept)

/-- Tries the funnel shift as the first `or` operand, then as the second. -/
def funnel_shift_or_shift_to_funnel_shift_left : CompiledPattern OpCode :=
  ⟨RewritePattern.GreedyRewritePattern <| #[
    (funnel_shift_or_shift_pattern .g_fshl .g_shl true true).compile,
    (funnel_shift_or_shift_pattern .g_fshl .g_shl true false).compile].map (·.run)⟩

/-- Tries the funnel shift as the first `or` operand, then as the second. -/
def funnel_shift_or_shift_to_funnel_shift_right : CompiledPattern OpCode :=
  ⟨RewritePattern.GreedyRewritePattern <| #[
    (funnel_shift_or_shift_pattern .g_fshr .g_lshr false true).compile,
    (funnel_shift_or_shift_pattern .g_fshr .g_lshr false false).compile].map (·.run)⟩

/-! ### Power-of-two strength reductions -/

/-- `udiv x, 2^k` → `lshr x, k`, with the divisor read as an unsigned integer. Unlike LLVM, which
    keeps an `exact` division as an `exact` shift, the `exact` flag is dropped for simplicity, as in
    `sdiv_exact_by_pow2_pattern`.
    https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L6171-L6183 -/
@[gmir_pattern]
def udiv_by_pow2_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value type
      let c ← matchConstant type (·.ulog2?.isSome)
      let _ ← MatchProg.root (.gmir .g_udiv) #[x, c.res[0]!] #[type]
      return (type, x, c.properties))
    (fun (type, x, c) => do
      let k ← createConstantWith type c fun c => c.ulog2?.get!
      CreateProg.operation (.gmir .g_lshr) #[x, k.res[0]!] #[type])
    (fun op => op)

/--
`sdiv exact x, ±2^k` → `ashr x, k`, negated for `-2^k`: an exact division needs no rounding. Unlike
LLVM, the `exact` flag is dropped for simplicity, as in `udiv_by_pow2_pattern`.
https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L5997-L6018
-/
@[gmir_pattern]
def sdiv_exact_by_pow2_pattern (negative : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value type
      let c ← matchConstant type fun c => c.slog2?.any (·.2 == negative)
      let _ ← MatchProg.root (.gmir .g_sdiv) #[x, c.res[0]!] #[type] (·.exact)
      return (type, x, c.properties))
    (fun (type, x, c) => do
      let k ← createConstantWith type c fun c => c.slog2?.get!.1
      let quotient ← CreateProg.operation (.gmir .g_ashr) #[x, k.res[0]!] #[type]
      if negative then
        let zero ← createConstant type 0
        CreateProg.operation (.gmir .g_sub) #[zero.res[0]!, quotient.res[0]!] #[type]
      else
        pure quotient)
    (fun op => op)

/--
`sdiv x, ±2^k` (`k ≥ 1`, not `exact`) → `q`, negated for `-2^k`. A negative `x` is biased by
`2^k - 1` so that the shift rounds toward zero:
```
sign   := ashr x, w - 1
bias   := lshr sign, w - k
q      := ashr (add x, bias), k
```
https://github.com/llvm/llvm-project/blob/d9906882fc613471ab51e7185094efae893066de/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L6098-L6169
-/
@[gmir_pattern]
def sdiv_by_pow2_pattern (negative : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value type
      let c ← matchConstant type fun c => c.slog2?.any fun (k, neg) => k ≠ 0 && neg == negative
      let _ ← MatchProg.root (.gmir .g_sdiv) #[x, c.res[0]!] #[type] (!·.exact)
      return (type, x, c.properties))
    (fun (type, x, c) => do
      let width (c : GMIRConstantProperties) : Int := c.value.type.bitwidth
      let log2 (c : GMIRConstantProperties) : Int := c.slog2?.get!.1
      let signAmount ← createConstantWith type c fun c => width c - 1
      let sign ← CreateProg.operation (.gmir .g_ashr) #[x, signAmount.res[0]!] #[type]
      let biasAmount ← createConstantWith type c fun c => width c - log2 c
      let bias ← CreateProg.operation (.gmir .g_lshr) #[sign.res[0]!, biasAmount.res[0]!] #[type]
      let biased ← CreateProg.operation (.gmir .g_add) #[x, bias.res[0]!] #[type]
      let k ← createConstantWith type c log2
      let quotient ← CreateProg.operation (.gmir .g_ashr) #[biased.res[0]!, k.res[0]!] #[type]
      if negative then
        let zero ← createConstant type 0
        CreateProg.operation (.gmir .g_sub) #[zero.res[0]!, quotient.res[0]!] #[type]
      else
        pure quotient)
    (fun op => op)

/-- `x * 2^k` → `x << k`. Both overflow in the same cases, so the flags carry over. -/
@[gmir_pattern]
def mul_to_shl_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let c ← matchConstant type (·.log2?.isSome)
      let root ← MatchProg.root (.gmir .g_mul) #[x, c.res[0]!] #[type]
      return (type, x, c.properties, root.properties))
    (fun (type, x, c, mulProps) => do
      let k ← createConstantWith type c fun c => c.log2?.get!
      let shlProps ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_shl)))
          mulProps fun props => some { nsw := props.nsw, nuw := props.nuw }
      CreateProg.operation (.gmir .g_shl) #[x, k.res[0]!] #[type] shlProps)
    (fun op => op)

/-- `urem x, 2^k` → `x & (2^k - 1)`. -/
@[gmir_pattern]
def urem_pow2_to_mask_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let x ← MatchProg.value type
      let c ← matchConstant type (·.log2?.isSome)
      let _ ← MatchProg.root (.gmir .g_urem) #[x, c.res[0]!] #[type]
      return (type, x, c.properties))
    (fun (type, x, c) => do
      let mask ← createConstantWith type c fun c => c.bits.toInt - 1
      CreateProg.operation (.gmir .g_and) #[x, mask.res[0]!] #[type])
    (fun op => op)

/-! ### constant_fold_binops -/

/-- `c₁ op c₂` → the constant `fold c₁ c₂`, with both constants read as signed integers. -/
@[gmir_pattern]
def constant_fold_binop_pattern (opcode : GMIR) (fold : Int → Int → Int) : Pattern OpCode :=
/-- `c₁ op c₂` → the constant `fold c₁ c₂`, at the width of the constants. -/
def constant_fold_binop_pattern (opcode : GMIR)
    (fold : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let c₁ ← matchConstant type
      let c₂ ← matchConstant type
      let _ ← MatchProg.root (.gmir opcode) #[c₁.res[0]!, c₂.res[0]!] #[type]
      return (type, c₁.properties, c₂.properties))
    (fun (type, c₁, c₂) =>
      createConstantWith type (c₁, c₂) fun (c₁, c₂) => (fold c₁.bits (c₂.bits.setWidth _)).toInt)
    (fun op => op)

/-! ### select_combines

A `g_select` condition wider than `i1` is true when it is nonzero (see `GMIR.selectNonzero`). LLVM's
`select_not`, which reads the condition as an `i1` boolean, is not ported: RV64 legalizes `g_select`
only with an `s64` condition, so it could never fire after legalization. `match_selects` reads it
the same way, so its `tryFoldSelectOfConstants` runs before legalization, in
`selectOfConstantsCombines`; its `tryFoldBoolSelectToLogic` is not ported.
-/

/-- `c ? x : x` → `x`. -/
@[gmir_pattern]
def select_same_val_pattern : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let condType ← matchLegalInt
      let c ← MatchProg.value condType
      let x ← MatchProg.value type
      let _ ← MatchProg.root (.gmir .g_select) #[c, x, x] #[type]
      return x)
    pure (fun x => x)

/-- `c ? x : y` → `x` for a nonzero constant `c` when `nonzero` is set, and `0 ? x : y` → `y`
    otherwise. -/
@[gmir_pattern]
def select_constant_cmp_pattern (nonzero : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let condType ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let c ← matchConstant condType fun c => (c.bits != 0) == nonzero
      let _ ← MatchProg.root (.gmir .g_select) #[c.res[0]!, x, y] #[type]
      return if nonzero then x else y)
    pure (fun v => v)

/-- `(icmp pred x, y) ? x : y` → `minmax x, y`, if `minmax` is legal for the type. -/
@[gmir_pattern]
def select_to_iminmax_pattern (info : LegalizerInfo) (pred : Data.LLVM.IntPred) (minmax : GMIR) :
    Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let condType ← matchLegalInt
      let x ← MatchProg.value type
      let y ← MatchProg.value type
      let icmp ← MatchProg.operation (.gmir .g_icmp) #[x, y] #[condType] (·.predicate = pred)
      let _ ← MatchProg.root (.gmir .g_select) #[icmp.res[0]!, x, y] #[type]
      MatchProg.matchNative type fun type =>
        info.isLegal minmax #[type] (default : propertiesOf minmax)
      return (type, x, y))
    (fun (type, x, y) => CreateProg.operation (.gmir minmax) #[x, y] #[type])
    (fun op => op)

/-- `cast (c ? x : y)` → `c ? (cast x) : (cast y)` for `cast` ∈ {`g_zext`, `g_trunc`}, if the new
    `g_select` is legal. As in LLVM, the new casts get no flags. Unlike LLVM, the `g_select` may
    have other uses. -/
@[gmir_pattern]
def select_of_cast_pattern (info : LegalizerInfo) (cast : GMIR) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let srcType ← matchLegalInt
      let condType ← matchLegalInt
      let c ← MatchProg.value condType
      let x ← MatchProg.value srcType
      let y ← MatchProg.value srcType
      let select ← MatchProg.operation (.gmir .g_select) #[c, x, y] #[srcType]
      let _ ← MatchProg.root (.gmir cast) #[select.res[0]!] #[type]
      MatchProg.matchNative (type, condType) fun (type, condType) =>
        info.isLegal .g_select #[type, condType] ()
      return (type, c, x, y))
    (fun (type, c, x, y) => do
      let castX ← CreateProg.operation (.gmir cast) #[x] #[type]
      let castY ← CreateProg.operation (.gmir cast) #[y] #[type]
      CreateProg.operation (.gmir .g_select) #[c, castX.res[0]!, castY.res[0]!] #[type])
    (fun op => op)

/-- The select patterns, which take the `LegalizerInfo` of the target. -/
def selectPatterns (info : LegalizerInfo) : Array (Pattern OpCode) :=
  #[select_same_val_pattern, select_constant_cmp_pattern true, select_constant_cmp_pattern false] ++
  #[(Data.LLVM.IntPred.ugt, GMIR.g_umax), (.uge, .g_umax), (.sgt, .g_smax), (.sge, .g_smax),
    (.ult, .g_umin), (.ule, .g_umin), (.slt, .g_smin), (.sle, .g_smin)].map
      (fun (pred, minmax) => select_to_iminmax_pattern info pred minmax) ++
  #[select_of_cast_pattern info .g_zext, select_of_cast_pattern info .g_trunc]

/-- The select combines, which take the `LegalizerInfo` of the target. -/
def selectCombines (info : LegalizerInfo) : Array (CompiledPattern OpCode) :=
  (selectPatterns info).map (·.compile)

/-! ### match_selects : `tryFoldSelectOfConstants`

A `g_select` of two constants on an `i1` condition becomes arithmetic on the condition, as in LLVM's
`CombinerHelper::tryFoldSelectOfConstants`, in the same order:
https://github.com/llvm/llvm-project/blob/027da639d255a4990d0d83262a5f66c0628a1438/llvm/lib/CodeGen/GlobalISel/CombinerHelper.cpp#L7212-L7358

These combines only run before legalization: the legalizer widens the condition to `s64`. Unlike
LLVM, whose `buildZExtOrTrunc` can make a copy, they skip `i1` values, which a `g_zext` of the
condition could not produce, and values wider than 64 bits, whose extensions the RV64 legalizer does
not lower.
-/

/-- The `g_xor` of the `i1` value `c` with all ones, as LLVM's `MachineIRBuilder::buildNot`. -/
@[gmir_pattern]
def createNot (type : Handle OpCode .type) (c : Handle OpCode .value) :
    CreateProg.Builder CreatedOpHandle := do
  let ones ← createConstant type (-1)
  CreateProg.operation (.gmir .g_xor) #[c, ones.res[0]!] #[type]

/-- What the select of constants rewrites read: the type of the values, the type of the condition,
    the condition, the constant false value, and the properties of the true and false constants. -/
abbrev SelectOfConstants :=
  Handle OpCode .type × Handle OpCode .type × Handle OpCode .value × Handle OpCode .value ×
    Handle OpCode (.prop (.gmir .g_constant)) × Handle OpCode (.prop (.gmir .g_constant))

/-- `c ? T : F` → `rewrite`, for an `i1` condition `c` and constants `T` and `F` of a type of at
    most 64 bits and wider than `i1`, when `pred T F` holds. -/
@[gmir_pattern]
def select_of_constants_pattern
    (pred : GMIRConstantProperties → GMIRConstantProperties → Bool)
    (rewrite : SelectOfConstants → CreateProg.Builder CreatedOpHandle) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt (1 < ·.bitwidth)
      let condType ← MatchProg.type (Attr := IntegerType) (·.bitwidth = 1)
      let c ← MatchProg.value condType
      let t ← matchConstant type
      let f ← matchConstant type
      let _ ← MatchProg.root (.gmir .g_select) #[c, t.res[0]!, f.res[0]!] #[type]
      MatchProg.matchNative (t.properties, f.properties) fun (t, f) => pred t f
      return (type, condType, c, f.res[0]!, t.properties, f.properties))
    rewrite
    (fun op => op)

/-- `k` when the constant is `2^k`, read as an unsigned integer. -/
@[gmir_pattern]
def createLog2 (type : Handle OpCode .type) (c : Handle OpCode (.prop (.gmir .g_constant))) :
    CreateProg.Builder CreatedOpHandle :=
  createConstantWith type c fun c => c.ulog2?.get!

/-- `c ? 1 : 0` → `zext c` -/
@[gmir_pattern]
def select_one_zero_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isOne && f.isZero)
    fun (type, _, c, _, _, _) => CreateProg.operation (.gmir .g_zext) #[c] #[type]

/-- `c ? -1 : 0` → `sext c` -/
@[gmir_pattern]
def select_allOnes_zero_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isAllOnes && f.isZero)
    fun (type, _, c, _, _, _) => CreateProg.operation (.gmir .g_sext) #[c] #[type]

/-- `c ? 0 : 1` → `zext (not c)` -/
@[gmir_pattern]
def select_zero_one_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isZero && f.isOne)
    fun (type, condType, c, _, _, _) => do
      let notC ← createNot condType c
      CreateProg.operation (.gmir .g_zext) #[notC.res[0]!] #[type]

/-- `c ? 0 : -1` → `sext (not c)` -/
@[gmir_pattern]
def select_zero_allOnes_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isZero && f.isAllOnes)
    fun (type, condType, c, _, _, _) => do
      let notC ← createNot condType c
      CreateProg.operation (.gmir .g_sext) #[notC.res[0]!] #[type]

/-- `c ? C : C - 1` → `add (zext c), C - 1` -/
@[gmir_pattern]
def select_succ_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isOffsetOf f 1)
    fun (type, _, c, f, _, _) => do
      let ext ← CreateProg.operation (.gmir .g_zext) #[c] #[type]
      CreateProg.operation (.gmir .g_add) #[ext.res[0]!, f] #[type]

/-- `c ? C : C + 1` → `add (sext c), C + 1` -/
@[gmir_pattern]
def select_pred_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isOffsetOf f (-1))
    fun (type, _, c, f, _, _) => do
      let ext ← CreateProg.operation (.gmir .g_sext) #[c] #[type]
      CreateProg.operation (.gmir .g_add) #[ext.res[0]!, f] #[type]

/-- `c ? 2^k : 0` → `shl (zext c), k` -/
@[gmir_pattern]
def select_pow2_zero_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.ulog2?.isSome && f.isZero)
    fun (type, _, c, _, t, _) => do
      let ext ← CreateProg.operation (.gmir .g_zext) #[c] #[type]
      let k ← createLog2 type t
      CreateProg.operation (.gmir .g_shl) #[ext.res[0]!, k.res[0]!] #[type]

/-- `c ? 0 : 2^k` → `shl (zext (not c)), k` -/
@[gmir_pattern]
def select_zero_pow2_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t f => t.isZero && f.ulog2?.isSome)
    fun (type, condType, c, _, _, f) => do
      let notC ← createNot condType c
      let ext ← CreateProg.operation (.gmir .g_zext) #[notC.res[0]!] #[type]
      let k ← createLog2 type f
      CreateProg.operation (.gmir .g_shl) #[ext.res[0]!, k.res[0]!] #[type]

/-- `c ? -1 : C` → `or (sext c), C` -/
@[gmir_pattern]
def select_allOnes_const_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun t _ => t.isAllOnes)
    fun (type, _, c, f, _, _) => do
      let ext ← CreateProg.operation (.gmir .g_sext) #[c] #[type]
      CreateProg.operation (.gmir .g_or) #[ext.res[0]!, f] #[type]

/-- `c ? C : -1` → `or (sext (not c)), C` -/
@[gmir_pattern]
def select_const_allOnes_pattern : Pattern OpCode :=
  select_of_constants_pattern (fun _ f => f.isAllOnes)
    fun (type, condType, c, _, t, _) => do
      let notC ← createNot condType c
      let ext ← CreateProg.operation (.gmir .g_sext) #[notC.res[0]!] #[type]
      let constant ← createConstantWith type t fun t => t.value.value
      CreateProg.operation (.gmir .g_or) #[ext.res[0]!, constant.res[0]!] #[type]

/-- The patterns of `tryFoldSelectOfConstants`, in LLVM's order. The patterns overlap: for example,
/-- The combines of `tryFoldSelectOfConstants`, in LLVM's order. The patterns overlap: for example,
    `c ? 1 : 0` also has the form `c ? C : C - 1`, and the first match wins. -/
def selectOfConstantsPatterns : Array (Pattern OpCode) := #[
  select_one_zero_pattern,
  select_allOnes_zero_pattern,
  select_zero_one_pattern,
  select_zero_allOnes_pattern,
  select_succ_pattern,
  select_pred_pattern,
  select_pow2_zero_pattern,
  select_zero_pow2_pattern,
  select_allOnes_const_pattern,
  select_const_allOnes_pattern]

/-- The combines of `tryFoldSelectOfConstants`, in LLVM's order. -/
def selectOfConstantsCombines : Array (CompiledPattern OpCode) :=
  selectOfConstantsPatterns.map (·.compile)

/-! ### Selects of a binary operation on the other arm

`c ? (op x, K) : x` becomes `op x, (c ? K : 0)`, where `0` leaves `x` unchanged for every `op` here.
The inner `g_select` has two constant arms, which `selectOfConstantsCombines` then usually turns
into arithmetic on the condition. This is LLVM's `tryFoldSelectIntoOp`, from SelectionDAG, since
GlobalISel has no such combine:
https://github.com/llvm/llvm-project/blob/027da639d255a4990d0d83262a5f66c0628a1438/llvm/lib/Target/RISCV/RISCVISelLowering.cpp#L24055-L24105

Unlike LLVM, these combines:
- only fold a constant `K` on the right of `op`, which is where instcombine leaves it;
- have no one-use check: when `op x, K` has other uses it stays, and
  the select is replaced by arithmetic that is no longer than the `czero` sequence it avoids;
- do not fold `g_umin`, `g_umax`, `g_rotl` or `g_rotr`.

The flags of `op` are dropped: they constrain `x` and `K` only when `c` holds, and the new operation
also runs when it does not.
-/

/-- `c ? (op x, K) : x` → `op x, (c ? K : 0)`, and with the arms of the `g_select` exchanged when
    `swapped` is set, `c ? x : (op x, K)` → `op x, (c ? 0 : K)`. The values are not `i0`, where a
    shift by the created `0` is out of range. -/
@[gmir_pattern]
def select_into_binop_pattern (opcode : GMIR) (swapped : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt (0 < ·.bitwidth)
      let condType ← MatchProg.type (Attr := IntegerType) (·.bitwidth = 1)
      let c ← MatchProg.value condType
      let x ← MatchProg.value type
      let k ← matchConstant type
      let op ← MatchProg.operation (.gmir opcode) #[x, k.res[0]!] #[type]
      let arms := if swapped then #[c, x, op.res[0]!] else #[c, op.res[0]!, x]
      let _ ← MatchProg.root (.gmir .g_select) arms #[type]
      return (type, c, x, k.res[0]!))
    (fun (type, c, x, k) => do
      let zero ← createConstant type 0
      let arms := if swapped then #[c, zero.res[0]!, k] else #[c, k, zero.res[0]!]
      let select ← CreateProg.operation (.gmir .g_select) arms #[type]
      CreateProg.operation (.gmir opcode) #[x, select.res[0]!] #[type])
    (fun op => op)

/-- The patterns of `select_into_binop_pattern`. -/
def selectIntoBinopPatterns : Array (Pattern OpCode) :=
  #[GMIR.g_shl, .g_lshr, .g_ashr, .g_sub, .g_add, .g_or, .g_xor].flatMap fun opcode =>
    #[false, true].map (select_into_binop_pattern opcode ·)

/-- The combines of `select_into_binop_pattern`. -/
def selectIntoBinopCombines : Array (CompiledPattern OpCode) :=
  selectIntoBinopPatterns.map (·.compile)

/-! ### Combine list -/

/-- The patterns above, in the order the combiner tries them. -/
def combinePatterns : Array (Pattern OpCode) :=
  (#[GMIR.g_shl, .g_lshr, .g_ashr, .g_and].flatMap fun hand =>
      #[GMIR.g_and, .g_or, .g_xor].map (hoist_logic_op_pattern · hand)) ++
  #[sub_add_reg_x_add_y_sub_y_pattern, sub_add_reg_x_add_y_sub_x_pattern,
    sub_add_reg_negate_pattern false, sub_add_reg_negate_pattern true,
    xor_of_and_with_same_reg_pattern, trunc_of_ext_pattern .g_zext,
    add_shift_pattern false, add_shift_pattern true,
    /- `ptr_add_immed_chain` must come before `reassoc_ptradd_inner_lhs`: on two constant offsets,
       the latter only swaps them and would loop. -/
    ptr_add_immed_chain_pattern, reassoc_ptradd_inner_lhs_pattern,
    reassoc_ptradd_inner_rhs_pattern] ++
  (#[GMIR.g_add, .g_sub, .g_xor].flatMap fun opcode =>
      #[Data.LLVM.IntPred.eq, .ne].map (redundant_binop_in_equality_pattern opcode ·)) ++
  #[not_cmp_fold_pattern .eq .ne, not_cmp_fold_pattern .ne .eq,
    not_cmp_fold_pattern .ugt .ule, not_cmp_fold_pattern .uge .ult,
    not_cmp_fold_pattern .ult .uge, not_cmp_fold_pattern .ule .ugt,
    not_cmp_fold_pattern .sgt .sle, not_cmp_fold_pattern .sge .slt,
    not_cmp_fold_pattern .slt .sge, not_cmp_fold_pattern .sle .sgt,
    double_icmp_zero_pattern .g_and .eq, double_icmp_zero_pattern .g_or .ne,
    NotAPlusNegOne_pattern, sub_one_from_sub_pattern,
    APlusC1MinusC2_pattern, C2MinusAPlusC1_pattern, AMinusC1MinusC2_pattern,
    C1MinusAMinusC2_pattern, AMinusC1PlusC2_pattern,
    or_and_xor_to_xor_or_pattern .g_or .g_and, or_and_xor_to_xor_or_pattern .g_and .g_or,
    combine_or_of_and_pattern true true, combine_or_of_and_pattern true false,
    combine_or_of_and_pattern false true, combine_or_of_and_pattern false false,
    AMinusBMinusC_pattern] ++
  #[GMIR.g_shl, .g_lshr, .g_ashr, .g_mul].map binop_left_to_zero_pattern ++
  #[simplify_neg_minmax_pattern .g_smax .g_smin, simplify_neg_minmax_pattern .g_umax .g_umin,
    simplify_neg_minmax_pattern .g_smin .g_smax, simplify_neg_minmax_pattern .g_umin .g_umax,
    trunc_of_ext_pattern .g_sext, ext_of_ext_pattern .g_zext, ext_of_ext_pattern .g_sext,
    sub_of_mul_const_pattern, canonicalize_icmp_pattern,
    bitreverse_shift_pattern .g_shl .g_lshr, bitreverse_shift_pattern .g_lshr .g_shl,
    udiv_by_pow2_pattern, mul_to_shl_pattern, urem_pow2_to_mask_pattern] ++
  #[constant_fold_binop_pattern .g_add (· + ·), constant_fold_binop_pattern .g_sub (· - ·),
    constant_fold_binop_pattern .g_mul (· * ·),
    constant_fold_binop_pattern .g_smin fun a b => if a.sle b then a else b,
    constant_fold_binop_pattern .g_smax fun a b => if a.sle b then b else a,
    constant_fold_binop_pattern .g_shl (· <<< ·)] ++
  #[sub_minus_one_pattern] ++
  #[GMIR.g_sub, .g_add, .g_or, .g_xor, .g_shl, .g_ashr, .g_lshr, .g_ptr_add].map
    right_identity_zero_pattern ++
  #[right_identity_one_int_pattern, binop_same_val_pattern .g_and, binop_same_val_pattern .g_or,
    same_val_zero_pattern .g_sub, same_val_zero_pattern .g_xor, binop_right_to_zero_pattern,
    mul_by_neg_one_pattern, or_and_xor_to_or_pattern .g_or .g_and,
    or_and_xor_to_or_pattern .g_and .g_or, add_sub_reg_0_pattern, add_sub_reg_1_pattern,
    APlusBMinusCMinusB_pattern, AMinusBMinusCMinusC_pattern, ZeroMinusAPlusB_pattern,
    APlusZeroMinusB_pattern, AMinusBPlusCMinusA_pattern, AMinusBPlusBMinusC_pattern,
    APlusBMinusAPlusC_pattern true, APlusBMinusAPlusC_pattern false, AMinusZeroMinusB_pattern,
    AMinusBMinusA_pattern]

/-- The combines above, in the order the combiner tries them. -/
def combines : Array (CompiledPattern OpCode) :=
  combinePatterns.map (·.compile)

/-- The patterns that run before RISC-V 64 legalization. -/
def preLegalizerPatterns : Array (Pattern OpCode) :=
  #[udiv_by_pow2_pattern] ++
    (#[false, true].flatMap fun negative =>
      #[sdiv_exact_by_pow2_pattern negative, sdiv_by_pow2_pattern negative]) ++
  selectOfConstantsPatterns ++ selectIntoBinopPatterns ++
  #[funnel_shift_zero_pattern .g_fshr true, funnel_shift_zero_pattern .g_fshl false,
    funnel_shift_overshift_pattern .g_fshl, funnel_shift_overshift_pattern .g_fshr,
    funnel_shift_or_shift_pattern .g_fshl .g_shl true true,
    funnel_shift_or_shift_pattern .g_fshl .g_shl true false,
    funnel_shift_or_shift_pattern .g_fshr .g_lshr false true,
    funnel_shift_or_shift_pattern .g_fshr .g_lshr false false]

/-- The combines that run before RISC-V 64 legalization. -/
def preLegalizerCombines : Array (CompiledPattern OpCode) :=
  preLegalizerPatterns.map (·.compile)

end

end Veir
