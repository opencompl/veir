module

public import Veir.PatternRewriter.Puddle.Definitions
import Veir.Passes.Legalization.LegalizerHelper
import Veir.PatternRewriter.Puddle.Builders
import Veir.Passes.GlobalISel.MachineIRBuilder

/-!
# Legalization Artifact Combiner

This file implements, as Puddle patterns, the combines that clean up artifacts such as `g_trunc` and
`g_[zsa]ext`, which legalization creates to make the types match.

Also see:
https://github.com/llvm/llvm-project/blob/main/llvm/include/llvm/CodeGen/GlobalISel/LegalizationArtifactCombiner.h
-/

namespace Veir

open Puddle

/--
Matches `extOpcode (g_trunc x)` where the type of `x` and the result type satisfy `relation`, and
the width of the truncated type satisfies `narrowWidth`.
Returns `x`, the truncated type and the result type.
-/
def matchExtOfTrunc (extOpcode : GMIR) (relation : IntegerType → IntegerType → Bool)
    (narrowWidth : Nat → Bool := fun _ => true)
    (truncPred : NswNuwProperties → Bool := fun _ => true) :
    MatchProg.Builder (Handle OpCode .value × Handle OpCode .type × Handle OpCode .type) := do
  let srcType ← MatchProg.type (Attr := IntegerType)
  let x ← MatchProg.value srcType
  let narrowType ← MatchProg.type (Attr := IntegerType) (narrowWidth ·.bitwidth)
  let trunc ← MatchProg.operation (.gmir .g_trunc) #[x] #[narrowType] truncPred
  let type ← MatchProg.type (Attr := IntegerType)
  MatchProg.matchNative (srcType, type) fun (srcType, type) =>
    match srcType.val, type.val with
    | .integerType srcType, .integerType type => relation srcType type
    | _, _ => false
  let _ ← MatchProg.root (.gmir extOpcode) #[trunc.res[0]!] #[type]
  return (x, narrowType, type)

/-- Combines `g_anyext (g_trunc x)` to `x` when both have the same type. -/
def combineAnyExtOfTruncSame : Pattern OpCode :=
  Pattern.Builder (matchExtOfTrunc .g_anyext (· = ·)) pure (fun (x, _, _) => x)

/--
Combines `g_sext (g_trunc nsw x)` (`g_zext (g_trunc nuw x)` when `signed` is false) to `x`
when the extension restores its type. The truncation is poison if the corresponding
extension would not recover `x`, so replacing the round trip by `x` is a refinement.
-/
def combineExtOfTruncNoWrap (signed : Bool) : Pattern OpCode :=
  Pattern.Builder
    (matchExtOfTrunc (if signed then .g_sext else .g_zext) (· = ·)
      (truncPred := fun props => if signed then props.nsw else props.nuw))
    pure (fun (x, _, _) => x)

/--
Combines `g_anyext (g_trunc x)` to `castOpcode x` when the type of `x` and the result type satisfy
`relation`, as LLVM's `buildAnyExtOrTrunc`.
-/
def combineAnyExtOfTruncToCast (castOpcode : GMIR) (relation : IntegerType → IntegerType → Bool) :
    Pattern OpCode :=
  Pattern.Builder (matchExtOfTrunc .g_anyext relation)
    (fun (x, _, type) => do
      let props ← CreateProg.property (.gmir castOpcode) default
      CreateProg.operation (.gmir castOpcode) #[x] #[type] props)
    (fun cast => cast)

/--
Matches `extOpcode (g_trunc x)` where `x` has the result type, or a wider one when `trunc` is set,
and the width of the truncated type satisfies `narrowWidth`.
Returns `x`, the truncated type and the result type.
-/
def extOfTruncSource (extOpcode : GMIR) (trunc : Bool) (narrowWidth : Nat → Bool := fun _ => true) :
    MatchProg.Builder (Handle OpCode .value × Handle OpCode .type × Handle OpCode .type) :=
  matchExtOfTrunc extOpcode (if trunc then (·.bitwidth > ·.bitwidth) else (· = ·)) narrowWidth

/--
`x` as a value of `type`: itself, or its `g_trunc` when `trunc` is set, as LLVM's
`buildAnyExtOrTrunc`.
-/
def truncSource (trunc : Bool) (x : Handle OpCode .value) (type : Handle OpCode .type) :
    CreateProg.Builder (Handle OpCode .value) := do
  if !trunc then return x
  let op ← CreateProg.operation (.gmir .g_trunc) #[x] #[type]
  return op.res[0]!

/--
Combines `g_sext (g_trunc x)` to a `g_sext_inreg` of `x` with the width of the `g_trunc`, as LLVM's
`tryCombineSExt`. When `trunc` is set, `x` is wider than the `g_sext` and is truncated to its type.
The width of the `g_trunc` is passed as a 64-bit `g_sext_inreg` size, so it must fit one.
-/
def combineSExtOfTrunc (trunc : Bool) : Pattern OpCode :=
  Pattern.Builder (extOfTruncSource .g_sext trunc (· < 2 ^ 64))
    (fun (x, narrowType, type) => do
      let x ← truncSource trunc x type
      createSextInReg x narrowType type)
    (fun op => op)

/--
Combines `g_zext (g_trunc x)` to a `g_and` of `x` with the mask of the width of the `g_trunc`, as
LLVM's `tryCombineZExt`. When `trunc` is set, `x` is wider than the `g_zext` and is truncated to its
type.
-/
def combineZExtOfTrunc (trunc : Bool) : Pattern OpCode :=
  Pattern.Builder (extOfTruncSource .g_zext trunc)
    (fun (x, narrowType, type) => do
      let x ← truncSource trunc x type
      let mask ← widthConstant narrowType type (2 ^ · - 1)
      CreateProg.operation (.gmir .g_and) #[x, mask.res[0]!] #[type])
    (fun op => op)

/-- Combines `g_anyext (g_anyext x)` to `g_anyext x`, as LLVM's `tryCombineAnyExt` does. -/
def combineAnyExtOfAnyExt : Pattern OpCode :=
  Pattern.Builder
    (do
      let srcType ← MatchProg.type (Attr := IntegerType)
      let x ← MatchProg.value srcType
      let midType ← MatchProg.type (Attr := IntegerType)
      let inner ← MatchProg.operation (.gmir .g_anyext) #[x] #[midType]
      let type ← MatchProg.type (Attr := IntegerType)
      let _ ← MatchProg.root (.gmir .g_anyext) #[inner.res[0]!] #[type]
      return (x, type))
    (fun (x, type) => CreateProg.operation (.gmir .g_anyext) #[x] #[type])
    (fun ext => ext)

/--
Combines `g_zext (g_trunc (g_icmp lhs rhs))` to the `g_icmp` when it has the type of the `g_zext`.
A `g_icmp` yields 0 or 1, so truncating it and zero-extending it back keeps its value. LLVM's
`tryCombineZExt` finds this with known bits, which we do not have.
-/
def combineZExtOfTruncOfICmp : Pattern OpCode :=
  Pattern.Builder
    (do
      let operandType ← MatchProg.type (Attr := TypeAttr)
      let lhs ← MatchProg.value operandType
      let rhs ← MatchProg.value operandType
      let wideType ← matchLegalInt
      let icmp ← MatchProg.operation (.gmir .g_icmp) #[lhs, rhs] #[wideType]
      -- The verifier rejects `i0`, to which the truncation would drop the bit of the `g_icmp`.
      let narrowType ← matchLegalInt (0 < ·.bitwidth)
      let trunc ← MatchProg.operation (.gmir .g_trunc) #[icmp.res[0]!] #[narrowType]
      let type ← matchLegalInt
      MatchProg.matchNative (wideType, type) fun (wideType, type) =>
        match wideType.val, type.val with
        | .integerType wideType, .integerType type => wideType = type
        | _, _ => false
      let _ ← MatchProg.root (.gmir .g_zext) #[trunc.res[0]!] #[type]
      return icmp.res[0]!)
    pure (fun x => x)

/--
Combines `g_sext (g_trunc c)` (`g_zext` when `signed` is not set) of a `g_constant` `c` to `c` when
it has the type of the extension and truncating it keeps its signed (unsigned) value. LLVM's
`tryCombineSExt` elides the `G_SEXT_INREG` of `sext (trunc x)` when `x` has more sign bits than the
truncation drops, and `tryCombineZExt` the `G_AND` of `zext (trunc x)` when the dropped bits are
known zeros; both use known bits, which we do not have. The constant is the case that widening a
`g_constant` under an extended operand, such as that of a `g_icmp`, leaves behind.
-/
def combineExtOfTruncOfConstant (signed : Bool) : Pattern OpCode :=
  Pattern.Builder
    (do
      let type ← matchLegalInt
      let constant ← MatchProg.operation (.gmir .g_constant) #[] #[type]
      let narrowType ← matchLegalInt
      let trunc ← MatchProg.operation (.gmir .g_trunc) #[constant.res[0]!] #[narrowType]
      MatchProg.matchNative (type, narrowType, constant.properties) fun (type, narrowType, c) =>
        match type.val, narrowType.val with
        | .integerType type, .integerType narrowType =>
          -- The bits are read at the width of the attribute, which the verifier ties to the result.
          let width := narrowType.bitwidth
          c.value.type.bitwidth == type.bitwidth &&
          if signed then
            0 < width && -2 ^ (width - 1) ≤ c.bits.toInt && c.bits.toInt < 2 ^ (width - 1)
          else
            c.bits.toNat < 2 ^ width
        | _, _ => false
      let _ ← MatchProg.root (.gmir (if signed then .g_sext else .g_zext))
        #[trunc.res[0]!] #[type]
      return constant.res[0]!)
    pure (fun c => c)

/--
Combines `g_trunc (g_trunc x)` to `g_trunc x`. As in LLVM, the new `g_trunc` has no flags.
-/
def combineTruncOfTrunc : Pattern OpCode :=
  Pattern.Builder
    (do
      let srcType ← matchLegalInt
      let x ← MatchProg.value srcType
      let midType ← matchLegalInt
      let inner ← MatchProg.operation (.gmir .g_trunc) #[x] #[midType]
      let type ← matchLegalInt
      let _ ← MatchProg.root (.gmir .g_trunc) #[inner.res[0]!] #[type]
      return (x, type))
    (fun (x, type) => CreateProg.operation (.gmir .g_trunc) #[x] #[type])
    (fun trunc => trunc)

/--
Combines `g_unmerge_values (g_merge_values lo hi)` to `lo` and `hi`, as LLVM's
`tryCombineUnmergeValues` does.
-/
def combineUnmergeOfMerge : Pattern OpCode :=
  Pattern.Builder
    (do
      let halfType ← MatchProg.type (Attr := IntegerType)
      let lo ← MatchProg.value halfType
      let hi ← MatchProg.value halfType
      let type ← MatchProg.type (Attr := IntegerType)
      let merge ← MatchProg.operation (.gmir .g_merge_values) #[lo, hi] #[type]
      let _ ← MatchProg.root (.gmir .g_unmerge_values) #[merge.res[0]!] #[halfType, halfType]
      return #[lo, hi])
    pure
    (fun halves => halves)

public section

/--
The patterns that combine an `opcode` artifact away, in the order they are tried, as in LLVM's
`LegalizationArtifactCombiner::tryCombineInstruction`.
-/
def tryCombineInstruction : GMIR → List (Pattern OpCode)
  | .g_anyext => [
      combineAnyExtOfTruncSame,
      combineAnyExtOfTruncToCast .g_trunc (·.bitwidth > ·.bitwidth),
      combineAnyExtOfTruncToCast .g_anyext (·.bitwidth < ·.bitwidth)
      -- Unproven (`rechoosesMatchedChoice`), so not run: `, combineAnyExtOfAnyExt`
      ]
  | .g_zext => [
      -- Unproven, so not run: `combineExtOfTruncNoWrap false,`
      combineZExtOfTruncOfICmp,
      combineExtOfTruncOfConstant false,
      combineZExtOfTrunc false,
      combineZExtOfTrunc true]
  | .g_sext => [
      -- Unproven, so not run: `combineExtOfTruncNoWrap true,`
      combineExtOfTruncOfConstant true, combineSExtOfTrunc false, combineSExtOfTrunc true]
  | .g_trunc => [combineTruncOfTrunc]
  | .g_unmerge_values => [combineUnmergeOfMerge]
  | _ => []

end

end Veir
