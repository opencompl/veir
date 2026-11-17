module

public import Veir.PatternRewriter.Puddle.Builders

/-!
# Machine IR Builder

Helpers that create gMIR operations, similar to LLVM's `MachineIRBuilder`.

Also see:
https://github.com/llvm/llvm-project/blob/main/llvm/include/llvm/CodeGen/GlobalISel/MachineIRBuilder.h
-/

namespace Veir

open Puddle

public section

/-- Create a `g_constant` of `type` whose value `value` computes from the metadata `inputs`. -/
def createConstantWith {Inputs : Type} [IsMetadataTuple OpCode Inputs]
    (type : Handle OpCode .type) (inputs : Inputs)
    (value : MetadataValues OpCode Inputs → Int) : CreateProg.Builder CreatedOpHandle := do
  let props ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_constant)))
      (type, inputs) fun (type, inputs) => do
        let valueType ← match type.val with
          | .integerType type => some type
          | .llvmPointerType _ => some (IntegerType.signless 64)
          | _ => none
        return { value := .ofInt (value inputs) valueType }
  CreateProg.operation (.gmir .g_constant) #[] #[type] props

/-- Create a `g_constant` of `type` with the value `value`. -/
def createConstant (type : Handle OpCode .type) (value : Int) :
    CreateProg.Builder CreatedOpHandle :=
  createConstantWith type () fun () => value

/-- Creates the `g_constant` `value srcWidth` of type `type`, where `srcWidth` is the width of the
integer type `srcType`. -/
def widthConstant (srcType type : Handle OpCode .type) (value : Nat → Int) :
    CreateProg.Builder CreatedOpHandle :=
  createConstantWith type srcType fun srcType => value (srcType.cast? IntegerType).get!.bitwidth

/-- Creates the `g_sext_inreg` of `x` of type `type` with the width of the integer type `srcType`. -/
def createSextInReg (x : Handle OpCode .value) (srcType type : Handle OpCode .type) :
    CreateProg.Builder CreatedOpHandle := do
  let props ← CreateProg.applyNative (Outputs := Handle OpCode (.prop (.gmir .g_sext_inreg)))
      srcType fun srcType => do
        let .integerType srcType := srcType.val | none
        return { sz := BitVec.ofNat 64 srcType.bitwidth }
  CreateProg.operation (.gmir .g_sext_inreg) #[x] #[type] props

/-- The `g_xor` of the `i1` value `c` with all ones, as LLVM's `MachineIRBuilder::buildNot`. -/
def createNot (type : Handle OpCode .type) (c : Handle OpCode .value) :
    CreateProg.Builder CreatedOpHandle := do
  let ones ← createConstant type (-1)
  CreateProg.operation (.gmir .g_xor) #[c, ones.res[0]!] #[type]

/-- Sign-extend or truncate the `srcWidth`-bit `x` to the `dstWidth`-bit `type`, as LLVM's
`buildSExtOrTrunc`. -/
def createSExtOrTrunc (type : Handle OpCode .type) (x : Handle OpCode .value)
    (srcWidth dstWidth : Nat) : CreateProg.Builder (Handle OpCode .value) := do
  if srcWidth < dstWidth then
    return (← CreateProg.operation (.gmir .g_sext) #[x] #[type]).res[0]!
  if srcWidth > dstWidth then
    return (← CreateProg.operation (.gmir .g_trunc) #[x] #[type]).res[0]!
  return x

/-- `k` when the constant is `2^k`, read as an unsigned integer. -/
def createLog2 (type : Handle OpCode .type) (c : Handle OpCode (.prop (.gmir .g_constant))) :
    CreateProg.Builder CreatedOpHandle :=
  createConstantWith type c fun c => c.ulog2?.get!

end

end Veir
