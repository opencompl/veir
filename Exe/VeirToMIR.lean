import Veir.Parser.MlirParser
import Veir.Input
import Veir.MIRPrinter

/-!
  # veir2mir CLI tool

  Reads an MLIR program from a file or from standard input, whose functions
  have been lowered to the VeIR `riscv` / `riscv_cf` dialects, and prints LLVM
  pre-register-allocation MIR for all of them, targeting riscv64 Linux with
  the lp64d ABI.

  A module that is not fully lowered is rejected: the tool prints an error and
  exits with status 1 without printing any MIR. Only functions, globals and
  `llvm.module_flags` may appear at the top level of the module.
-/

open Veir.Parser
open Veir.Input
open Veir

def main (args : List String) : IO Unit := do
  match inputSourceOfArgs args with
  | .error errMsg =>
    IO.eprintln errMsg
    IO.eprintln "Usage: veir2mir [filename]"
    IO.eprintln "  Reads the program from standard input if no filename is given."
    IO.Process.exit 2
  | .ok filename =>
    match ← parseSourceFileWithBounds filename with
    | .ok parsed =>
      let ctx := parsed.ctx
      let moduleOp := parsed.op
      let rawCtx := ctx.raw
      have hctx : rawCtx.FieldsInBounds := ctx.wellFormed.inBounds
      let topOps := Id.run do
        rlet some region := (moduleOp.getRegions rawCtx parsed.opIn)[0]? | return #[]
        have hregion : region.InBounds rawCtx := by
          apply OperationPtr.getRegions_inBounds hctx parsed.opIn
          grind [Array.mem_of_getElem?]
        rlet some block := region.getFirstBlock rawCtx hregion | return #[]
        have hblock : block.InBounds rawCtx := by grind
        return Veir.MIRPrinter.collectCertifiedOps rawCtx (block.getFirstOp rawCtx hblock)
          (by grind) hctx
      let funcOps := topOps.filter fun op => op.val.isFunctionLike rawCtx op.property
      let globalOps := topOps.filter fun op => op.val.getOpType rawCtx op.property == .llvm .mlir__global
      -- Module flags are metadata that the MIR does not carry; anything else at the
      -- top level, such as an alias or a comdat, would be silently lost.
      for op in topOps do
        if !op.val.isFunctionLike rawCtx op.property && op.val.getOpType rawCtx op.property != .llvm .mlir__global &&
            op.val.getOpType rawCtx op.property != .llvm .module_flags then
          IO.eprintln s!"veir2mir: error: unsupported top-level operation '{Veir.MIRPrinter.opName rawCtx op.val}'"
          IO.Process.exit 1
      if !funcOps.any (fun op => Veir.MIRPrinter.hasBody rawCtx op.val op.property hctx) then
        IO.eprintln "Error: no function with a body found in module"
        IO.Process.exit 1
      -- Buffer the output so that a rejected module prints no partial MIR.
      let buffer ← IO.mkRef {}
      try
        IO.withStdout (IO.FS.Stream.ofBuffer buffer) do
          Veir.MIRPrinter.printMIR rawCtx funcOps globalOps hctx
      catch e =>
        IO.eprintln s!"veir2mir: error: {e}"
        IO.Process.exit 1
      (← IO.getStdout).write (← buffer.get).data
    | .error errMsg =>
      IO.eprintln errMsg
      IO.Process.exit 1
