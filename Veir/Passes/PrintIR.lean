module

public import Veir.Pass
import Veir.Printer

namespace Veir

def PrintIRPass.impl (ctx : WfIRContext OpCode)
    (op : OperationPtr) (hop : op.InBounds ctx.raw) :
    ExceptT String IO {ctx' : WfIRContext OpCode // op.InBounds ctx'.raw} := do

  IO.eprintln "// -----// IR Dump //----- //"

  let stdErr ← IO.getStderr
  IO.withStdout stdErr (Printer.printModule ctx op {} hop)
  return ⟨ctx, hop⟩

public def PrintIRPass : Pass OpCode :=
  { name := "print-ir"
    description := "Print the IR on the stderr stream."
    run := fun _ => PrintIRPass.impl }
