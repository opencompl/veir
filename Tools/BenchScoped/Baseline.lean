module

public import Veir.PatternRewriter.Puddle.Execution
import all Veir.Passes.RISCVCombines.Combine

namespace Veir.RISCV
public def benchmarkAdd : Puddle.CompiledPattern OpCode := right_identity_zero_add
public def benchmarkAddi : Puddle.CompiledPattern OpCode := add_li_to_addi
public def benchmarkLow : Puddle.CompiledPattern OpCode := packh_low_bytes
public def benchmarkHigh : Puddle.CompiledPattern OpCode := packh_high_bytes
end Veir.RISCV
