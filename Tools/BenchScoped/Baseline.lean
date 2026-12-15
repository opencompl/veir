module

public import Veir.PatternRewriter.Puddle.Execution
import all Veir.Passes.RISCVCombines.Combine

namespace Veir.RISCV
public def benchmarkAdd : Puddle.CompiledPattern OpCode := right_identity_zero_add
public def benchmarkAddi : Puddle.CompiledPattern OpCode := add_li_to_addi
public def benchmarkMask : Puddle.CompiledPattern OpCode := drop_andi_one_srli
public def benchmarkExtend : Puddle.CompiledPattern OpCode := zextw_zextw
public def benchmarkLow : Puddle.CompiledPattern OpCode := packh_low_bytes
public def benchmarkHigh : Puddle.CompiledPattern OpCode := packh_high_bytes

-- Uncompiled versions for timing the production matcher in isolation.
public def matchAdd := right_identity_zero_add_pattern
public def matchAddi := add_li_to_addi_pattern false
public def matchMask := drop_andi_one_srli_pattern
public def matchExtend := drop_redundant_ext_pattern .zextw
public def matchLow := packh_low_bytes_pattern false
public def matchHigh := packh_high_bytes_pattern false
end Veir.RISCV
