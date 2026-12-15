module

public import Veir.PatternRewriter.Puddle.Execution
import all Veir.Passes.RISCVCombines.Combine
import all Veir.PatternRewriter.Puddle.ScopedBuilders
import all Veir.OpCode

namespace Veir.RISCV
open Puddle.Scoped.Program.Monadic

-- Keep the reference interpreter as the benchmark baseline even though
-- production now executes these rules directly.
public def matchAdd := (pattern right_identity_zero_add_pattern).lower
public def matchAddi := (pattern (add_li_to_addi_pattern false)).lower
public def matchMask := (pattern drop_andi_one_srli_pattern).lower
public def matchExtend := (pattern (drop_redundant_ext_pattern .zextw)).lower
public def matchLow := (pattern (packh_low_bytes_pattern false)).lower
public def matchHigh := (pattern (packh_high_bytes_pattern false)).lower

public def benchmarkAdd := matchAdd.compile
public def benchmarkAddi := matchAddi.compile
public def benchmarkMask := matchMask.compile
public def benchmarkExtend := matchExtend.compile
public def benchmarkLow := matchLow.compile
public def benchmarkHigh := matchHigh.compile
end Veir.RISCV
