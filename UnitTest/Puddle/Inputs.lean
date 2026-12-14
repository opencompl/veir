import Veir.Input
import UnitTest.Helpers

namespace ScopedProgramTest

def sample := r#""builtin.module"() ({
  %x = "riscv.li"() <{value = 5000 : i64}> : () -> !riscv.reg
  %lo = "riscv.li"() <{value = -2048 : i64}> : () -> !riscv.reg
  %hi = "riscv.li"() <{value = 2047 : i64}> : () -> !riscv.reg
  %zero = "riscv.li"() <{value = 0 : i64}> : () -> !riscv.reg
  %a = "riscv.add"(%x, %lo) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %b = "riscv.add"(%hi, %x) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %c = "riscv.add"(%x, %zero) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%a) : (!riscv.reg) -> ()
}) : () -> ()"#

end ScopedProgramTest
