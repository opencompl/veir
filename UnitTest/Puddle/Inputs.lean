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

namespace ScopedInputs

def sample := r#""builtin.module"() ({
  %a = "riscv.li"() <{"value" = 42 : i64}> : () -> !riscv.reg
  %b = "riscv.li"() <{"value" = 0 : i64}> : () -> !riscv.reg
  %sum = "riscv.add"(%a, %b) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %swapped = "riscv.add"(%b, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  %same = "riscv.add"(%a, %a) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%sum) : (!riscv.reg) -> ()
}) : () -> ()"#

def packSample := r#""builtin.module"() ({
  %addr = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %lo = "riscv.lbu"(%addr) <{value = 0 : i64}> : (!riscv.reg) -> !riscv.reg
  %hi = "riscv.lbu"(%addr) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %shift = "riscv.slli"(%hi) <{value = 8 : i64}> : (!riscv.reg) -> !riscv.reg
  %pack = "riscv.or"(%lo, %shift) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%pack) : (!riscv.reg) -> ()
}) : () -> ()"#

def highSample := r#""builtin.module"() ({
  %addr = "riscv.li"() <{value = 42 : i64}> : () -> !riscv.reg
  %lo = "riscv.lbu"(%addr) <{value = 0 : i64}> : (!riscv.reg) -> !riscv.reg
  %hi = "riscv.lbu"(%addr) <{value = 1 : i64}> : (!riscv.reg) -> !riscv.reg
  %left = "riscv.slli"(%lo) <{value = 16 : i64}> : (!riscv.reg) -> !riscv.reg
  %right = "riscv.slli"(%hi) <{value = 24 : i64}> : (!riscv.reg) -> !riscv.reg
  %pack = "riscv.or"(%left, %right) : (!riscv.reg, !riscv.reg) -> !riscv.reg
  "test.test"(%pack) : (!riscv.reg) -> ()
}) : () -> ()"#

end ScopedInputs
