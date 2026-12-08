// RUN: veir-interpret %s | filecheck %s
// RUN: veir-interpret --ctree %s | filecheck %s

// 16 * 16 just wraps around in `i8` and overflows, while 15 * 17 just fits. A poison operand
// makes both results poison.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i8, i1, i8, i1, i8, i1)}> ({
    %c16 = "llvm.mlir.constant"() <{ "value" = 16 : i8 }> : () -> i8
    %c15 = "llvm.mlir.constant"() <{ "value" = 15 : i8 }> : () -> i8
    %c17 = "llvm.mlir.constant"() <{ "value" = 17 : i8 }> : () -> i8
    %poison = "llvm.mlir.poison"() : () -> i8
    %x, %x_overflow = "gmir.g_umulo"(%c16, %c16) : (i8, i8) -> (i8, i1)
    %y, %y_overflow = "gmir.g_umulo"(%c15, %c17) : (i8, i8) -> (i8, i1)
    %p, %p_overflow = "gmir.g_umulo"(%c15, %poison) : (i8, i8) -> (i8, i1)
    "func.return"(%x, %x_overflow, %y, %y_overflow, %p, %p_overflow) : (i8, i1, i8, i1, i8, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00#8, 0x1#1, 0xff#8, 0x0#1, poison, poison]
