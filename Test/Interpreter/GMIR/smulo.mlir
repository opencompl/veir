// RUN: veir-interpret %s | filecheck %s
// RUN: veir-interpret --ctree %s | filecheck %s

// 16 * 8 = 128 just overflows the signed `i8`, while -16 * 8 = -128 just fits; both wrap to the
// same bits. A poison operand makes both results poison.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i8, i1, i8, i1, i8, i1)}> ({
    %c16 = "llvm.mlir.constant"() <{ "value" = 16 : i8 }> : () -> i8
    %cn16 = "llvm.mlir.constant"() <{ "value" = -16 : i8 }> : () -> i8
    %c8 = "llvm.mlir.constant"() <{ "value" = 8 : i8 }> : () -> i8
    %poison = "llvm.mlir.poison"() : () -> i8
    %x, %x_overflow = "gmir.g_smulo"(%c16, %c8) : (i8, i8) -> (i8, i1)
    %y, %y_overflow = "gmir.g_smulo"(%cn16, %c8) : (i8, i8) -> (i8, i1)
    %p, %p_overflow = "gmir.g_smulo"(%poison, %c8) : (i8, i8) -> (i8, i1)
    "func.return"(%x, %x_overflow, %y, %y_overflow, %p, %p_overflow) : (i8, i1, i8, i1, i8, i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x80#8, 0x1#1, 0x80#8, 0x0#1, poison, poison]
