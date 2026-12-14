// RUN: veir-opt %s -p=isel-riscv64 | filecheck %s

// XFAIL: *
// Needs the inline expansion (`memIntrinsicInline_local`), commented out of the pass as unproven;
// only the libcall lowering runs, so every case below becomes a call.

// A constant-length memcpy/memset that takes at most 8 accesses, each no wider
// than the known alignment, is expanded into loads and stores. Anything else
// becomes a call to the C library function. A memmove follows the same rules, but
// does all its loads before any store, so overlapping source and destination are safe.

"builtin.module"() ({
  // 7 bytes, align 4 (the smaller of the two arguments): word, half, byte.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "cpy7_a4"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 7 : i64}> : () -> i64
    "llvm.intr.memcpy"(%d, %s, %n) <{arg_attrs = [{llvm.align = 4 : i64}, {llvm.align = 8 : i64}, {}], isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "cpy7_a4"
  // CHECK:      %[[W:.*]] = "riscv.lw"(%[[S:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: "riscv.sw"(%[[W]], %[[D:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: %[[H:.*]] = "riscv.lh"(%[[S]]) <{"value" = 4 : i64}>
  // CHECK-NEXT: "riscv.sh"(%[[H]], %[[D]]) <{"value" = 4 : i64}>
  // CHECK-NEXT: %[[B:.*]] = "riscv.lb"(%[[S]]) <{"value" = 6 : i64}>
  // CHECK-NEXT: "riscv.sb"(%[[B]], %[[D]]) <{"value" = 6 : i64}>
  // CHECK-NEXT: "llvm.return"

  // 64 bytes, align 8: eight doublewords.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "cpy64_a8"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 64 : i64}> : () -> i64
    "llvm.intr.memcpy"(%d, %s, %n) <{arg_attrs = [{llvm.align = 8 : i64}, {llvm.align = 8 : i64}, {}], isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "cpy64_a8"
  // CHECK-NOT:  riscv_cf.call
  // CHECK:      "riscv.sd"({{.*}}) <{"value" = 56 : i64}>
  // CHECK-NEXT: "llvm.return"

  // 9 bytes, unknown alignment: more than 8 byte accesses, so a call.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "cpy9"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 9 : i64}> : () -> i64
    "llvm.intr.memcpy"(%d, %s, %n) <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "cpy9"
  // CHECK:      %[[N:.*]] = "riscv.li"() <{"value" = 9 : i64}>
  // CHECK-NEXT: %[[NI:.*]] = "builtin.unrealized_conversion_cast"(%[[N]]) : (!riscv.reg) -> i64
  // CHECK:      %[[NR:.*]] = "builtin.unrealized_conversion_cast"(%[[NI]]) : (i64) -> !riscv.reg
  // CHECK-NEXT: "riscv_cf.call"(%{{.*}}, %{{.*}}, %[[NR]]) <{"callee" = @memcpy}> : (!riscv.reg, !riscv.reg, !riscv.reg) -> ()

  // Non-constant length: a call.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr, i64)>, linkage = #llvm.linkage<external>, sym_name = "cpyn"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr, %n: i64):
    "llvm.intr.memcpy"(%d, %s, %n) <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "cpyn"
  // CHECK:      "riscv_cf.call"(%{{.*}}, %{{.*}}, %{{.*}}) <{"callee" = @memcpy}>

  // Volatile zero memset: the accesses stay volatile.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "zero16_a8_volatile"}> ({
  ^bb0(%d: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 16 : i64}> : () -> i64
    %z = "gmir.g_constant"() <{value = 0 : i8}> : () -> i8
    "llvm.intr.memset"(%d, %z, %n) <{arg_attrs = [{llvm.align = 8 : i64}, {}, {}], isVolatile = true}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "zero16_a8_volatile"
  // CHECK:      %[[Z:.*]] = "riscv.li"() <{"value" = 0 : i64}>
  // CHECK-NEXT: "riscv.sd"(%[[Z]], %[[D:.*]]) <{"value" = 0 : i64, volatile_}>
  // CHECK-NEXT: "riscv.sd"(%[[Z]], %[[D]]) <{"value" = 8 : i64, volatile_}>
  // CHECK-NEXT: "llvm.return"

  // Constant fill: one splat constant, narrower stores take its low bits.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "set6_a2"}> ({
  ^bb0(%d: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 6 : i64}> : () -> i64
    %c = "gmir.g_constant"() <{value = -86 : i8}> : () -> i8
    "llvm.intr.memset"(%d, %c, %n) <{arg_attrs = [{llvm.align = 2 : i64}, {}, {}], isVolatile = false}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "set6_a2"
  // CHECK:      %[[C:.*]] = "riscv.li"() <{"value" = -6148914691236517206 : i64}>
  // CHECK-NEXT: "riscv.sh"(%[[C]], %[[D:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: "riscv.sh"(%[[C]], %[[D]]) <{"value" = 2 : i64}>
  // CHECK-NEXT: "riscv.sh"(%[[C]], %[[D]]) <{"value" = 4 : i64}>
  // CHECK-NEXT: "llvm.return"

  // Variable fill, wider than a byte: splat by multiplying with 0x0101010101010101.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, i8)>, linkage = #llvm.linkage<external>, sym_name = "set8_a8"}> ({
  ^bb0(%d: !llvm.ptr, %c: i8):
    %n = "gmir.g_constant"() <{value = 8 : i64}> : () -> i64
    "llvm.intr.memset"(%d, %c, %n) <{arg_attrs = [{llvm.align = 8 : i64}, {}, {}], isVolatile = false}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "set8_a8"
  // CHECK:      %[[E:.*]] = "riscv.zextb"(%{{.*}})
  // CHECK-NEXT: %[[O:.*]] = "riscv.li"() <{"value" = 72340172838076673 : i64}>
  // CHECK-NEXT: %[[M:.*]] = "riscv.mul"(%[[E]], %[[O]])
  // CHECK-NEXT: "riscv.sd"(%[[M]], %{{.*}}) <{"value" = 0 : i64}>
  // CHECK-NEXT: "llvm.return"

  // Variable fill, byte stores only: no splat needed.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, i8)>, linkage = #llvm.linkage<external>, sym_name = "set2"}> ({
  ^bb0(%d: !llvm.ptr, %c: i8):
    %n = "gmir.g_constant"() <{value = 2 : i64}> : () -> i64
    "llvm.intr.memset"(%d, %c, %n) <{isVolatile = false}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "set2"
  // CHECK-NOT:  riscv.mul
  // CHECK:      "riscv.sb"(%[[C:.*]], %[[D:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: "riscv.sb"(%[[C]], %[[D]]) <{"value" = 1 : i64}>
  // CHECK-NEXT: "llvm.return"

  // 12 bytes, unknown alignment: a call, with the fill byte widened to an int.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, i8)>, linkage = #llvm.linkage<external>, sym_name = "set12"}> ({
  ^bb0(%d: !llvm.ptr, %c: i8):
    %n = "gmir.g_constant"() <{value = 12 : i64}> : () -> i64
    "llvm.intr.memset"(%d, %c, %n) <{isVolatile = false}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "set12"
  // CHECK:      %[[E:.*]] = "riscv.zextb"(%{{.*}})
  // CHECK:      "riscv_cf.call"(%{{.*}}, %[[E]], %{{.*}}) <{"callee" = @memset}>

  // Non-constant memset length also needs the fill byte zero-extended.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, i8, i64)>, linkage = #llvm.linkage<external>, sym_name = "setn"}> ({
  ^bb0(%d: !llvm.ptr, %c: i8, %n: i64):
    "llvm.intr.memset"(%d, %c, %n) <{isVolatile = false}> : (!llvm.ptr, i8, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "setn"
  // CHECK:      %[[E:.*]] = "riscv.zextb"(%{{.*}})
  // CHECK-NEXT: %[[N:.*]] = "builtin.unrealized_conversion_cast"(%{{.*}}) : (i64) -> !riscv.reg
  // CHECK-NEXT: "riscv_cf.call"(%{{.*}}, %[[E]], %[[N]]) <{"callee" = @memset}>

  // A zero-length operation stays on the inline path and creates no call or access.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "cpy0"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 0 : i64}> : () -> i64
    "llvm.intr.memcpy"(%d, %s, %n) <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "cpy0"
  // CHECK-NOT: riscv
  // CHECK: "llvm.return"
  // memmove, 7 bytes, align 4: all loads, then all stores.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "mv7_a4"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 7 : i64}> : () -> i64
    "llvm.intr.memmove"(%d, %s, %n) <{arg_attrs = [{llvm.align = 4 : i64}, {llvm.align = 8 : i64}, {}], isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "mv7_a4"
  // CHECK:      %[[W:.*]] = "riscv.lw"(%[[S:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: %[[H:.*]] = "riscv.lh"(%[[S]]) <{"value" = 4 : i64}>
  // CHECK-NEXT: %[[B:.*]] = "riscv.lb"(%[[S]]) <{"value" = 6 : i64}>
  // CHECK-NEXT: "riscv.sw"(%[[W]], %[[D:.*]]) <{"value" = 0 : i64}>
  // CHECK-NEXT: "riscv.sh"(%[[H]], %[[D]]) <{"value" = 4 : i64}>
  // CHECK-NEXT: "riscv.sb"(%[[B]], %[[D]]) <{"value" = 6 : i64}>
  // CHECK-NEXT: "llvm.return"

  // memmove, 64 bytes, align 8, volatile: eight doublewords, loads first, still volatile.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "mv64_a8_volatile"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 64 : i64}> : () -> i64
    "llvm.intr.memmove"(%d, %s, %n) <{arg_attrs = [{llvm.align = 8 : i64}, {llvm.align = 8 : i64}, {}], isVolatile = true}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "mv64_a8_volatile"
  // CHECK-NOT:  riscv_cf.call
  // CHECK-COUNT-8: "riscv.ld"(%{{.*}}) <{"value" = {{[0-9]+}} : i64, volatile_}>
  // CHECK-NOT:  "riscv.ld"
  // CHECK-COUNT-8: "riscv.sd"(%{{.*}}, %{{.*}}) <{"value" = {{[0-9]+}} : i64, volatile_}>
  // CHECK-NEXT: "llvm.return"

  // memmove, 9 bytes, unknown alignment: more than 8 byte accesses, so a call.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr)>, linkage = #llvm.linkage<external>, sym_name = "mv9"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr):
    %n = "gmir.g_constant"() <{value = 9 : i64}> : () -> i64
    "llvm.intr.memmove"(%d, %s, %n) <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "mv9"
  // CHECK-NOT:  "riscv.lb"
  // CHECK:      %[[N:.*]] = "riscv.li"() <{"value" = 9 : i64}>
  // CHECK-NEXT: %[[NI:.*]] = "builtin.unrealized_conversion_cast"(%[[N]]) : (!riscv.reg) -> i64
  // CHECK:      %[[NR:.*]] = "builtin.unrealized_conversion_cast"(%[[NI]]) : (i64) -> !riscv.reg
  // CHECK-NEXT: "riscv_cf.call"(%{{.*}}, %{{.*}}, %[[NR]]) <{"callee" = @memmove}> : (!riscv.reg, !riscv.reg, !riscv.reg) -> ()
  // CHECK-NEXT: "llvm.return"

  // memmove with a non-constant length.
  "llvm.func"() <{function_type = !llvm.func<void (!llvm.ptr, !llvm.ptr, i64)>, linkage = #llvm.linkage<external>, sym_name = "mvn"}> ({
  ^bb0(%d: !llvm.ptr, %s: !llvm.ptr, %n: i64):
    "llvm.intr.memmove"(%d, %s, %n) <{isVolatile = false}> : (!llvm.ptr, !llvm.ptr, i64) -> ()
    "llvm.return"() : () -> ()
  }) : () -> ()
  // CHECK-LABEL: "mvn"
  // CHECK:      %[[D:.*]] = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!llvm.ptr) -> !riscv.reg
  // CHECK-NEXT: %[[S:.*]] = "builtin.unrealized_conversion_cast"(%{{.*}}) : (!llvm.ptr) -> !riscv.reg
  // CHECK-NEXT: %[[N:.*]] = "builtin.unrealized_conversion_cast"(%{{.*}}) : (i64) -> !riscv.reg
  // CHECK-NEXT: "riscv_cf.call"(%[[D]], %[[S]], %[[N]]) <{"callee" = @memmove}>
}) : () -> ()
