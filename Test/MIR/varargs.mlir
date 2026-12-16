// RUN: veir-opt %s -p=riscv > %t
// RUN: veir2mir %t | filecheck %s

"builtin.module"() ({
  "llvm.func"() <{sym_name = "none", function_type = !llvm.func<i64 (...)>}> ({
  ^bb0():
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ap = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    %p = "llvm.load"(%ap) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "two", function_type = !llvm.func<i64 (i64, i64, ...)>}> ({
  ^bb0(%a0: i64, %a1: i64):
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ap = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    %p = "llvm.load"(%ap) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "three", function_type = !llvm.func<i64 (i64, i64, i64, ...)>}> ({
  ^bb0(%a0: i64, %a1: i64, %a2: i64):
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ap = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    %p = "llvm.load"(%ap) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "eight", function_type = !llvm.func<i64 (i64, i64, i64, i64, i64, i64, i64, i64, ...)>}> ({
  ^bb0(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64, %a6: i64, %a7: i64):
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ap = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    %p = "llvm.load"(%ap) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
  "llvm.func"() <{sym_name = "ten", function_type = !llvm.func<i64 (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, ...)>}> ({
  ^bb0(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64, %a6: i64, %a7: i64, %a8: i64, %a9: i64):
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %ap = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.intr.vastart"(%ap) : (!llvm.ptr) -> ()
    %p = "llvm.load"(%ap) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%p) : (!llvm.ptr) -> i64
    "llvm.intr.vaend"(%ap) : (!llvm.ptr) -> ()
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// With no fixed argument, all of a0-a7 are saved.
// CHECK-LABEL: name: none
// CHECK:      fixedStack:
// CHECK-NEXT:   - { id: 0, offset: -64, size: 64, alignment: 16, isImmutable: true }
// CHECK:      machineFunctionInfo:
// CHECK-NEXT:   varArgsFrameIndex: -1
// CHECK-NEXT:   varArgsSaveSize: 64
// CHECK:        liveins: $x10, $x11, $x12, $x13, $x14, $x15, $x16, $x17
// CHECK-NEXT:   [[SAVE:%[a-z0-9_]+]]:gpr = ADDI %fixed-stack.0, 0
// CHECK-NEXT:   [[A0:%[a-z0-9_]+]]:gpr = COPY $x10
// CHECK-NEXT:   SD [[A0]], [[SAVE]], 0
// CHECK:        [[A7:%[a-z0-9_]+]]:gpr = COPY $x17
// CHECK-NEXT:   SD [[A7]], [[SAVE]], 56
// CHECK-NEXT:   [[AREA:%[a-z0-9_]+]]:gpr = ADDI %fixed-stack.0, 0
// CHECK-NEXT:   SD [[AREA]], %stack.0, 0

// CHECK-LABEL: name: two
// CHECK:      fixedStack:
// CHECK-NEXT:   - { id: 0, offset: -48, size: 48, alignment: 16, isImmutable: true }
// CHECK-NEXT: stack:
// CHECK:        varArgsSaveSize: 48
// CHECK:        liveins: $x10, $x11, $x12, $x13, $x14, $x15, $x16, $x17
// CHECK-NEXT:   COPY $x10
// CHECK:        [[SAVE:%[a-z0-9_]+]]:gpr = ADDI %fixed-stack.0, 0
// CHECK-NEXT:   [[A2:%[a-z0-9_]+]]:gpr = COPY $x12
// CHECK-NEXT:   SD [[A2]], [[SAVE]], 0
// CHECK:        [[A7:%[a-z0-9_]+]]:gpr = COPY $x17
// CHECK-NEXT:   SD [[A7]], [[SAVE]], 40

// An odd number of saved registers gets a padding object, so that the save
// area stays 16-byte aligned.
// CHECK-LABEL: name: three
// CHECK:      fixedStack:
// CHECK-NEXT:   - { id: 0, offset: -40, size: 40, alignment: 8, isImmutable: true }
// CHECK-NEXT:   - { id: 1, offset: -48, size: 8, alignment: 16, isImmutable: true }
// CHECK:        varArgsSaveSize: 48
// CHECK:        COPY $x10
// CHECK:        [[SAVE:%[a-z0-9_]+]]:gpr = ADDI %fixed-stack.0, 0
// CHECK-NEXT:   [[A3:%[a-z0-9_]+]]:gpr = COPY $x13
// CHECK-NEXT:   SD [[A3]], [[SAVE]], 0
// CHECK:        [[A7:%[a-z0-9_]+]]:gpr = COPY $x17
// CHECK-NEXT:   SD [[A7]], [[SAVE]], 32

// With every argument register used, nothing is saved: the first variadic
// argument is the first stack argument.
// CHECK-LABEL: name: eight
// CHECK:      fixedStack:
// CHECK-NEXT:   - { id: 0, offset: 0, size: 8, alignment: 16, isImmutable: true }
// CHECK-NEXT: stack:
// CHECK:        varArgsSaveSize: 0
// CHECK-NOT:    SD $x
// CHECK:        ADDI %fixed-stack.0, 0

// The first variadic argument follows the fixed stack arguments, whose objects
// come after it.
// CHECK-LABEL: name: ten
// CHECK:      fixedStack:
// CHECK-NEXT:   - { id: 0, offset: 16, size: 8, alignment: 16, isImmutable: true }
// CHECK-NEXT:   - { id: 1, offset: 0, size: 8, alignment: 16, isImmutable: true }
// CHECK-NEXT:   - { id: 2, offset: 8, size: 8, alignment: 8, isImmutable: true }
// CHECK:        varArgsSaveSize: 0
// CHECK:        LD %fixed-stack.1, 0 :: (load (s64) from %fixed-stack.1, align 16)
// CHECK-NEXT:   LD %fixed-stack.2, 0 :: (load (s64) from %fixed-stack.2)
// CHECK-NEXT:   ADDI %fixed-stack.0, 0
