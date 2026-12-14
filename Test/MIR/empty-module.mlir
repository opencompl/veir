// RUN: veir2mir %s > %t.mir
// RUN: filecheck %s --input-file %t.mir
// RUN: %if llc %{ llc %t.mir -filetype=obj -o %t.o %}

// An empty module, like a C file holding only #includes (as autoconf's header
// checks compile), yields MIR with no globals and no machine functions.

"builtin.module"() ({
}) : () -> ()

// CHECK:        --- |
// CHECK-NEXT:     target triple = "riscv64-unknown-linux-gnu"
// CHECK-NEXT:     attributes #0
// CHECK:        ...
// CHECK-NOT:    name:
