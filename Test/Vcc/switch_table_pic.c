// REQUIRES: llc
// RUN: ./Tools/vcc --llvm-O2 -S %s -o - | filecheck %s

// At -O2, LLVM turns this switch into a constant lookup table of string pointers.
// clang links a PIE, so the table's absolute relocations must not sit in .rodata,
// where lld rejects them: llc has to use the PIC model and put it in .data.rel.ro.

const char *name(int i) {
  switch (i) {
  case 0: return "zero";
  case 1: return "one";
  case 2: return "two";
  case 3: return "three";
  default: return "many";
  }
}

// CHECK:     .section .data.rel.ro
// CHECK-NOT: .section
// CHECK:     .Lswitch.table.name:
