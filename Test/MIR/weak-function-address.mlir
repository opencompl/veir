// REQUIRES: llc, clang, llvm-readobj
// XFAIL: *
// RUN: veir-opt %s -p=riscv > %t.mlir
// RUN: veir2mir %t.mlir > %t.mir
// RUN: llc -mtriple=riscv64-unknown-linux-gnu -relocation-model=pic -x mir -start-after=finalize-isel %t.mir -o %t.s
// RUN: clang --target=riscv64-unknown-linux-gnu -march=rv64g -mabi=lp64d -c %t.s -o %t.o
// RUN: llvm-readobj --relocations %t.o | filecheck %s

// An optional hook's address must be usable without a definition, including
// in a PIE (the compiler driver's default).
// FIXME: riscv.la currently emits PseudoLLA even for extern_weak functions.
// The linker resolves its PC-relative relocation to zero at link time, but
// relocating the PIE makes the address equal to the load base instead of zero.
// A GOT load is needed so an absent hook can have address zero.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "hook", function_type = !llvm.func<void ()>, linkage = #llvm.linkage<extern_weak>}> ({
  }) : () -> ()
  "llvm.func"() <{sym_name = "weak_address", function_type = !llvm.func<!llvm.ptr ()>, linkage = #llvm.linkage<external>}> ({
    %p = "llvm.mlir.addressof"() <{global_name = @hook}> : () -> !llvm.ptr
    "llvm.return"(%p) : (!llvm.ptr) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: R_RISCV_GOT_HI20 hook
