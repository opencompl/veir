// RUN: ./Tools/v++ --version | filecheck %s --check-prefix=VERSION
// RUN: ./Tools/v++ -v 2>&1 >/dev/null | filecheck %s --check-prefix=VERSION
// RUN: ./Tools/v++ --no-build -std=c++17 --emit-llvm %s -o - | filecheck %s --check-prefix=LLVM
// RUN: cp %s %t.c
// RUN: ./Tools/v++ --no-build -std=c++17 --emit-mlir %t.c -o %t.mlir
// RUN: veir-interpret %t.mlir | filecheck %s
// RUN: ./Tools/v++ -std=c++17 -E %t.c -o %t.ii
// RUN: ./Tools/v++ --no-build --emit-mlir %t.ii -o %t.mlir
// RUN: veir-interpret %t.mlir | filecheck %s
// RUN: not ./Tools/v++ %t.missing.cpp 2>&1 | filecheck %s --check-prefix=MISSING

// C-compatible source, with different character-literal types in C and C++.
// The .c copy must still use C++ semantics when compiled through v++.
int twice(int x) { return 2 * x; }

int main(void) {
    return sizeof('x') != 1;
}

// VERSION: v++ (VeIR {{.+}})
// VERSION: clang version
// VERSION: Target: riscv64-unknown-linux-gnu
// LLVM: define {{.*}}@_Z5twicei(
// LLVM: define {{.*}}@main(
// CHECK: Program output: #[0x00000000#32]
// MISSING: v++: source file not found:
