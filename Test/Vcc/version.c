// RUN: ./Tools/vcc --version | filecheck %s
// RUN: ./Tools/vcc -v 2>&1 >/dev/null | filecheck %s
// RUN: ./Tools/vcc --no-build -v -c %s -o %t.o 2>&1 | filecheck %s
// RUN: test -s %t.o

// Like gcc, vcc reports its version for --version (on stdout) and -v (on
// stderr, compiling any sources given too), as build systems expect.

// CHECK: vcc (VeIR {{.+}})
// CHECK: clang version
// CHECK: Target: riscv64-unknown-linux-gnu

int f(void) { return 0; }
