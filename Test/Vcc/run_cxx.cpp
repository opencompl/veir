// REQUIRES: rv64-exec, rv64-cxx-runtime, llc
// RUN: cp %S/run_primes.c %t.cpp
// RUN: echo > %t.stats
// RUN: echo > %t.vcc.stats
// RUN: ./Tools/v++ --no-build -O --veir-stats %t.stats %t.cpp -o %t.exe
// RUN: filecheck %s --check-prefix=BACKEND < %t.stats
// RUN: %rv64-run %t.exe | filecheck %S/run_primes.c
// RUN: ./Tools/v++ --no-build -O --llvm-backend %t.cpp -o %t.llvm.exe
// RUN: %rv64-run %t.llvm.exe | filecheck %S/run_primes.c
// RUN: ./Tools/vcc --no-build -O --veir-stats %t.vcc.stats %t.cpp -o %t.vcc.exe
// RUN: filecheck %s --check-prefix=BACKEND < %t.vcc.stats
// RUN: %rv64-run %t.vcc.exe | filecheck %S/run_primes.c
// RUN: cp %s %t.c
// RUN: ./Tools/v++ -DHELPER -E %s -o %t.helper.ii
// RUN: ./Tools/v++ --no-build --parallel %t.c %t.helper.ii -o %t.multi.exe
// RUN: %rv64-run %t.multi.exe
// RUN: ./Tools/v++ --no-build -c %t.c -o %t.o
// RUN: ./Tools/v++ --no-build -c %t.helper.ii -o %t.helper.o
// RUN: ./Tools/v++ %t.o %t.helper.o -o %t.objects.exe
// RUN: %rv64-run %t.objects.exe

// Both drivers must send .cpp sources through VeIR even when linking directly.
// BACKEND: veir-opt -p=riscv
// BACKEND: veir2mir

// The multi-file compile re-invokes v++ on a .c file and preprocessed C++.
// Losing C++ mode in a worker would break name mangling or sizeof('x').
#ifdef HELPER
int twice(int x) { return 2 * x; }
#else
int twice(int);
int main(void) {
    return twice(21) != 42 || sizeof('x') != 1;
}
#endif
