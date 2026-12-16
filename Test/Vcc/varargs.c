// REQUIRES: rv64-exec, llc
// RUN: ./Tools/vcc -O %s -o %t.exe
// RUN: %rv64-run %t.exe | filecheck %s
// RUN: ./Tools/vcc -O --llvm-O2 %s -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe | filecheck %s

// Variadic functions defined and called by VeIR: the variadic arguments come
// from the varargs save area, then from the stack once a0-a7 are used up.

#include <stdarg.h>
#include <stdio.h>

// One fixed argument, so seven argument registers (an odd number) are saved.
__attribute__((noinline)) long sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long s = 0;
  for (int i = 0; i < n; i++)
    s += va_arg(ap, long);
  va_end(ap);
  return s;
}

// Two fixed arguments, so six argument registers are saved. The copy is read
// after the original has been used up.
__attribute__((noinline)) long weighted(int n, long w, ...) {
  va_list ap, aq;
  // Incoming variadic registers must be saved before this call.
  puts("weighted entry");
  va_start(ap, w);
  va_copy(aq, ap);
  long s = 0;
  for (int i = 0; i < n; i++)
    s += va_arg(ap, int);
  for (int i = 0; i < n; i++)
    s += w * va_arg(aq, int);
  va_end(aq);
  va_end(ap);
  return s;
}

// Eight fixed arguments: every variadic argument is on the stack.
__attribute__((noinline)) long tail(long a, long b, long c, long d, long e,
                                    long f, long g, int n, ...) {
  va_list ap;
  va_start(ap, n);
  long s = a + b + c + d + e + f + g;
  for (int i = 0; i < n; i++)
    s = s * 10 + va_arg(ap, long);
  va_end(ap);
  return s;
}

// Pointer variadic arguments, the ninth on the stack.
__attribute__((noinline)) const char *pick(int i, ...) {
  va_list ap;
  va_start(ap, i);
  const char *s = 0;
  for (int j = 0; j <= i; j++)
    s = va_arg(ap, const char *);
  va_end(ap);
  return s;
}

int main(void) {
  // CHECK: sum0 0
  printf("sum0 %ld\n", sum(0));
  // CHECK: sum3 6
  printf("sum3 %ld\n", sum(3, 1L, 2L, 3L));
  // Seven in registers, three on the stack.
  // CHECK: sum10 55
  printf("sum10 %ld\n", sum(10, 1L, 2L, 3L, 4L, 5L, 6L, 7L, 8L, 9L, 10L));
  // CHECK: weighted entry
  // CHECK: weighted 1010
  printf("weighted %ld\n", weighted(4, 100L, 1, 2, 3, 4, 5));
  // CHECK: weighted entry
  // CHECK: weighted-neg -72
  printf("weighted-neg %ld\n", weighted(8, 1L, -1, -2, -3, -4, -5, -6, -7, -8));
  // CHECK: tail 28123
  printf("tail %ld\n", tail(1, 2, 3, 4, 5, 6, 7, 3, 1L, 2L, 3L));
  // CHECK: pick world
  printf("pick %s\n", pick(1, "hello", "world"));
  // CHECK: pick9 nine
  printf("pick9 %s\n", pick(8, "0", "1", "2", "3", "4", "5", "6", "7", "nine"));
  return 0;
}
