// REQUIRES: clang, opt, mlir-translate, mlir-opt
// RUN: ./Tools/vcc --no-build --emit-mlir %s -o %t.before.mlir
// RUN: filecheck %s --input-file=%t.before.mlir --check-prefix=BEFORE
// RUN: ./Tools/vcc --no-build -O --emit-mlir %s -o %t.after.mlir
// RUN: filecheck %s --input-file=%t.after.mlir --check-prefix=AFTER
// RUN: %if rv64-exec && llc %{ ./Tools/vcc --no-build -O %s -o %t.exe %}
// RUN: %if rv64-exec && llc %{ %rv64-run %t.exe %}

int diamond(int c) {
  int x = 0;
  if (c) x = 11;
  else x = 19;
  return x;
}

int siblings(int c) {
  int x = 7;
  int y = 1;
  if (c) x = 31;
  else y = 23;
  return x + y;
}

int loop(int n) {
  int sum = 0;
  for (int i = 0; i < n; ++i) sum += i;
  return sum;
}

int read_before_store(int n) {
  int x = 5;
  int sum = 0;
  for (int i = 0; i < n; ++i) {
    sum += x;
    x = i;
  }
  return sum;
}

int two_slots(int n) {
  int a = 1;
  int b = 2;
  for (int i = 0; i < n; ++i) {
    a += b;
    b += 1;
  }
  return a + 3 * b;
}

int nested_loops(int n) {
  int i = 0;
  int j = 0;
  int sum = 0;
  for (; i < n; ++i)
    for (j = 0; j < i; ++j) sum += j;
  return sum;
}

int main(void) {
  if (diamond(0) != 19 || diamond(1) != 11) return 1;
  if (siblings(0) != 30 || siblings(1) != 32) return 2;
  for (int n = 0; n <= 20; ++n) {
    if (loop(n) != n * (n - 1) / 2) return 3;
    int expected = n == 0 ? 0 : 5 + (n - 1) * (n - 2) / 2;
    if (read_before_store(n) != expected) return 4;
    if (two_slots(n) != 7 + 5 * n + n * (n - 1) / 2) return 5;
    if (nested_loops(n) != n * (n - 1) * (n - 2) / 6) return 6;
  }
  return 0;
}

// BEFORE-LABEL: "sym_name" = "diamond"
// BEFORE: "llvm.alloca"

// AFTER-LABEL: "sym_name" = "diamond"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"

// AFTER-LABEL: "sym_name" = "siblings"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"

// AFTER-LABEL: "sym_name" = "loop"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"

// AFTER-LABEL: "sym_name" = "read_before_store"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"

// AFTER-LABEL: "sym_name" = "two_slots"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"

// AFTER-LABEL: "sym_name" = "nested_loops"
// AFTER-NOT: "llvm.alloca"
// AFTER-NOT: "llvm.load"
// AFTER-NOT: "llvm.store"
// AFTER: "llvm.return"
