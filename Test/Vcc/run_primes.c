// REQUIRES: rv64-exec, llc
// RUN: ./Tools/vcc -O %s -o %t.exe
// RUN: %rv64-run %t.exe | filecheck %s
// RUN: ./Tools/vcc -O --llvm-O2 %s -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe | filecheck %s

#include <stdio.h>

int main(void) {
    int count = 0;
    for (int n = 2; count < 10; n++) {
        int prime = 1;
        for (int i = 2; i * i <= n; i++) {
            if (n % i == 0) {
                prime = 0;
                break;
            }
        }
        if (prime) {
            printf("%d\n", n);
            count++;
        }
    }
    return 0;
}

// CHECK: 2
// CHECK-NEXT: 3
// CHECK-NEXT: 5
// CHECK-NEXT: 7
// CHECK-NEXT: 11
// CHECK-NEXT: 13
// CHECK-NEXT: 17
// CHECK-NEXT: 19
// CHECK-NEXT: 23
// CHECK-NEXT: 29
