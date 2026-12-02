// REQUIRES: rv64-exec, llc
// RUN: ./Tools/vcc -O %S/*.c -o %t.exe
// RUN: %rv64-run %t.exe < %S/walkthrough.txt | diff %S/expected.txt -
// RUN: ./Tools/vcc -O --llvm-O2 %S/*.c -o %t.llvm-O2.exe
// RUN: %rv64-run %t.llvm-O2.exe < %S/walkthrough.txt | diff %S/expected.txt -

// Little Cave Adventure, from chapter 15 of Ruud Helderman's "How to program
// a text adventure in C" (https://github.com/helderman/htpataic, code15/ at
// e9d336151eed), MIT licensed: see LICENSE. The sources here are unchanged
// apart from this header. expected.txt is the game's output for
// walkthrough.txt when compiled natively by clang.

#include <stdbool.h>
#include <stdio.h>
#include "parsexec.h"

static char input[100] = "look around";

static bool getInput(void)
{
   printf("\n--> ");
   return fgets(input, sizeof input, stdin) != NULL;
}

int main(void)
{
   printf("Welcome to Little Cave Adventure.\n");
   while (parseAndExecute(input) && getInput());
   printf("\nBye!\n");
   return 0;
}
