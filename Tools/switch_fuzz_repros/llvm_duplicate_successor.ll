; Found by switch_fuzz.py, seeds 20646 (RV64) and 30555 (x86-64).
; LLVM 24.0.0git e5132008af978e2ffa9ca7ab0416627b88dd1c67, assertions enabled.
;
; Valid IR: opt -passes=verify -disable-output llvm_duplicate_successor.ll
; Reproduce:
; clang --target=riscv64-linux-gnu -O0 -mllvm -verify-machineinstrs \
;   -c llvm_duplicate_successor.ll -o /tmp/switch.o
; Also fails with --target=x86_64-linux-gnu.
;
; The machine verifier reports duplicate successor and predecessor entries.
; Compilation succeeds without the machine verifier and at -O2. This is a
; machine-CFG invariant failure; no wrong executable result was demonstrated.
; SelectionDAGBuilder::lowerWorkItem's two-case bit-test path adds Small.MBB
; and DefaultMBB separately even when they are the same block.

define void @f(i2 %x) {
entry:
  switch i2 %x, label %exit [
    i2 -2, label %exit
    i2 0, label %exit
  ]
exit:
  ret void
}
