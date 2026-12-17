; REQUIRES: clang, opt
; RUN: python3 %S/switch_fuzz_checks.py
; RUN: python3 Tools/switch_fuzz.py --seed 7 --emit %t.ll
; RUN: opt -passes=verify -disable-output %t.ll
; RUN: python3 Tools/switch_fuzz.py --seed 7 --iterations 5 --jobs 2 --opt-levels 0,2
