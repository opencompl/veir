// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  "global.def"() <{sym_name = "counter", type = !string.type}> : () -> ()
  // CHECK: does not name a global.def
  %0 = "global.read"() <{name_ref = @"counter value"}> : () -> !string.type
}) : () -> ()
