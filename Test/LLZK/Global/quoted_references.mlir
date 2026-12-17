// RUN: VEIR_ROUNDTRIP

"builtin.module"() ({
  "global.def"() <{sym_name = "counter", type = !string.type}> : () -> ()
  "global.def"() <{sym_name = "counter value", type = !string.type}> : () -> ()
  "global.def"() <{sym_name = "quote\22slash\5C", type = !string.type}> : () -> ()
  // CHECK: "global.read"() <{"name_ref" = @"counter"}>
  %0 = "global.read"() <{name_ref = @"counter"}> : () -> !string.type
  // CHECK: "global.read"() <{"name_ref" = @"counter value"}>
  %1 = "global.read"() <{name_ref = @"counter value"}> : () -> !string.type
  // CHECK: "global.read"() <{"name_ref" = @"quote\22slash\5C"}>
  %2 = "global.read"() <{name_ref = @"quote\22slash\5C"}> : () -> !string.type
  // CHECK: "global.write"(%{{.*}}) <{"name_ref" = @"counter value"}>
  "global.write"(%0) <{name_ref = @"counter value"}> : (!string.type) -> ()
}) : () -> ()
