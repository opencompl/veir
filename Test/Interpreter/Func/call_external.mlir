// RUN: CTREE_FAIL_CHECK

// A function without a body cannot be interpreted.
"builtin.module"() ({
  "func.func"() <{sym_name = "ext", function_type = () -> i32, sym_visibility = "private"}> ({
  }) : () -> ()
  "func.func"() <{sym_name = "main", function_type = () -> i32}> ({
    %r = "func.call"() <{callee = @ext}> : () -> i32
    "func.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CTREE: error: failed to interpret module
