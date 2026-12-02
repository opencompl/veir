import Veir.Parser.MlirParser
import Veir.Printer
import Veir.GlobalOpInfo

open Veir
open Veir.Parser

/-- Parse an operation and print it. -/
def testParseOp (s : String) : IO Unit :=
  match WfIRContext.create OpCode with
  | some (ctx, _) =>
    match ParserState.fromInput (s.toByteArray) with
    | .ok parser =>
      match parseTopLevelOp.run (MlirParserState.fromContext ctx) parser with
      | .ok (op, state, _) => Printer.printModule state.ctx.raw op { printGenericOpForm := true }
      | .error err => .error (toString err)
    | .error err => .error (toString err)
  | none => .error "internal error: failed to create IR context"

/--
info: "arith.addi"() ({
  ^4():
    "arith.muli"() : () -> ()
}, {}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"arith.addi\"() ({\
  \n  \"arith.muli\"() : () -> ()\
  \n}, {}) : () -> ()"

/--
info: "arith.addi"() ({
  ^4():
    %5 = "arith.muli"() : () -> i32
}, {}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"arith.addi\"() ({\
  \n  %x = \"arith.muli\"() : () -> i32\
  \n}, {}) : () -> ()"

/-- info: %3 = "test.test"() : () -> vector<2x4xi32> -/
#guard_msgs in
#eval! testParseOp "%x = \"test.test\"() : () -> vector<2 x 4 x i32>"

/-- info: %3 = "test.test"() : () -> tensor<2x4xf32> -/
#guard_msgs in
#eval! testParseOp "%x = \"test.test\"() : () -> tensor<2 x 4 x f32>"

/--
info: "arith.addi"() ({
  ^4():
    %5:2 = "arith.muli"() : () -> (i32, i32)
}, {}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"arith.addi\"() ({\
  \n  %x, %y = \"arith.muli\"() : () -> (i32, i32)\
  \n}, {}) : () -> ()"

/--
info: "arith.addi"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 12 : i32}> : () -> i32
    %6 = "arith.constant"() <{"value" = 0 : i32}> : () -> i32
    %7 = "arith.muli"(%5, %6) : (i32, i32) -> i32
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""arith.addi"() ({
  %a = "arith.constant"() <{ value = 12 : i32 }> : () -> i32
  %b = "arith.constant"() <{ value = 0 : i32 }> : () -> i32
  %c = "arith.muli"(%a, %b) : (i32, i32) -> i32
}) : () -> ()"#

/-- error: type mismatch for value %a: expected i32, got i64 -/
#guard_msgs in
#eval! testParseOp
  r#""arith.addi"() ({
  %a = "arith.constant"() <{ value = 0 : i64 }> : () -> i64
  %c = "arith.muli"(%a, %a) : (i32, i32) -> i32
}) : () -> ()"#

/-- error: operation 'arith.muli' declares 2 operand types, but 1 operands were provided -/
#guard_msgs in
#eval! testParseOp
  r#""arith.addi"() ({
  %a = "arith.constant"() <{ value = 0 : i64 }> : () -> i64
  %c = "arith.muli"(%a) : (i32, i32) -> i32
}) : () -> ()"#

/--
info: "builtin.module"() ({
  ^4():
    %5 = "arith.constant"() <{"value" = 13 : i64}> : () -> i64
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
^bb0:
  %a = "arith.constant"() <{ value = 13 : i64 }> : () -> i64
}) : () -> ()"#

/--
info: "builtin.module"() ({
  ^4(%arg4_0 : i32, %arg4_1 : i32):
    %5 = "arith.addi"(%arg4_0, %arg4_1) : (i32, i32) -> i32
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n^bb0(%x : i32, %y : i32):\
  \n  %a = \"arith.addi\"(%x, %y) : (i32, i32) -> (i32)\
  \n}) : () -> ()"

/--
info: "builtin.module"() ({
  ^4(%arg4_0 : i32, %arg4_1 : i32):
    %5 = "arith.addi"(%arg4_0, %arg4_1) <{"overflowFlags" = #arith.overflow<nsw, nuw>}> : (i32, i32) -> i32
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n^bb0(%x : i32, %y : i32):\
  \n  %a = \"arith.addi\"(%x, %y) <{ overflowFlags = #arith.overflow<nsw, nuw> }> : (i32, i32) -> \
  i32\
  \n}) : () -> ()"

/--
error: expected 'overflowFlags' to be an arith integer overflow flags attribute, but got 1 : i32
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n^bb0(%x : i32, %y : i32):\
  \n  %a = \"arith.addi\"(%x, %y) <{ overflowFlags = 1 : i32 }> : (i32, i32) -> i32\
  \n}) : () -> ()"

/--
info: "builtin.module"() ({
  ^4():
    "builtin.module"() ({
      ^6():
        %7 = "arith.constant"() <{"value" = 13 : i64}> : () -> i64
    }) : () -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "builtin.module"() ({
    %a = "arith.constant"() <{ value = 13 : i64 }> : () -> i64
  }) : () -> ()
}) : () -> ()"#

/--
info: "builtin.module"() ({
  ^4():
    "test.test"() [^5] : () -> ()
  ^5():
    "test.test"() [^7] : () -> ()
  ^7():
    "test.test"() [^5] : () -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n^bb0:\
  \n  \"test.test\"() [^bb1] : () -> ()\
  \n^bb1:\
  \n  \"test.test\"() [^bb2] : () -> ()\
  \n^bb2:\
  \n  \"test.test\"() [^bb1] : () -> ()\
  \n}) : () -> ()"

/--
info: "builtin.module"() ({
  ^4():
    "test.test"() [^5] ({}) : () -> ()
  ^5():
    "test.test"() : () -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n^bb0:\
  \n  \"test.test\"() [^bb1] ({}) : () -> ()\
  \n^bb1:\
  \n  \"test.test\"() : () -> ()\
  \n}) : () -> ()"

/--
info: "builtin.module"() ({
  ^4():
    %5:2 = "test.test"() : () -> (i32, i64)
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %x:2 = \"test.test\"() : () -> (i32, i64)\
  \n}) : () -> ()"

/--
info: "builtin.module"() ({
  ^4():
    %5:3 = "test.test"() : () -> (i10, i32, i64)
    %6 = "test.test"(%5#2, %5#0) : (i64, i10) -> i1
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %a, %x:2 = \"test.test\"() : () -> (i10, i32, i64)\
  \n  %b = \"test.test\"(%x#1, %a#0) : (i64, i10) -> i1\
  \n}) : () -> ()"

/-- error: invalid result index 2 for %a -/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %a:2 = \"test.test\"() : () -> (i32, i64)\
  \n  %b = \"test.test\"(%a#2) : (i32) -> i1\
  \n}) : () -> ()"

/-- error: type mismatch for value %a#1: expected i32, got i64 -/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %a:2 = \"test.test\"() : () -> (i32, i64)\
  \n  %b = \"test.test\"(%a#1) : (i32) -> i1\
  \n}) : () -> ()"

/-- error: operation 'test.test' declares 4 result types, but 3 result values were provided -/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %a, %b:2 = \"test.test\"() : () -> (i1, i2, i3, i4)\
  \n}) : () -> ()"

/-- error: operation 'test.test' declares 2 result types, but 3 result values were provided -/
#guard_msgs in
#eval! testParseOp "\"builtin.module\"() ({\
  \n  %a:2, %b = \"test.test\"() : () -> (i1, i2)\
  \n}) : () -> ()"

/-- error: use of undefined value %a -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "test.test"(%a) : (i32) -> ()
}) : () -> ()"#

/-- error: use of undefined value %a -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "test.test"(%a#2) : (i32) -> ()
}) : () -> ()"#

/-- error: use of undefined value %a -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "test.test"() ({
    %a = "test.test"() : () -> i32
  }) : () -> ()
  "test.test"(%a) : (i32) -> ()
}) : () -> ()"#

/-- error: value %a has already been defined -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  %a = "test.test"() : () -> i32
  %a = "test.test"() : () -> i32
}) : () -> ()"#

/-- error: value %a has already been defined -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  %a = "test.test"() : () -> i32
  "test.test"() ({
    %a = "test.test"() : () -> i32
  }) : () -> ()
}) : () -> ()"#

/-- error: value %a has already been defined -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
^bb0:
  %a = "test.test"() : () -> i32
^bb1:
  %a = "test.test"() : () -> i32
}) : () -> ()"#

/-!
## Forward references to SSA values

The parser accepts textual forward references to SSA values by creating a placeholder
for the not-yet-defined value and resolving it once the definition is parsed. Dominance
is not checked by the parser.
-/

/--
info: "builtin.module"() ({
  ^4():
    "test.test"() [^5] : () -> ()
  ^5():
    "test.test"(%10) : (i32) -> ()
  ^9():
    %10 = "test.test"() : () -> i32
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
^bb0:
  "test.test"() [^bb1] : () -> ()
^bb1:
  "test.test"(%v) : (i32) -> ()
^bb2:
  %v = "test.test"() : () -> i32
}) : () -> ()"#

/--
info: "builtin.module"() ({
  ^4():
    %6 = "test.test"(%7) : (i32) -> i32
    %7 = "test.test"() : () -> i32
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  %b = "test.test"(%a) : (i32) -> i32
  %a = "test.test"() : () -> i32
}) : () -> ()"#

/--
info: "builtin.module"() ({
  ^4():
    "test.test"() [^5] : () -> ()
  ^5():
    %8 = "test.test"(%10#1) : (i64) -> i32
  ^9():
    %10:2 = "test.test"() : () -> (i32, i64)
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
^bb0:
  "test.test"() [^bb1] : () -> ()
^bb1:
  %b = "test.test"(%a#1) : (i64) -> i32
^bb2:
  %a:2 = "test.test"() : () -> (i32, i64)
}) : () -> ()"#

/-- error: definition of value %a#0 has type i64 but was used with type i32 -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  %b = "test.test"(%a) : (i32) -> i32
  %a = "test.test"() : () -> i64
}) : () -> ()"#

/-- error: type mismatch for value %a: expected i64, got i32 -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  %b = "test.test"(%a) : (i32) -> i32
  %c = "test.test"(%a) : (i64) -> i32
  %a = "test.test"() : () -> i32
}) : () -> ()"#

-- A forward reference resolves to the first textual definition of the name, even one inside
-- a nested region (MLIR's generic-form parser keeps a flat SSA name table). Legality under
-- dominance / IsolatedFromAbove is deferred to future implementation (for details see
-- `ForwardValue` in `Veir.Parser.MlirParser`).
/--
info: "builtin.module"() ({
  ^4():
    "test.test"(%9) : (i32) -> ()
    "test.test"() ({
      ^8():
        %9 = "test.test"() : () -> i32
    }) : () -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "test.test"(%a) : (i32) -> ()
  "test.test"() ({
    %a = "test.test"() : () -> i32
  }) : () -> ()
}) : () -> ()"#

/-- error: use of undefined value %a -/
#guard_msgs in
#eval! testParseOp
  r#""builtin.module"() ({
  "test.test"(%a) : (i32) -> ()
}) : () -> ()"#

/-! ## Type aliases -/

/--
info: "builtin.module"() ({
  ^4():
    "func.func"() <{"function_type" = (i32) -> i32, "sym_name" = "f"}> ({
      ^6(%arg6_0 : i32):
        %7 = "arith.constant"() <{"value" = 1 : i32}> : () -> i32
        %8 = "arith.addi"(%arg6_0, %7) : (i32, i32) -> i32
        "func.return"(%8) : (i32) -> ()
    }) : () -> ()
}) : () -> ()
-/
#guard_msgs in
#eval! testParseOp
  r#"!int = i32
!fn = (!int) -> !int
"builtin.module"() ({
  "func.func"() <{function_type = !fn, sym_name = "f"}> ({
  ^bb0(%a: !int):
    %c = "arith.constant"() <{value = 1 : !int}> : () -> !int
    %s = "arith.addi"(%a, %c) : (!int, !int) -> !int
    "func.return"(%s) : (!int) -> ()
  }) : () -> ()
}) : () -> ()"#

/-- error: redefinition of type alias id 'int' -/
#guard_msgs in
#eval! testParseOp
  r#"!int = i32
!int = i64
"builtin.module"() ({}) : () -> ()"#

/-- error: type names with a '.' are reserved for dialect-defined names -/
#guard_msgs in
#eval! testParseOp
  r#"!my.int = i32
"builtin.module"() ({}) : () -> ()"#

/-- error: expected '=' in type alias definition -/
#guard_msgs in
#eval! testParseOp
  r#"!int i32
"builtin.module"() ({}) : () -> ()"#

/-- error: undefined symbol alias id 'other' -/
#guard_msgs in
#eval! testParseOp
  r#"!int = !other
"builtin.module"() ({}) : () -> ()"#

/-- error: type '!foo.bar' is not registered. Consider using --allow-unregistered-dialect. -/
#guard_msgs in
#eval! testParseOp
  r#"!t = !foo.bar
"builtin.module"() ({}) : () -> ()"#
