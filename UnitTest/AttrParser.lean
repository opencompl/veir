import Veir.Parser.AttrParser
import Veir.IR.Basic

open Veir
open Veir.Parser
open Veir.Parser.ParserError
open Veir.AttrParser
open Veir.Attribute

/--
  Run parseOptionalType on the given input string.
-/
def testOptionalType (s : String) (allowUnregisteredDialect : Bool := false) :
    Except ParserError (Option TypeAttr) := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseOptionalType.run' { allowUnregisteredDialect } parser

/--
  Run parseType on the given input string.
-/
def testType (s : String) (allowUnregisteredDialect : Bool := false) :
    Except ParserError TypeAttr := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseType.run' { allowUnregisteredDialect } parser

/-- Build the alias map of an `AttrParserState` from `(name, type)` pairs. -/
def aliasMap (aliases : List (String × TypeAttr)) : Std.HashMap ByteArray TypeAttr :=
  aliases.foldl (fun map (name, type) => map.insert name.toByteArray type) {}

/--
  Run parseType on the given input string with the given type aliases in scope.
-/
def testTypeWithAliases (s : String) (aliases : List (String × TypeAttr))
    (allowUnregisteredDialect : Bool := false) : Except ParserError TypeAttr := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseType.run' { allowUnregisteredDialect, typeAliases := aliasMap aliases } parser

/--
  Run parseAttribute on the given input string with the given type aliases in scope.
-/
def testAttrWithAliases (s : String) (aliases : List (String × TypeAttr))
    (allowUnregisteredDialect : Bool := false) : Except ParserError Attribute := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseAttribute.run' { allowUnregisteredDialect, typeAliases := aliasMap aliases } parser

/-- Build the alias map of an `AttrParserState` from `(name, attribute)` pairs. -/
def attrAliasMap (aliases : List (String × Attribute)) : Std.HashMap ByteArray Attribute :=
  aliases.foldl (fun map (name, attr) => map.insert name.toByteArray attr) {}

/--
  Run parseAttribute on the given input string with the given attribute aliases in scope.
-/
def testAttrWithAttrAliases (s : String) (aliases : List (String × Attribute))
    (allowUnregisteredDialect : Bool := false) : Except ParserError Attribute := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseAttribute.run' { allowUnregisteredDialect, attrAliases := attrAliasMap aliases } parser

/--
  Run parseOptionalAttr on the given input string.
-/
def testOptionalAttr (s : String) (allowUnregisteredDialect : Bool := false) :
    Except ParserError (Option Attribute) := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseOptionalAttribute.run' { allowUnregisteredDialect } parser

/--
  Run parseType on the given input string.
-/
def testAttr (s : String) (allowUnregisteredDialect : Bool := false) :
    Except ParserError Attribute := do
  let parser ← ParserState.fromInput (s.toByteArray)
  parseAttribute.run' { allowUnregisteredDialect } parser

/--
  Test that parsing a type in the given string succeeds and matches the expected type.
-/
def expectSuccessType (s : String) (expected : TypeAttr)
    (allowUnregisteredDialect : Bool := false) : Bool :=
  testOptionalType s allowUnregisteredDialect = .ok (some expected) ∧
  testType s allowUnregisteredDialect = .ok expected

/--
   Test that parsing an attribute in the given string succeeds and matches the expected attribute.
-/
def expectSuccessAttr (s : String) (expected : Attribute)
    (allowUnregisteredDialect : Bool := false) : Bool :=
  testOptionalAttr s allowUnregisteredDialect = .ok (some expected) ∧
  testAttr s allowUnregisteredDialect = .ok expected

/--
   Build a `FloatAttr` from an IEEE-754 bit pattern (given as a `Nat`), for use in assertions.
-/
def fpAttr (type : FloatType) (bits : Nat) : FloatAttr :=
  FloatAttr.mk type (.ofNat _ bits)

/--
  Extract the message and byte offset of a parser error, so tests can assert
  both the message and the source location.
-/
def errorInfo (e : ParserError) : String × Option Nat :=
  (e.msg, e.pos.map (·.byteOffset))

/--
  Test that parsing a type in the given string returns none in the parseOptional variant,
  and returns the expected error and byte offset in the parse variant.
-/
def expectMissingType (s : String) : Bool :=
  testOptionalType s = .ok none
    && (testType s).mapError errorInfo = .error ("type expected", some 0)

/--
  Test that parsing an attribute in the given string returns none in the parseOptional variant,
  and returns the expected error and byte offset in the parse variant.
-/
def expectMissingAttr (s : String) : Bool :=
  testOptionalAttr s = .ok none
    && (testAttr s).mapError errorInfo = .error ("attribute expected", some 0)

/--
  Test that parsing a type in the given string returns the expected error and byte offset
  in both variants.
-/
def expectErrorType (s : String) (expected : String) (pos : Option Nat)
    (allowUnregisteredDialect : Bool := false) : Bool :=
  (testOptionalType s allowUnregisteredDialect).mapError errorInfo = .error (expected, pos)
    && (testType s allowUnregisteredDialect).mapError errorInfo = .error (expected, pos)

/--
  Test that parsing an attribute in the given string returns the expected error and byte offset
  in both variants.
-/
def expectErrorAttr (s : String) (expected : String) (pos : Option Nat)
    (allowUnregisteredDialect : Bool := false) : Bool :=
  (testOptionalAttr s allowUnregisteredDialect).mapError errorInfo = .error (expected, pos)
    && (testAttr s allowUnregisteredDialect).mapError errorInfo = .error (expected, pos)

/--
  Test that parsing an attribute and printing it back reproduces the input text exactly.
-/
def expectRoundTripAttr (s : String) (allowUnregisteredDialect : Bool := false) : Bool :=
  (testAttr s allowUnregisteredDialect).map Attribute.toString = .ok s

/--
  Macro to simplify test assertions. Wraps the test in #guard_msgs and #eval,
  expecting the result to be `true`.
-/
macro "#assert " e:term : command =>
  `(command| /--
    info: true
  -/
  #guard_msgs in
  #eval $e)

/-! ## General errors -/

#assert expectErrorType "\"" "expected '\"' in string literal" none
#assert expectMissingType "foo"
#assert expectMissingAttr "i0x4"

/-! ## Integer types -/

#assert expectSuccessType "i32" (IntegerType.signless 32)
#assert expectSuccessType "i0" (IntegerType.signless 0)
#assert expectMissingType "i0x4"

/-! ## Types parsed as attributes -/

#assert expectSuccessAttr "i32" (IntegerType.signless 32)

/-! ## Vector types -/

#assert expectSuccessType "vector<4xi32>" (VectorType.mk #[4] (IntegerType.signless 32) #[])
#assert expectSuccessType "vector<2x4xf64>" (VectorType.mk #[2, 4] FloatType.f64 #[])
#assert expectSuccessType "vector<2 x 4 x i32>" (VectorType.mk #[2, 4] (IntegerType.signless 32) #[])
#assert expectSuccessType "vector<i32>" (VectorType.mk #[] (IntegerType.signless 32) #[])
#assert expectSuccessAttr "vector<4xi32>" (VectorType.mk #[4] (IntegerType.signless 32) #[])
#assert ToString.toString (VectorType.mk #[2, 4] (IntegerType.signless 32) #[] : VectorType) ==
  "vector<2x4xi32>"
#assert ToString.toString (VectorType.mk #[] (IntegerType.signless 32) #[] : VectorType) == "vector<i32>"

/-! ### Scalable vectors -/

#assert expectSuccessType "vector<[4]xi32>" (VectorType.mk #[4] (IntegerType.signless 32) #[true])
#assert expectSuccessType "vector<[ 4 ] x i32>"
  (VectorType.mk #[4] (IntegerType.signless 32) #[true])
#assert expectSuccessType "vector<2x[4]xi8>"
  (VectorType.mk #[2, 4] (IntegerType.signless 8) #[false, true])
#assert expectSuccessType "vector<[2]x[4]xi8>"
  (VectorType.mk #[2, 4] (IntegerType.signless 8) #[true, true])
-- A fixed-size vector has no scalable-dimension flags at all.
#assert expectSuccessType "vector<4xi32>" (VectorType.mk #[4] (IntegerType.signless 32) #[])
#assert ToString.toString (VectorType.mk #[4] (IntegerType.signless 32) #[true] : VectorType) ==
  "vector<[4]xi32>"
#assert ToString.toString
  (VectorType.mk #[2, 4] (IntegerType.signless 8) #[false, true] : VectorType) == "vector<2x[4]xi8>"
#assert (VectorType.mk #[4] (IntegerType.signless 32) #[true] : VectorType) !=
  VectorType.mk #[4] (IntegerType.signless 32) #[]
#assert expectErrorType "vector<[4xi32>" "Expected punctuation ']'" (some 9)
#assert expectErrorType "vector<[]xi32>" "expected a scalable dimension size" (some 8)
#assert expectErrorType "vector<[0]xi32>" "0 is not a supported dimension" (some 8)
#assert expectErrorType "tensor<[4]xi32>" "tensor element type expected" (some 7)
#assert expectErrorType "vector<4x>" "vector element type expected" (some 9)
#assert expectErrorType "vector<0xi32>" "0 is not a supported dimension" (some 7)
#assert expectErrorType "vector<0x32xi32>" "0 is not a supported dimension" (some 7)

/-! ## Tensor types -/

#assert expectSuccessType "tensor<4xf32>" (TensorType.mk #[4] FloatType.f32)
#assert expectSuccessType "tensor<2x4xi32>" (TensorType.mk #[2, 4] (IntegerType.signless 32))
#assert expectSuccessType "tensor<2 x 4 x i32>" (TensorType.mk #[2, 4] (IntegerType.signless 32))
#assert expectSuccessType "tensor<f32>" (TensorType.mk #[] FloatType.f32)
#assert expectSuccessAttr "tensor<4xf32>" (TensorType.mk #[4] FloatType.f32)
#assert ToString.toString (TensorType.mk #[2, 4] (IntegerType.signless 32) : TensorType) ==
  "tensor<2x4xi32>"
#assert ToString.toString (TensorType.mk #[] FloatType.f32 : TensorType) == "tensor<f32>"
#assert expectSuccessType "tensor<0xf32>" (TensorType.mk #[0] FloatType.f32)
#assert expectSuccessType "tensor<4x0xi32>" (TensorType.mk #[4, 0] (IntegerType.signless 32))
#assert expectErrorType "tensor<4x>" "tensor element type expected" (some 9)
#assert expectErrorType "tensor<?xf32>" "dynamic and unranked tensor types are not supported" (some 7)
#assert expectErrorType "tensor<4x?xf32>" "dynamic and unranked tensor types are not supported"
  (some 9)
#assert expectErrorType "tensor<*xf32>" "dynamic and unranked tensor types are not supported" (some 7)
#assert expectErrorType "tensor<4xtensor<2xf32>>" "invalid tensor element type" (some 9)
#assert expectErrorType "tensor<4x() -> ()>" "invalid tensor element type" (some 9)
#assert expectErrorType "vector<4xtensor<2xf32>>" "invalid vector element type" (some 9)

/-! ## Integer attributes -/

#assert expectErrorAttr "0 : 2" "integer or float type expected after ':' in numeric attribute" (some 4)
#assert expectSuccessAttr "0 : i32" (IntegerAttr.mk 0 (IntegerType.signless 32))
#assert expectSuccessAttr "false" (IntegerAttr.mk 0 (IntegerType.signless 1))
#assert expectSuccessAttr "true" (IntegerAttr.mk 1 (IntegerType.signless 1))

-- MLIR rejects a minus sign on zero, in decimal and hex, even at width zero.
#assert [0, 1, 8, 64].all fun width =>
  ["0", "0x0"].all fun zero =>
    expectErrorAttr s!"-{zero} : i{width}"
      "integer constant out of range for attribute" (some 1) &&
    expectSuccessAttr s!"{zero} : i{width}" (IntegerAttr.mk 0 (IntegerType.signless width))

/-! ## Index attributes -/

#assert expectSuccessAttr "4 : index" (IndexAttr.mk 4)
#assert expectRoundTripAttr "-1 : index"
-- MLIR stores index attributes as 64-bit integers, so only [-2^63, 2^63) fits.
#assert expectSuccessAttr "9223372036854775807 : index" (IndexAttr.mk (2 ^ 63 - 1))
#assert expectSuccessAttr "-9223372036854775808 : index" (IndexAttr.mk (-2 ^ 63))
#assert expectErrorAttr "9223372036854775808 : index"
  "integer constant out of range for attribute" (some 0)
#assert expectErrorAttr "-9223372036854775809 : index"
  "integer constant out of range for attribute" (some 1)
#assert expectErrorAttr "-0 : index" "integer constant out of range for attribute" (some 1)
#assert expectErrorAttr "1.5 : index" "integer literal expected in index attribute" (some 11)

/-! ## Integer overflow flags attributes -/

#assert expectSuccessAttr "#arith.overflow<none>" (ArithIntegerOverflowFlagsAttr.mk false false)
#assert expectSuccessAttr "#arith.overflow<nsw>" (ArithIntegerOverflowFlagsAttr.mk true false)
#assert expectSuccessAttr "#arith.overflow<nuw>" (ArithIntegerOverflowFlagsAttr.mk false true)
#assert expectSuccessAttr "#arith.overflow<nsw, nuw>" (ArithIntegerOverflowFlagsAttr.mk true true)
#assert expectErrorAttr "#arith.overflow<>"
  "expected integer overflow flag to be one of: none, nsw, nuw" (some 16)

/-! ## Float types -/

#assert expectSuccessType "f16" FloatType.f16
#assert expectSuccessType "f32" FloatType.f32
#assert expectSuccessType "f64" FloatType.f64
#assert expectSuccessType "bf16" FloatType.bf16
#assert expectSuccessType "f8E5M2" FloatType.f8E5M2
#assert expectSuccessType "f8E4M3FN" FloatType.f8E4M3FN
#assert expectSuccessType "f8E4M3FNUZ" FloatType.f8E4M3FNUZ
#assert expectSuccessType "f80" FloatType.f80
#assert expectSuccessType "f128" FloatType.f128
-- Unknown / unsupported float widths are not types.
#assert expectMissingType "f8"
#assert expectMissingType "f256"
#assert expectSuccessAttr "f64" FloatType.f64

/-! ## Float attributes -/

-- Exactly representable values (positive and negative).
#assert expectSuccessAttr "1.0 : f64"  (fpAttr FloatType.f64 0x3ff0000000000000)
#assert expectSuccessAttr "1.5 : f64"  (fpAttr FloatType.f64 0x3ff8000000000000)
#assert expectSuccessAttr "-1.5 : f64" (fpAttr FloatType.f64 0xbff8000000000000)
#assert expectSuccessAttr "2.25 : f64" (fpAttr FloatType.f64 0x4002000000000000)
#assert expectSuccessAttr "-2.25 : f64" (fpAttr FloatType.f64 0xc002000000000000)
#assert expectSuccessAttr "3.5 : f64"  (fpAttr FloatType.f64 0x400c000000000000)
#assert expectSuccessAttr "100.0 : f64" (fpAttr FloatType.f64 0x4059000000000000)
#assert expectSuccessAttr "1000.0 : f64" (fpAttr FloatType.f64 0x408f400000000000)
-- Values not exactly representable in binary (round to nearest, ties to even).
#assert expectSuccessAttr "0.1 : f64" (fpAttr FloatType.f64 0x3fb999999999999a)
-- Zero and negative zero.
#assert expectSuccessAttr "0.0 : f64"  (fpAttr FloatType.f64 0x0000000000000000)
#assert expectSuccessAttr "-0.0 : f64" (fpAttr FloatType.f64 0x8000000000000000)
-- Other float types.
#assert expectSuccessAttr "1.0 : f32"   (fpAttr FloatType.f32 0x3f800000)
#assert expectSuccessAttr "1.5 : f32"   (fpAttr FloatType.f32 0x3fc00000)
#assert expectSuccessAttr "-2.25 : f32" (fpAttr FloatType.f32 0xc0100000)
#assert expectSuccessAttr "0.1 : f32"   (fpAttr FloatType.f32 0x3dcccccd)
#assert expectSuccessAttr "1.5 : f16"   (fpAttr FloatType.f16 0x3e00)
#assert expectSuccessAttr "2.25 : f16"  (fpAttr FloatType.f16 0x4080)
#assert expectSuccessAttr "1.5 : bf16"  (fpAttr FloatType.bf16 0x3fc0)
#assert expectSuccessAttr "0.125 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0x20)
#assert expectSuccessAttr "7.701 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0x4f)
#assert expectSuccessAttr "448.0 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0x7e)
#assert expectSuccessAttr "0.125 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x28)
#assert expectSuccessAttr "7.701 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x57)
-- Scientific Notation.
#assert expectSuccessAttr "1.3e7 : f32" (fpAttr FloatType.f32 0x4b465d40)
#assert expectSuccessAttr "1.3e-5 : f32" (fpAttr FloatType.f32 0x375a1a93)
#assert expectSuccessAttr "-2.2e+8 : f32" (fpAttr FloatType.f32 0xcd51cef0)
#assert expectSuccessAttr "19.80e5 : f32" (fpAttr FloatType.f32 0x49f1b300)
#assert expectSuccessAttr "100000000000000000000000000000000000000000000000000.0e-50 : f32"
  (fpAttr FloatType.f32 0x3f800000)
#assert expectSuccessAttr "1.0e60 : f32" (fpAttr FloatType.f32 0x7f800000)
#assert expectSuccessAttr "1.0e-40 : f32" (fpAttr FloatType.f32 0x000116c2)
-- Minimum subnormal number
#assert expectSuccessAttr "1.0e-45 : f32" (fpAttr FloatType.f32 1)
#assert expectSuccessAttr "1.0e-100 : f32" (fpAttr FloatType.f32 0)
-- Maximum normal number
#assert expectSuccessAttr "3.4028235e38 : f32" (fpAttr FloatType.f32 0x7f7fffff)
-- Values in the binade above the largest finite number round to a signed
-- infinity, not to a NaN.
#assert expectSuccessAttr "3.5e38 : f32" (fpAttr FloatType.f32 0x7f800000)
#assert expectSuccessAttr "-3.5e38 : f32" (fpAttr FloatType.f32 0xff800000)
#assert expectSuccessAttr "2.0e308 : f64" (fpAttr FloatType.f64 0x7ff0000000000000)
#assert expectSuccessAttr "70000.0 : f16" (fpAttr FloatType.f16 0x7c00)
#assert expectSuccessAttr "4.0e38 : bf16" (fpAttr FloatType.bf16 0x7f80)
#assert expectSuccessAttr "1.0e5 : f8E5M2" (fpAttr FloatType.f8E5M2 0x7c)
-- Formats without infinity overflow to a NaN instead: f8E4M3FN to the
-- all-ones pattern (sign preserved), f8E4M3FNUZ to the repurposed
-- negative-zero pattern.
#assert expectSuccessAttr "500.0 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0x7f)
#assert expectSuccessAttr "-500.0 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0xff)
#assert expectSuccessAttr "480.0 : f8E4M3FN" (fpAttr FloatType.f8E4M3FN 0x7f)
#assert expectSuccessAttr "300.0 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x80)
#assert expectSuccessAttr "-300.0 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x80)
-- 248.0 ties between 240.0 and the (unrepresentable) next slot, and rounds to the NaN.
#assert expectSuccessAttr "248.0 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x80)
-- 240.0 is the largest finite f8E4M3FNUZ value (0x7f is not a NaN in this format).
#assert expectSuccessAttr "240.0 : f8E4M3FNUZ" (fpAttr FloatType.f8E4M3FNUZ 0x7f)
-- x87 extended precision stores the leading bit of the significand explicitly.
#assert expectSuccessAttr "1.5 : f80" (fpAttr FloatType.f80 0x3fffc000000000000000)
#assert expectSuccessAttr "-2.25 : f80" (fpAttr FloatType.f80 0xc0009000000000000000)
-- Largest finite value of f80.
#assert expectSuccessAttr "1.189731495357231765021e+4932 : f80"
  (fpAttr FloatType.f80 0x7ffeffffffffffffffff)
-- Values above it overflow to infinity, whose mantissa keeps the explicit leading bit.
#assert expectSuccessAttr "1.2e4932 : f80" (fpAttr FloatType.f80 0x7fff8000000000000000)
-- Smallest subnormal value of f80.
#assert expectSuccessAttr "3.645199531882474602528e-4951 : f80" (fpAttr FloatType.f80 0x1)
-- An ordinary subnormal value, without the leading 1 in the mantissa.
#assert expectSuccessAttr "1.282540566677892115121e-4937 : f80"
  (fpAttr FloatType.f80 0x00000000200000000000)
-- IEEE binary128.
#assert expectSuccessAttr "1.5 : f128" (fpAttr FloatType.f128 0x3fff8000000000000000000000000000)
-- Omitted numbers after the decimal point.
#assert expectSuccessAttr "1. : f32" (fpAttr FloatType.f32 0x3f800000)
-- A 0x-prefixed hexadecimal literal is accepted as the raw IEEE-754 bit pattern of the type.
#assert expectSuccessAttr "0x3f000000 : f32" (fpAttr FloatType.f32 0x3f000000)
#assert expectSuccessAttr "0x3ff8000000000000 : f64" (fpAttr FloatType.f64 0x3ff8000000000000)
-- But a hexadecimal preceded by minus sign is not.
#assert expectErrorAttr "-0x3f000000 : f32"
  "unexpected '-' before float bit pattern" (some 1)
-- A decimal integer literal is not a valid bit pattern for a float type (only 0x... hex is).
#assert expectErrorAttr "1 : f64"
  "expected a decimal float or 0x-prefixed hex bit pattern in float attribute" (some 0)
#assert expectErrorAttr "10 : f32"
  "expected a decimal float or 0x-prefixed hex bit pattern in float attribute" (some 0)
#assert expectErrorAttr "-10 : f32"
  "unexpected '-' before float bit pattern" (some 1)
-- A hex bit pattern must fit in the type's bitwidth; a wider one is rejected,
-- not silently truncated to the type's low bits.
#assert expectSuccessAttr "0xffffffff : f32" (fpAttr FloatType.f32 0xffffffff)
#assert expectSuccessAttr "0xffff : f16" (fpAttr FloatType.f16 0xffff)
#assert expectErrorAttr "0x100000000 : f32"
  "hexadecimal float constant out of range for type" (some 0)
#assert expectErrorAttr "0xdeadbeefdeadbeef : f32"
  "hexadecimal float constant out of range for type" (some 0)
#assert expectErrorAttr "0x10000 : f16"
  "hexadecimal float constant out of range for type" (some 0)
#assert expectErrorAttr "0x10000000000000000 : f64"
  "hexadecimal float constant out of range for type" (some 0)
-- Bad floating point types.
#assert expectErrorAttr "1.5 : f900"
  "integer or float type expected after ':' in numeric attribute" (some 6)
#assert expectErrorAttr "1.5 : i32"
  "integer literal expected in integer attribute" (some 9)
-- Bad floating point syntax.
-- MLIR only allows: [-+]?[0-9]+[.][0-9]*([eE][-+]?[0-9]+)?
#assert expectErrorAttr "1.5.2 : f32"
  "expected three consecutive '.' for an ellipsis" none
#assert expectErrorAttr "1.2. : f32"
  "expected three consecutive '.' for an ellipsis" none
#assert expectErrorAttr ".1 : f32"
  "expected three consecutive '.' for an ellipsis" none
#assert expectErrorAttr "1.0e*8 : f32"
  "Expected punctuation ':'" (some 4)
#assert expectErrorAttr "1e1 : f32"
  "Expected punctuation ':'" (some 1)
#assert expectErrorAttr "1.0e1e1 : f32"
  "Expected punctuation ':'" (some 5)


/-! ## String attributes -/

#assert expectSuccessAttr "\"hello\"" (StringAttr.mk "hello".toByteArray)
#assert expectSuccessAttr "\"\"" (StringAttr.mk "".toByteArray)
#assert expectSuccessAttr "\"\\\"\"" (StringAttr.mk "\"".toByteArray)
#assert expectSuccessAttr "\"hello world\"" (StringAttr.mk "hello world".toByteArray)
#assert expectMissingAttr "hello"  -- bare identifier, not a string attribute

/-! ## Unit attribute -/

#assert expectSuccessAttr "unit" (UnitAttr.mk)
#assert expectMissingAttr "foo"

/-! ## Dictionary attribute -/

#assert expectSuccessAttr "{}" (DictionaryAttr.mk #[])
#assert expectSuccessAttr "{ foo = \"hello\" }"
  (DictionaryAttr.mk #[("foo".toByteArray, StringAttr.mk "hello".toByteArray)])
#assert expectSuccessAttr "{x}" (DictionaryAttr.mk #[("x".toByteArray, UnitAttr.mk)])
#assert expectSuccessAttr "{ a, b }"
  (DictionaryAttr.mk #[("a".toByteArray, UnitAttr.mk), ("b".toByteArray, UnitAttr.mk)])
/- Test unsorted keys -/
#assert expectSuccessAttr "{ b = unit, a = \"hello\" }"
  (DictionaryAttr.mk #[("a".toByteArray, StringAttr.mk "hello".toByteArray), ("b".toByteArray, UnitAttr.mk)])

/-! ## Array attribute -/

#assert expectSuccessAttr "[]" (ArrayAttr.mk #[])
#assert expectSuccessAttr "[unit]" (ArrayAttr.mk #[UnitAttr.mk])
#assert expectSuccessAttr "[1 : i32, \"foo\"]"
  (ArrayAttr.mk #[IntegerAttr.mk 1 (IntegerType.signless 32), StringAttr.mk "foo".toByteArray])
#assert expectSuccessAttr "[[]]" (ArrayAttr.mk #[ArrayAttr.mk #[]])

/-! ## Dense array attribute -/

#assert expectSuccessAttr "array<i8>" (DenseArrayAttr.mk (IntegerType.signless 8) #[])
#assert expectSuccessAttr "array<i32: 10, 42>" (DenseArrayAttr.mk (IntegerType.signless 32) #[10, 42])
#assert expectSuccessAttr "array<i64: -1>" (DenseArrayAttr.mk (IntegerType.signless 64) #[-1])
#assert expectSuccessAttr "array<i16: 0>" (DenseArrayAttr.mk (IntegerType.signless 16) #[0])
#assert expectErrorAttr "array<>" "integer type expected in dense array attribute" (some 6)

/-! ## Dense elements attribute -/

#assert expectSuccessAttr "dense<0> : tensor<4xi8>" (DenseElementsAttr.mk "0" "tensor<4xi8>")
#assert expectSuccessAttr "dense<0> : vector<4xi8>" (DenseElementsAttr.mk "0" "vector<4xi8>")
#assert expectSuccessAttr "dense<[32, 64]> : vector<2xi64>"
  (DenseElementsAttr.mk "[32, 64]" "vector<2xi64>")
#assert expectSuccessAttr "dense<0> : vector<[4]xi8>" (DenseElementsAttr.mk "0" "vector<[4]xi8>")
#assert expectErrorAttr "dense<0> : memref<4xi8>"
  "'tensor' or 'vector' type expected in dense elements attribute" (some 11)

/-! ## Unregistered dialect type -/

#assert expectSuccessType "!foo.bar" ⟨UnregisteredAttr.mk "!foo.bar" true none, by grind⟩ true
#assert expectSuccessType "!foo<bar>" ⟨UnregisteredAttr.mk "!foo<bar>" true none, by grind⟩ true
#assert expectSuccessType "!test.test<bar>" ⟨UnregisteredAttr.mk "!test.test<bar>" true none, by grind⟩ true

#assert expectErrorType "!foo.bar" "type '!foo.bar' is not registered. Consider using --allow-unregistered-dialect." (some 0) false
#assert expectErrorType "!foo<bar>" "type '!foo' is not registered. Consider using --allow-unregistered-dialect." (some 0) false
#assert expectErrorType "!test.test<bar>" "type '!test.test' is not registered. Consider using --allow-unregistered-dialect." (some 0) false


/-! ## Type aliases -/

-- An alias resolves to its definition and needs no unregistered-dialect flag.
#assert (testTypeWithAliases "!int" [("int", (IntegerType.signless 32))] = .ok (IntegerType.signless 32))
#assert (testTypeWithAliases "!int" [("int", (IntegerType.signless 32))] true = .ok (IntegerType.signless 32))
-- Aliases resolve inside compound types.
#assert (testTypeWithAliases "!llvm.array<2 x !int>" [("int", (IntegerType.signless 32))]
  = .ok (LLVM.ArrayType.mk 2 (IntegerType.signless 32)))
#assert ((testTypeWithAliases "(!int) -> !int" [("int", (IntegerType.signless 32))]).map (·.val)
  = .ok (.functionType (FunctionType.mk #[IntegerType.signless 32]
      #[IntegerType.signless 32] (isVarArg := false))))
-- An alias may stand for a dialect type.
#assert (testTypeWithAliases "!p" [("p", LLVM.PointerType.mk)] = .ok LLVM.PointerType.mk)
-- An undefined alias is an error whether or not unregistered dialects are allowed.
#assert ((testTypeWithAliases "!int" []).mapError errorInfo
  = .error ("undefined symbol alias id 'int'", some 0))
#assert ((testTypeWithAliases "!int" [] true).mapError errorInfo
  = .error ("undefined symbol alias id 'int'", some 0))
-- A dialect dot or an adjacent body is a dialect type, not an alias; rejected here as unregistered.
#assert ((testTypeWithAliases "!foo.bar" [("foo", (IntegerType.signless 32))]).mapError errorInfo
  = .error ("type '!foo.bar' is not registered. Consider using --allow-unregistered-dialect.", some 0))
#assert ((testTypeWithAliases "!foo<bar>" [("foo", (IntegerType.signless 32))]).mapError errorInfo
  = .error ("type '!foo' is not registered. Consider using --allow-unregistered-dialect.", some 0))
#assert ((testTypeWithAliases "!foo <bar>" [] true).mapError errorInfo
  = .error ("undefined symbol alias id 'foo'", some 0))
-- Aliases also resolve where a specific builtin type is required.
#assert (testAttrWithAliases "1 : !int" [("int", (IntegerType.signless 32))]
  = .ok (IntegerAttr.mk 1 (IntegerType.signless 32)))
#assert (testAttrWithAliases "4 : !idx" [("idx", IndexType.mk)] = .ok (IndexAttr.mk 4))
#assert (testAttrWithAliases "array<!int: 1, 2>" [("int", (IntegerType.signless 32))]
  = .ok (DenseArrayAttr.mk (IntegerType.signless 32) #[1, 2]))
#assert (testTypeWithAliases "!cuda_tile.ptr<!int>" [("int", (IntegerType.signless 32))]
  = .ok (CudaTile.PointerType.mk (IntegerType.signless 32)))
#assert (testTypeWithAliases "!hw.modty<input a : !int>" [("int", (IntegerType.signless 32))]
  = .ok (HW.ModuleType.mk #[{ dir := .input, name := "a", type := (IntegerType.signless 32) }]))
-- An alias for another kind of type is rejected at the alias with the position's own message.
#assert ((testAttrWithAliases "array<!p: 1>" [("p", LLVM.PointerType.mk)]).mapError errorInfo
  = .error ("integer type expected in dense array attribute", some 6))
#assert ((testAttrWithAliases "1 : !p" [("p", LLVM.PointerType.mk)]).mapError errorInfo
  = .error ("integer or float type expected after ':' in numeric attribute", some 4))

/-! ## Attribute aliases -/

-- An alias resolves to its definition and needs no unregistered-dialect flag.
#assert (testAttrWithAttrAliases "#one" [("one", (IntegerAttr.mk 1 (IntegerType.signless 32) : Attribute))]
  = .ok (IntegerAttr.mk 1 (IntegerType.signless 32)))
#assert (testAttrWithAttrAliases "#one" [("one", (IntegerAttr.mk 1 (IntegerType.signless 32) : Attribute))] true
  = .ok (IntegerAttr.mk 1 (IntegerType.signless 32)))
-- An alias defines the attribute ahead of time, use the alias inline.
#assert (testAttrWithAttrAliases "#kind" [("kind", (VectorKindAttr.mk "add" : Attribute))]
  = .ok (VectorKindAttr.mk "add"))
-- An alias may stand for any attribute kind.
#assert (testAttrWithAttrAliases "#s" [("s", (StringAttr.mk "hi".toByteArray : Attribute))]
  = .ok (StringAttr.mk "hi".toByteArray))
-- Aliases resolve inside compound attributes (arrays and dictionaries).
#assert (testAttrWithAttrAliases "[#one, #one]"
    [("one", (IntegerAttr.mk 1 (IntegerType.signless 32) : Attribute))]
  = .ok (ArrayAttr.mk #[IntegerAttr.mk 1 (IntegerType.signless 32),
      IntegerAttr.mk 1 (IntegerType.signless 32)]))
#assert (testAttrWithAttrAliases "{a = #kind}"
    [("kind", (VectorKindAttr.mk "mul" : Attribute))]
  = .ok (DictionaryAttr.mk #[("a".toByteArray, VectorKindAttr.mk "mul")]))
-- An undefined alias is an error whether or not unregistered dialects are allowed.
#assert ((testAttrWithAttrAliases "#map" []).mapError errorInfo
  = .error ("undefined attribute alias id 'map'", some 0))
#assert ((testAttrWithAttrAliases "#map" [] true).mapError errorInfo
  = .error ("undefined attribute alias id 'map'", some 0))
-- A dialect dot or an adjacent body is a dialect attribute, not an alias; rejected as unregistered.
#assert ((testAttrWithAttrAliases "#foo.bar"
    [("foo", (UnitAttr.mk : Attribute))]).mapError errorInfo
  = .error ("attribute '#foo.bar' is not registered. Consider using --allow-unregistered-dialect.", some 0))
#assert ((testAttrWithAttrAliases "#foo<bar>"
    [("foo", (UnitAttr.mk : Attribute))]).mapError errorInfo
  = .error ("attribute '#foo' is not registered. Consider using --allow-unregistered-dialect.", some 0))
#assert ((testAttrWithAttrAliases "#foo <bar>" [] true).mapError errorInfo
  = .error ("undefined attribute alias id 'foo'", some 0))

/-! ## Unregistered dialect attribute -/

#assert expectSuccessAttr "#foo<bar>" (UnregisteredAttr.mk "#foo<bar>" false none) true
#assert expectSuccessAttr "#test.test<bar>" (UnregisteredAttr.mk "#test.test<bar>" false none) true
#assert expectSuccessAttr "#foo.bar" (UnregisteredAttr.mk "#foo.bar" false none) true
#assert expectSuccessAttr "#foo.bar<baz> : i32"
  (UnregisteredAttr.mk "#foo.bar<baz>" false (some (IntegerType.signless 32))) true
#assert expectSuccessAttr "#foo.zero : !foo.ty"
  (UnregisteredAttr.mk "#foo.zero" false (some (UnregisteredAttr.mk "!foo.ty" true none : Attribute))) true
#assert expectSuccessAttr "#foo.int<1> : !foo.int<s, 32>"
  (UnregisteredAttr.mk "#foo.int<1>" false
    (some (UnregisteredAttr.mk "!foo.int<s, 32>" true none : Attribute))) true
#assert expectSuccessAttr "#foo.bar<1> : !foo.ptr<!foo.int<s, 32>>"
  (UnregisteredAttr.mk "#foo.bar<1>" false
    (some (UnregisteredAttr.mk "!foo.ptr<!foo.int<s, 32>>" true none : Attribute))) true
#assert expectSuccessAttr "#foo<bar> : i1"
  (UnregisteredAttr.mk "#foo<bar>" false (some (IntegerType.signless 1))) true
#assert expectSuccessAttr "#foo.bar : (i32) -> i32"
  (UnregisteredAttr.mk "#foo.bar" false (some (.functionType
    (FunctionType.mk #[IntegerType.signless 32] #[IntegerType.signless 32]
      (isVarArg := false))))) true
-- A `:` must be followed by a type.
#assert expectErrorAttr "#foo.bar<baz> :" "type expected" (some 15) true
#assert expectErrorAttr "#foo.bar : 5" "type expected" (some 11) true
-- The flag is still required when the attribute has no body or carries a type.
#assert expectErrorAttr "#foo.bar" "attribute '#foo.bar' is not registered. Consider using --allow-unregistered-dialect." (some 0) false
#assert expectErrorAttr "#foo.bar<baz> : i32" "attribute '#foo.bar' is not registered. Consider using --allow-unregistered-dialect." (some 0) false
-- Printing reproduces the source text, with the trailing type after the body.
#assert expectRoundTripAttr "#foo.bar" true
#assert expectRoundTripAttr "#foo.bar<baz>" true
#assert expectRoundTripAttr "#foo.bar<baz> : i32" true
#assert expectRoundTripAttr "#foo.zero : !foo.ptr<!foo.int<s, 32>>" true
-- Equality takes the trailing type into account.
#assert (UnregisteredAttr.mk "#foo.bar" false (some (IntegerType.signless 32))
  = UnregisteredAttr.mk "#foo.bar" false (some (IntegerType.signless 32)))
#assert (UnregisteredAttr.mk "#foo.bar" false (some (IntegerType.signless 32))
  ≠ UnregisteredAttr.mk "#foo.bar" false none)
#assert (UnregisteredAttr.mk "#foo.bar" false (some (IntegerType.signless 32))
  ≠ UnregisteredAttr.mk "#foo.bar" false (some (IntegerType.signless 64)))

#assert expectErrorAttr "#foo<bar>" "attribute '#foo' is not registered. Consider using --allow-unregistered-dialect." (some 0) false
#assert expectErrorAttr "#test.test<bar>" "attribute '#test.test' is not registered. Consider using --allow-unregistered-dialect." (some 0) false


/-! ## Location attribute -/

#assert expectSuccessAttr "loc(mysource.cc:10:8)" (LocationAttr.mk "mysource.cc:10:8")
#assert expectSuccessAttr r#"loc(callsite("foo" at "mysource.cc":10:8))"# (LocationAttr.mk r#"callsite("foo" at "mysource.cc":10:8)"#)
#assert expectSuccessAttr r#"loc("mysource.cc":10:8 to 12:18)"# (LocationAttr.mk r#""mysource.cc":10:8 to 12:18"#)
#assert expectSuccessAttr r#"loc(fused["mysource.cc":10:8, "mysource.cc":22:8])"# (LocationAttr.mk r#"fused["mysource.cc":10:8, "mysource.cc":22:8]"#)
#assert expectSuccessAttr r#"loc(fused<CSE>["mysource.cc":10:8, "mysource.cc":22:8])"# (LocationAttr.mk r#"fused<CSE>["mysource.cc":10:8, "mysource.cc":22:8]"#)
#assert expectSuccessAttr r#"loc("CSE"("mysource.cc":10:8))"# (LocationAttr.mk r#""CSE"("mysource.cc":10:8)"#)
#assert expectSuccessAttr "loc(?)" (LocationAttr.mk "?")

/-! ## Modarith type -/

#assert expectSuccessType "!mod_arith.int<17 : i64>" (ModArithType.mk (IntegerAttr.mk 17 (IntegerType.signless 64)))
#assert expectSuccessType "!mod_arith.int<257 : i32>" (ModArithType.mk (IntegerAttr.mk 257 (IntegerType.signless 32)))
#assert expectSuccessAttr "!mod_arith.int<17 : i64>" (ModArithType.mk (IntegerAttr.mk 17 (IntegerType.signless 64)))
#assert expectErrorType "!mod_arith.int<>" "modarith type modulus expected" (some 15)
#assert expectErrorType "!mod_arith.int<17>" "Expected punctuation ':'" (some 17)
#assert expectErrorType "!mod_arith.int<17 : x>" "integer or float type expected after ':' in numeric attribute" (some 20)

/-! ## ClangIR types -/

#assert expectSuccessType "!cir.int<s, 32>" (CirIntType.mk true 32)
#assert expectSuccessType "!cir.int<u, 8>" (CirIntType.mk false 8)
#assert expectSuccessAttr "!cir.int<s, 32>" (CirIntType.mk true 32)
#assert expectSuccessType "!cir.bool" (CirBoolType.mk)
#assert expectSuccessType "!cir.func<()>" (CirFuncType.mk (FunctionType.mk #[] #[] false))
#assert expectSuccessType "!cir.func<(!cir.int<s, 32>, !cir.bool) -> !cir.int<s, 32>>"
  (CirFuncType.mk (FunctionType.mk
    #[(CirIntType.mk true 32 : Attribute), (CirBoolType.mk : Attribute)]
    #[(CirIntType.mk true 32 : Attribute)] false))
#assert expectSuccessType "!cir.func<(!cir.int<s, 32>, ...) -> !cir.int<s, 32>>"
  (CirFuncType.mk (FunctionType.mk
    #[(CirIntType.mk true 32 : Attribute)] #[(CirIntType.mk true 32 : Attribute)] true))
#assert expectErrorType "!cir.int<x, 32>" "cir.int signedness expected ('s' or 'u')" (some 9)
#assert expectErrorType "!cir.int<s>" "Expected punctuation ','" (some 10)
#assert expectErrorType "!cir.int<s, 0>" "cir.int bitwidth must be positive" (some 13)

/-! ## ClangIR attributes -/

#assert expectSuccessAttr "#cir.int<42> : !cir.int<s, 32>" (CirIntAttr.mk 42 (CirIntType.mk true 32))
#assert expectSuccessAttr "#cir.int<-1> : !cir.int<s, 8>" (CirIntAttr.mk (-1) (CirIntType.mk true 8))
#assert expectSuccessAttr "#cir.bool<true> : !cir.bool" (CirBoolAttr.mk true)
#assert expectSuccessAttr "#cir.bool<false> : !cir.bool" (CirBoolAttr.mk false)
#assert expectErrorAttr "#cir.int<42>" "Expected punctuation ':'" (some 12)
#assert expectErrorAttr "#cir.int<42> : i32" "#cir.int<N> expects a !cir.int type annotation" (some 15)

/-! ## PDL handle types -/
#assert expectSuccessType "!pdl.attribute" (PDL.AttributeType.mk)
#assert expectSuccessType "!pdl.range<value>" (PDL.RangeType.mk .value)
#assert expectSuccessType "!pdl.range<attribute>" (PDL.RangeType.mk .attribute)
#assert expectSuccessAttr "!pdl.attribute" (PDL.AttributeType.mk)

#assert expectSuccessType "!pdl.operation" (PDL.OperationType.mk)
#assert expectSuccessAttr "!pdl.operation" (PDL.OperationType.mk)

#assert expectSuccessType "!pdl.value" (PDL.ValueType.mk)
#assert expectSuccessAttr "!pdl.value" (PDL.ValueType.mk)

#assert expectSuccessType "!pdl.type" (PDL.TypeType.mk)
#assert expectSuccessAttr "!pdl.type" (PDL.TypeType.mk)

/-! ## LLVM Pointer type -/
#assert expectSuccessType "!llvm.ptr" (LLVM.PointerType.mk)
#assert expectSuccessType "!llvm.ptr<1>" (LLVM.PointerType.mk 1)
#assert expectSuccessType "!llvm.ptr<200>" (LLVM.PointerType.mk 200)

/-! ## LLVM Void type -/
#assert expectSuccessType "!llvm.void" (LLVM.VoidType.mk)

/-! ## LLVM Array type -/
#assert expectSuccessType "!llvm.array<2 x i32>" (LLVM.ArrayType.mk 2 $ (IntegerType.signless 32))
#assert expectSuccessAttr "!llvm.array<2 x !llvm.array<3x i64>>" (LLVM.ArrayType.mk 2 $ LLVM.ArrayType.mk 3 $ (IntegerType.signless 64))

/-! ## LLVM Byte type -/
#assert expectSuccessType "!llvm.byte<64>" (LLVM.ByteType.mk 64)
#assert expectSuccessType "!llvm.array<2 x byte<8>>" (LLVM.ArrayType.mk 2 $ LLVM.ByteType.mk 8)

/-! ## LLVM Struct type

  The struct type is handled by a dedicated parser that accepts both the
  standalone `!llvm.struct<...>` form and the bare `struct<...>` form used when a
  struct is nested inside another LLVM type (e.g. an array element). Neither
  requires `allowUnregisteredDialect` (like `!llvm.array`). A struct with a supported body
  becomes an `LLVM.StructType`; a bare reference to an identified struct is kept
  as text, normalized to the `!llvm.struct<...>` form. Opaque structs are
  rejected for now. -/

-- Standalone struct: both forms parse identically, with or without the flag.
#assert expectSuccessType "!llvm.struct<(i32, f32)>"
  (LLVM.StructType.mk none false #[IntegerType.signless 32, FloatType.f32]) false
#assert expectSuccessType "!llvm.struct<(i32, f32)>"
  (LLVM.StructType.mk none false #[IntegerType.signless 32, FloatType.f32]) true
#assert expectSuccessType "!llvm.struct<()>" (LLVM.StructType.mk none false #[])
-- Literal struct nested in an array (original `!llvm.array<N x struct<...>>` bug).
#assert expectSuccessType "!llvm.array<2 x struct<(i32, f32)>>"
  (LLVM.ArrayType.mk 2 (LLVM.StructType.mk none false #[IntegerType.signless 32, FloatType.f32]))
-- The bare nested form and the prefixed nested form are equivalent.
#assert expectSuccessType "!llvm.array<2 x !llvm.struct<(i32, f32)>>"
  (LLVM.ArrayType.mk 2 (LLVM.StructType.mk none false #[IntegerType.signless 32, FloatType.f32]))
-- Identified (named) struct.
#assert expectSuccessType "!llvm.array<23 x struct<\"struct.et_info\", (i8, i8)>>"
  (LLVM.ArrayType.mk 23 (LLVM.StructType.mk (some "struct.et_info".toUTF8) false
    #[IntegerType.signless 8, IntegerType.signless 8]))
-- Packed structs, literal and identified.
#assert expectSuccessType "!llvm.array<4 x struct<packed (i8, i32)>>"
  (LLVM.ArrayType.mk 4 (LLVM.StructType.mk none true
    #[IntegerType.signless 8, IntegerType.signless 32]))
#assert expectSuccessType "!llvm.struct<\"s\", packed (i8)>"
  (LLVM.StructType.mk (some "s".toUTF8) true #[IntegerType.signless 8])
-- Bare nested types inside a struct body.
#assert expectSuccessType "!llvm.struct<(ptr, array<3 x i8>, struct<(i64)>)>"
  (LLVM.StructType.mk none false #[LLVM.PointerType.mk,
    LLVM.ArrayType.mk 3 (IntegerType.signless 8),
    LLVM.StructType.mk none false #[IntegerType.signless 64]])
-- Opaque structs are rejected for now.
#assert !(testType "!llvm.struct<\"t\", opaque>").isOk
-- Bare references stay opaque.
#assert expectSuccessType "!llvm.struct<\"node\", (ptr, struct<\"node\">)>"
  (LLVM.StructType.mk (some "node".toUTF8) false #[LLVM.PointerType.mk,
    UnregisteredAttr.mk "!llvm.struct<\"node\">" true none])
-- Fields unsupported by the type parser retain the entire struct as text.
#assert expectSuccessType "!llvm.struct<(foo<1>, i32)>"
  ⟨UnregisteredAttr.mk "!llvm.struct<(foo<1>, i32)>" true none, by grind⟩
#assert expectSuccessType "!llvm.struct<(vector<[4]xi32>)>"
  (LLVM.StructType.mk none false
    #[(VectorType.mk #[4] (IntegerType.signless 32) #[true] : Attribute)])
#assert expectSuccessType "!llvm.array<2 x struct<\"s\", packed (i8, foo<1>)>>"
  (LLVM.ArrayType.mk 2
    (UnregisteredAttr.mk "!llvm.struct<\"s\", packed (i8, foo<1>)>" true none : Attribute))
-- The opaque fallback still requires balanced delimiters.
#assert !(testType "!llvm.struct<(foo<1>, i32]>").isOk
#assert !(testType "!llvm.struct<(foo<1>, i32)").isOk


/-! ## LLVM parameterless types -/
#assert expectSuccessType "!llvm.x86_amx"
  ⟨UnregisteredAttr.mk "!llvm.x86_amx" true none, by grind⟩
#assert expectSuccessType "!llvm.token"
  ⟨UnregisteredAttr.mk "!llvm.token" true none, by grind⟩
#assert expectSuccessType "!llvm.array<2 x x86_amx>"
  (LLVM.ArrayType.mk 2 (UnregisteredAttr.mk "!llvm.x86_amx" true none : Attribute))
#assert expectSuccessType "!llvm.array<2 x !llvm.x86_amx>"
  (LLVM.ArrayType.mk 2 (UnregisteredAttr.mk "!llvm.x86_amx" true none : Attribute))
#assert expectSuccessType "!llvm.array<4 x ppc_fp128>"
  (LLVM.ArrayType.mk 4 (UnregisteredAttr.mk "!llvm.ppc_fp128" true none : Attribute))
#assert expectSuccessType "!llvm.array<1 x metadata>"
  (LLVM.ArrayType.mk 1 (UnregisteredAttr.mk "!llvm.metadata" true none : Attribute))
#assert expectSuccessType "!llvm.array<1 x label>"
  (LLVM.ArrayType.mk 1 (UnregisteredAttr.mk "!llvm.label" true none : Attribute))
#assert expectSuccessType "!llvm.array<1 x token>"
  (LLVM.ArrayType.mk 1 (UnregisteredAttr.mk "!llvm.token" true none : Attribute))
-- The bare form only works nested inside another LLVM type.
#assert expectMissingType "x86_amx"
-- The target body is kept as written.
#assert expectSuccessType "!llvm.target<\"aarch64.svcount\">"
  ⟨UnregisteredAttr.mk "!llvm.target<\"aarch64.svcount\">" true none, by grind⟩
#assert expectSuccessType "!llvm.array<1 x target<\"spirv.Image\", i32, 0>>"
  (LLVM.ArrayType.mk 1
    (UnregisteredAttr.mk "!llvm.target<\"spirv.Image\", i32, 0>" true none : Attribute))

/-! ## LLVM Function type -/
#assert expectSuccessType "!llvm.func<i32 (i32)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[IntegerType.signless 32] #[IntegerType.signless 32] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<i64 ()>"
  ⟨.llvmFunctionType (FunctionType.mk #[] #[IntegerType.signless 64] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<i32 (i32, i64)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[IntegerType.signless 32, IntegerType.signless 64]
    #[IntegerType.signless 32] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<!llvm.ptr (!llvm.ptr)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[(LLVM.PointerType.mk : Attribute)] #[(LLVM.PointerType.mk : Attribute)] (isVarArg := false)), by rfl⟩
-- LLVM pretty-print sugar: bare `void` and `ptr` keywords inside `!llvm.func<...>`.
#assert expectSuccessType "!llvm.func<void ()>"
  ⟨.llvmFunctionType (FunctionType.mk #[]
    #[(LLVM.VoidType.mk : Attribute)] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<void (i32)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[IntegerType.signless 32]
    #[(LLVM.VoidType.mk : Attribute)] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<i32 (ptr)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[(LLVM.PointerType.mk : Attribute)] #[IntegerType.signless 32] (isVarArg := false)), by rfl⟩
#assert expectSuccessType "!llvm.func<void (ptr, ptr)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[(LLVM.PointerType.mk : Attribute), (LLVM.PointerType.mk : Attribute)]
    #[(LLVM.VoidType.mk : Attribute)] (isVarArg := false)), by rfl⟩
-- Bare sugar mixed with the explicit `!llvm.ptr` form within one function type.
#assert expectSuccessType "!llvm.func<void (!llvm.ptr, ptr)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[(LLVM.PointerType.mk : Attribute), (LLVM.PointerType.mk : Attribute)]
    #[(LLVM.VoidType.mk : Attribute)] (isVarArg := false)), by rfl⟩
-- Variadic function types: a trailing `...`, with or without fixed parameters.
#assert expectSuccessType "!llvm.func<i32 (ptr, ...)>"
  ⟨.llvmFunctionType (FunctionType.mk
    #[(LLVM.PointerType.mk : Attribute)] #[IntegerType.signless 32] (isVarArg := true)), by rfl⟩
#assert expectSuccessType "!llvm.func<i32 (...)>"
  ⟨.llvmFunctionType (FunctionType.mk #[] #[IntegerType.signless 32] (isVarArg := true)), by rfl⟩
-- An LLVM function type may omit the `!llvm.` prefix in PrettyLLVMType syntax.
#assert (do
  let parser ← ParserState.fromInput "func<i32 (ptr)>".toByteArray
  parseLLVMType.run' {} parser) = .ok
    ⟨.llvmFunctionType (FunctionType.mk
      #[(LLVM.PointerType.mk : Attribute)]
      #[IntegerType.signless 32] (isVarArg := false)), by rfl⟩

/-! ## LLVM calling convention and linkage attributes -/
#assert expectSuccessAttr "#llvm.cconv<ccc>" (CConvAttr.mk "ccc")
#assert expectSuccessAttr "#llvm.cconv<fastcc>" (CConvAttr.mk "fastcc")
#assert expectSuccessAttr "#llvm.linkage<external>" (LinkageAttr.mk "external")
#assert expectSuccessAttr "#llvm.linkage<internal>" (LinkageAttr.mk "internal")
#assert expectSuccessAttr "#llvm.tailcallkind<none>" (TailCallKindAttr.mk "none")
#assert expectSuccessAttr "#llvm.tailcallkind<musttail>" (TailCallKindAttr.mk "musttail")

/-! ## LLVM constant ranges -/
#assert expectSuccessAttr "#llvm.constant_range<i32, 0, 19>"
  (ConstantRangeAttr.mk "i32, 0, 19")
-- A wrapping range: LLVM allows `hi < lo`, and the bound reads back negative.
#assert expectSuccessAttr "#llvm.constant_range<i32, 0, -7>"
  (ConstantRangeAttr.mk "i32, 0, -7")

/-! ## LLVM TBAA tags -/
#assert expectSuccessAttr
  "#llvm.tbaa_tag<base_type = <id = \"int\">, access_type = <id = \"int\">, offset = 0>"
  (TbaaTagAttr.mk "base_type = <id = \"int\">, access_type = <id = \"int\">, offset = 0")
#assert expectSuccessAttr
  "#llvm.tbaa_tag<base_type = <id = \"a\", members = {<#llvm.tbaa_root<id = \"r\">, 0>}>, offset = 8>"
  (TbaaTagAttr.mk "base_type = <id = \"a\", members = {<#llvm.tbaa_root<id = \"r\">, 0>}>, offset = 8")

/-! ## LLVM memory effects -/
#assert expectSuccessAttr
  "#llvm.memory_effects<other = none, argMem = read, inaccessibleMem = none>"
  (MemoryEffectsAttr.mk "other = none, argMem = read, inaccessibleMem = none")
-- The LLVM 22 spelling: three more location classes than the original three.
#assert expectSuccessAttr
  "#llvm.memory_effects<other = readwrite, argMem = readwrite, inaccessibleMem = none, \
    errnoMem = readwrite, targetMem0 = none, targetMem1 = none>"
  (MemoryEffectsAttr.mk "other = readwrite, argMem = readwrite, inaccessibleMem = none, \
    errnoMem = readwrite, targetMem0 = none, targetMem1 = none")

/-! ## LLVM captures -/
#assert expectSuccessAttr
  "#llvm.captures<address_is_null, ret: address, provenance>"
  (CapturesAttr.mk "address_is_null, ret: address, provenance")
-- none case (alias of deprecated llvm.nocapture)
#assert expectSuccessAttr
  "#llvm.captures<none>"
  (CapturesAttr.mk "none")

/-! ## LLVM loop annotations -/
#assert expectSuccessAttr "#llvm.loop_annotation<mustProgress = true>"
  (LoopAnnotationAttr.mk "mustProgress = true")
#assert expectSuccessAttr
  "#llvm.loop_annotation<unroll = <runtimeDisable = true>, mustProgress = true, isVectorized = true>"
  (LoopAnnotationAttr.mk
    "unroll = <runtimeDisable = true>, mustProgress = true, isVectorized = true")
#assert expectSuccessAttr "#llvm.loop_annotation<peeled = <count = 2 : i32>>"
  (LoopAnnotationAttr.mk "peeled = <count = 2 : i32>")

/-! ## Vector combining kind attribute -/
#assert expectSuccessAttr "#vector.kind<add>" (VectorKindAttr.mk "add")
#assert expectSuccessAttr "#vector.kind<mul>" (VectorKindAttr.mk "mul")
#assert expectSuccessAttr "#vector.kind<maxnumf>" (VectorKindAttr.mk "maxnumf")
#assert expectSuccessAttr "#vector.kind<minsi>" (VectorKindAttr.mk "minsi")
#assert expectRoundTripAttr "#vector.kind<add>"
#assert expectRoundTripAttr "#vector.kind<xor>"
#assert ToString.toString (VectorKindAttr.mk "add") == "#vector.kind<add>"

/-! ## CIRCT hw inner symbols -/
#assert expectSuccessAttr "#hw<innerSym@reg>" (HW.InnerSymAttr.mk "innerSym@reg")
#assert expectSuccessAttr "#hw<innerSym[<@x,1,public>, <@y,0,private>]>"
  (HW.InnerSymAttr.mk "innerSym[<@x,1,public>, <@y,0,private>]")
#assert expectErrorAttr "#hw<innerSymGarbage@x>"
  "attribute '#hw<innerSymGarbage@x>' is not registered. \
    Consider using --allow-unregistered-dialect." (some 0)
#assert expectSuccessAttr "#hw<innerSymGarbage@x>"
  (UnregisteredAttr.mk "#hw<innerSymGarbage@x>" false none) (allowUnregisteredDialect := true)

/-! ## CUDA Tile types -/
#assert expectSuccessType "!cuda_tile.ptr<i1>" (CudaTile.PointerType.mk (IntegerType.signless 1))
#assert expectSuccessType "!cuda_tile.ptr<i32>" (CudaTile.PointerType.mk (IntegerType.signless 32))
#assert expectSuccessType "!cuda_tile.ptr<f32>" (CudaTile.PointerType.mk FloatType.f32)
#assert expectSuccessType "!cuda_tile.ptr<bf16>" (CudaTile.PointerType.mk FloatType.bf16)
#assert expectSuccessType "!cuda_tile.ptr<f8E5M2>" (CudaTile.PointerType.mk FloatType.f8E5M2)
#assert expectErrorType "!cuda_tile.ptr<16>" "expected valid keyword" (some 15)
#assert expectErrorType "!cuda_tile.ptr<>" "expected valid keyword" (some 15)
#assert expectErrorType "!cuda_tile.ptr<BadPointee>" "unknown type: BadPointee" (some 15)
#assert expectErrorType "!cuda_tile.ptr" "expected '<'" (some 14)
#assert expectErrorType "!cuda_tile.ptr<f32 extra>" "expected '>'" (some 19)
#assert expectErrorType "!cuda_tile.ptr<i4>"
  "failed to verify 'pointeeType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64"
  (some 15)
#assert expectErrorType "!cuda_tile.ptr<si32>"
  "failed to verify 'pointeeType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64"
  (some 15)
#assert expectErrorType "!cuda_tile.ptr<f80>"
  "failed to verify 'pointeeType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64"
  (some 15)
#assert expectErrorType "!cuda_tile.ptr<!cuda_tile.ptr<f32>>"
  "failed to verify 'pointeeType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64"
  (some 15)
#assert expectErrorType "!cuda_tile.ptr<f32, none>"
  "cuda_tile pointer access attributes are not yet supported" (some 20)
-- A `!cuda_tile.ptr<...>` may appear as a (parenthesized) function-type input. See #675.
#assert expectSuccessType "(!cuda_tile.ptr<i1>) -> ()"
  (FunctionType.mk #[(CudaTile.PointerType.mk (IntegerType.signless 1) : Attribute)] #[] (isVarArg := false))
#assert expectSuccessType "!cuda_tile.tile<f32>" (CudaTile.TileType.mk #[] FloatType.f32)
#assert expectSuccessType "!cuda_tile.tile<8x4xi32>"
  (CudaTile.TileType.mk #[8, 4] (IntegerType.signless 32))
#assert expectSuccessType "!cuda_tile.tile<i4>" (CudaTile.TileType.mk #[] (IntegerType.signless 4))
#assert expectSuccessType "!cuda_tile.tile<!cuda_tile.ptr<f32>>"
  (CudaTile.TileType.mk #[] (CudaTile.PointerType.mk FloatType.f32))
#assert expectSuccessType "!cuda_tile.tile<8x!cuda_tile.ptr<i32>>"
  (CudaTile.TileType.mk #[8] (CudaTile.PointerType.mk (IntegerType.signless 32)))
-- Nested CUDA Tile types may omit the `!cuda_tile.` prefix, matching Tile IR.
#assert expectSuccessType "!cuda_tile.tile<ptr<f32>>"
  (CudaTile.TileType.mk #[] (CudaTile.PointerType.mk FloatType.f32))
#assert expectSuccessType "!cuda_tile.tile<8xptr<i32>>"
  (CudaTile.TileType.mk #[8] (CudaTile.PointerType.mk (IntegerType.signless 32)))
#assert expectSuccessType "!cuda_tile.tile<8x4xptr<i32>>"
  (CudaTile.TileType.mk #[8, 4] (CudaTile.PointerType.mk (IntegerType.signless 32)))
#assert expectMissingType "ptr<i32>"
#assert expectMissingType "tile<8xptr<i32>>"
#assert expectErrorType "!cuda_tile.tile<ptr>" "expected '<'" (some 19)
#assert expectSuccessAttr "!cuda_tile.tile<8xf32>" (CudaTile.TileType.mk #[8] FloatType.f32)
#assert ToString.toString (CudaTile.TileType.mk #[8, 4] FloatType.f32 : CudaTile.TileType) ==
  "!cuda_tile.tile<8x4xf32>"
#assert ToString.toString (CudaTile.TileType.mk #[] FloatType.f32 : CudaTile.TileType) ==
  "!cuda_tile.tile<f32>"
#assert ToString.toString
    (CudaTile.PointerType.mk FloatType.f32 : CudaTile.PointerType) == "!cuda_tile.ptr<f32>"
#assert expectErrorType "!cuda_tile.tile<3xf32>"
  "all dimensions must be powers of two, got 3" (some 16)
#assert expectErrorType "!cuda_tile.tile<5x5xf32>"
  "all dimensions must be powers of two, got 5, 5" (some 16)
#assert expectErrorType "!cuda_tile.tile<0xf32>"
  "all dimensions must be positive constants, got 0" (some 16)
#assert expectErrorType "!cuda_tile.tile<-1xf32>"
  "all dimensions must be positive constants, got -1" (some 16)
#assert expectErrorType "!cuda_tile.tile<-xi32>" "expected integer value" (some 17)
#assert expectErrorType "!cuda_tile.tile<1x0x2xf32>"
  "all dimensions must be positive constants, got 1, 0, 2" (some 18)
#assert expectErrorType "!cuda_tile.tile<3x0xf32>"
  "all dimensions must be powers of two, got 3, 0" (some 16)
#assert expectErrorType "!cuda_tile.tile<33554432xf32>"
  "tile would exceed the maximum of 16777216 elements" (some 16)
#assert expectErrorType "!cuda_tile.tile<8x>" "expected valid keyword" (some 18)
#assert expectErrorType "!cuda_tile.tile<>" "expected valid keyword" (some 16)
#assert expectErrorType "!cuda_tile.tile<8xf>" "unknown type: f" (some 18)
#assert expectErrorType "!cuda_tile.tile<8xBadTileElem>" "unknown type: BadTileElem" (some 18)
#assert expectErrorType "!cuda_tile.tile<8 4xf32>" "expected 'x' in dimension list" (some 18)
#assert expectErrorType "!cuda_tile.tile<8xf32 trailing>" "expected '>'" (some 22)
#assert expectErrorType "!cuda_tile.tile<9223372036854775808xf32>"
  "integer value too large" (some 16)
#assert expectErrorType "!cuda_tile.tile<8xtensor<4xf32>>"
  "failed to verify 'elementType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64 or Pointer type or i4 or A not-yet-resolved (parametric) dtype usable as an element type"
  (some 18)
#assert expectErrorType "!cuda_tile.tile<8xsi32>"
  "failed to verify 'elementType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64 or Pointer type or i4 or A not-yet-resolved (parametric) dtype usable as an element type"
  (some 18)
#assert expectErrorType "!cuda_tile.tile<3xi28>"
  "failed to verify 'elementType': f16 or bf16 or f32 or tf32 or f64 or f8E4M3FN or f8E5M2 or f8E8M0FNU or f4E2M1FN or f8E5M3FNU or i1 or i8 or i16 or i32 or i64 or Pointer type or i4 or A not-yet-resolved (parametric) dtype usable as an element type"
  (some 18)
#assert expectErrorType "!cuda_tile.tile<?xf32>" "expected valid keyword" (some 16)
#assert expectErrorType "!cuda_tile.tile<*xf32>" "expected valid keyword" (some 16)
#assert expectSuccessType "!io.address" Io.AddressType.mk
#assert expectSuccessType "(!io.address) -> ()"
  (FunctionType.mk #[(Io.AddressType.mk : Attribute)] #[] (isVarArg := false))

/-! ## RISCV Integer Register type -/
#assert expectSuccessType "!riscv.reg" (RegisterType.mk)
#assert expectSuccessType "!riscv.reg<x13>" (RegisterType.mk .int (some 13))
#assert expectSuccessType "!riscv.reg<x0>" (RegisterType.mk .int (some 0))
#assert expectSuccessType "!riscv.reg<j0>" (RegisterType.mk .int (some (-1)))
#assert expectSuccessType "!riscv.reg<j3>" (RegisterType.mk .int (some (-4)))
#assert expectErrorType "!riscv.reg<x32>" "RV64 registers range from x0 to x31" (some 11)
#assert expectErrorType "!riscv.reg<y3>" "expected RV64 register of the form xID or jID" (some 11)
#assert ToString.toString (RegisterType.mk .int (some (-1))) = "!riscv.reg<j0>"
#assert ToString.toString (RegisterType.mk .int (some (-12))) = "!riscv.reg<j11>"

/-! ### RISCV Stack Register type -/
#assert expectSuccessType "!riscv.stack" (RegisterType.mk .stack none)
#assert expectSuccessType "!riscv.stack<j0>" (RegisterType.mk .stack (some (-1)))
#assert expectSuccessType "!riscv.stack<j3>" (RegisterType.mk .stack (some (-4)))
#assert expectSuccessType "!riscv.stack<j40>" (RegisterType.mk .stack (some (-41)))
#assert expectErrorType "!riscv.stack<x3>" "expected stack register of the form jID" (some 13)
#assert expectErrorType "!riscv.stack<y3>" "expected stack register of the form jID" (some 13)
#assert ToString.toString (RegisterType.mk .stack (some (-1))) = "!riscv.stack<j0>"

/-! ### The register class is part of the type -/
#assert (RegisterType.mk .int none : TypeAttr) ≠ (RegisterType.mk .stack none : TypeAttr)

/-! ## Flat symbol reference attribute -/
#assert expectSuccessAttr "@foo" (FlatSymbolRefAttr.mk "@foo")
#assert expectSuccessAttr "@printf" (FlatSymbolRefAttr.mk "@printf")
#assert expectSuccessAttr "@\"my.func\"" (FlatSymbolRefAttr.mk "@\"my.func\"")
#assert expectMissingAttr "foo"

/-! ## HW Module type -/
#assert expectSuccessType "!hw.modty<>" (HW.ModuleType.mk #[])
#assert expectSuccessType "!hw.modty<input a : i3, inout b : i6,  output c : i10>"
  (HW.ModuleType.mk #[
    {name := "a", type := (IntegerType.signless 3), dir := .input},
    {name := "b", type := (IntegerType.signless 6), dir := .inout},
    {name := "c", type := (IntegerType.signless 10), dir := .output}])
#assert expectErrorType "!hw.modty<foo>" "module port expected" (some 10)
#assert expectErrorType "!hw.modty<input : foo>" "identifier expected" (some 16)
#assert expectErrorType "!hw.modty<input a : foo>" "integer type expected" (some 20)

/-! ## Seq clock and FIRRTL memory types -/
#assert expectSuccessType "!seq.clock" Seq.ClockType.mk
#assert expectSuccessType "!seq.firmem<4 x 8>" (Seq.FirMemType.mk 4 8 none)
/- The lexer fuses `x8` into one identifier, so the separator is re-lexed rather than matched as
   a keyword; both spellings have to give the same type. -/
#assert expectSuccessType "!seq.firmem<4x8>" (Seq.FirMemType.mk 4 8 none)
#assert expectSuccessType "!seq.firmem<16 x 32, mask 8>" (Seq.FirMemType.mk 16 32 (some 8))
#assert expectSuccessType "!seq.firmem<1 x 1>" (Seq.FirMemType.mk 1 1 none)
#assert expectErrorType "!seq.firmem<4>" "expected keyword 'x'" (some 13)
#assert expectErrorType "!seq.firmem<4 y 8>" "expected keyword 'x'" (some 14)
#assert expectErrorType "!seq.firmem<4 x 8, 2>" "expected keyword 'mask'" (some 19)
#assert expectErrorType "!seq.firmem<x x 8>" "memory depth expected" (some 12)
