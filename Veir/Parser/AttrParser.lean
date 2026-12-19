module

public import Veir.Parser.Parser
public import Veir.IR.Attribute
public import Std.Data.HashMap

public section

open Veir.Parser.Lexer
open Veir.Parser
open Veir
open Lean

namespace Veir.AttrParser

open Veir.Parser.ParserError

structure AttrParserState where
  allowUnregisteredDialect : Bool := false
  /-- Type aliases in scope, keyed by name without the `!`. -/
  typeAliases : Std.HashMap ByteArray TypeAttr := {}
  /-- Attribute aliases in scope, keyed by name without the `#`. -/
  attrAliases : Std.HashMap ByteArray Attribute := {}
  /--
    Keep integer literals exactly as written instead of range-checking them and
    normalizing them to their width the way MLIR does. Set only for `mod_arith`
    moduli and properties.
  -/
  rawIntegerLiterals : Bool := false

abbrev AttrParserM := StateT AttrParserState (EStateM ParserError ParserState)

/--
  Run `x` with `rawIntegerLiterals` set, restoring the previous setting after.
-/
def withRawIntegerLiterals (x : AttrParserM α) : AttrParserM α := do
  let saved := (← get).rawIntegerLiterals
  modify ({ · with rawIntegerLiterals := true })
  let result ← x
  modify ({ · with rawIntegerLiterals := saved })
  return result

/--
  Execute the action with the given initial state.
  Returns the result along with the final state, or an error message.
-/
def AttrParserM.run (self : AttrParserM α)
  (attrState : AttrParserState) (parserState: ParserState) : Except ParserError (α × AttrParserState × ParserState) :=
  match (StateT.run self attrState).run parserState with
  | .ok (a, attrState) parserState => .ok (a, attrState, parserState)
  | .error err _ => .error err

/--
  Execute the action with the given initial state.
  Returns the result or an error message.
-/
def AttrParserM.run' (self : AttrParserM α)
  (attrState : AttrParserState) (parserState: ParserState) : Except ParserError α :=
  match self.run attrState parserState with
  | .ok (a, _, _) => .ok a
  | .error err => .error err

/--
  Parse the `x` separator in a shaped type.

  The lexer treats canonical fragments such as `x4xi32` as one identifier. If
  the current identifier starts with `x`, consume just that leading byte and
  re-lex the suffix so the following dimension or element type can be parsed
  normally.
-/
private def parseShapeSeparator : AttrParserM Unit := do
  let token ← peekToken
  let input := (← getThe ParserState).input
  if token.kind != .bareIdent || input.getD token.slice.start.byteOffset 0 != 'x'.toUInt8 then
    throwAtCurrentPos "expected keyword 'x'"
  resetToken (token.slice.start + 1)

/--
Parse one decimal shape dimension, if present.

Numbers in the form `0x...` are parsed as `0`, since `x` is the separator for the next
dimension, rather than a hexadecimal prefix. Zero-sized dimensions are only accepted if
`allowZero` is set, as they are valid for tensors but not for vectors.
-/
private def parseOptionalShapeDimension (allowZero := false) : AttrParserM (Option Nat) := do
  let token ← peekToken
  let .intLit := token.kind | return none
  let spelling := token.slice.of (← getThe ParserState).input
  let mut decimalLength := 0
  while h : decimalLength < spelling.size do
    if spelling[decimalLength].isDigit then
      decimalLength := decimalLength + 1
    else
      break
  let decimalSpelling := spelling.extract 0 decimalLength
  let some dimension := (String.fromUTF8? decimalSpelling).bind String.toNat?
    | throwAtCurrentPos "dimension must be a decimal integer"
  if dimension = 0 && !allowZero then
    throwAt token.slice.start "0 is not a supported dimension"
  resetToken (token.slice.start + decimalLength)
  return some dimension

/--
  Parse an optional integer type.
  An integer type is represented as `i` followed by a positive integer indicating its width, e.g., `i32`.
-/
def parseOptionalIntegerType : AttrParserM (Option IntegerType) := do
  match ← peekToken with
  | { kind := .bareIdent, slice := slice } =>
    let identifier := slice.of (← getThe ParserState).input
    let bitwidth (prefixLength : Nat) : Option Nat :=
      (String.fromUTF8? (identifier.extract prefixLength identifier.size)).bind String.toNat?
    let type : Option IntegerType :=
      if identifier.extract 0 2 == "si".toByteArray then (bitwidth 2).map IntegerType.signed
      else if identifier.extract 0 2 == "ui".toByteArray then (bitwidth 2).map IntegerType.unsigned
      else if identifier.extract 0 1 == "i".toByteArray then (bitwidth 1).map IntegerType.signless
      else none
    let some type := type | return none
    let _ ← consumeToken
    return some type
  | _ => return none

/-- Parse the MLIR builtin `index` type. -/
def parseOptionalIndexType : AttrParserM (Option IndexType) := do
  if ← parseOptionalKeyword "index".toByteArray then
    return some IndexType.mk
  return none

/--
  Parse an optional float type.
  A float type is represented as `f` followed by a positive integer indicating its width, e.g., `f32`.
-/
def parseOptionalFloatType : AttrParserM (Option FloatType) := do
  match ← peekToken with
  | { kind := .bareIdent, slice := slice } =>
    if slice.size < 2 then
      return none
    let giveOut (type : FloatType) := do
      let _ ← consumeToken
      return some type
    let input := slice.of (← (getThe ParserState)).input
    match String.fromUTF8? input with
    | some "f16" => giveOut FloatType.f16
    | some "f32" => giveOut FloatType.f32
    | some "f64" => giveOut FloatType.f64
    | some "bf16" => giveOut FloatType.bf16
    | some "f80" => giveOut FloatType.f80
    | some "f128" => giveOut FloatType.f128
    | some "f8E5M2" => giveOut FloatType.f8E5M2
    | some "f8E4M3FN" => giveOut FloatType.f8E4M3FN
    | some "f8E4M3FNUZ" => giveOut FloatType.f8E4M3FNUZ
    | _ => return none
  | _ => return none

/--
  Parse an optional byte type.
  A byte type is represented as `!llvm.byte<bitwidth>`, or `byte<bitwidth>` when `short`.
-/
def parseOptionalByteType (short := false) : AttrParserM (Option LLVM.ByteType) := do
  if short then
    let .true ← parseOptionalKeyword "byte".toByteArray | return none
  else
    let token ← peekToken
    let .exclamationIdent := token.kind | return none
    let input := (← getThe ParserState).input
    let typeName := { token.slice with start := token.slice.start + 1 }.of input
    if typeName ≠ "llvm.byte".toByteArray then return none
    let _ ← consumeToken
  parsePunctuation "<"
  let bitwidth ← parseInteger false false
  parsePunctuation ">"
  return some (LLVM.ByteType.mk bitwidth.toNat)

/--
  Parse an optional register type, which is fundamentally a wrapper for `i64`.
  An unallocated register type is represented as `!riscv.reg` or `!riscv.stack`.
  Allocated registers can have the form:
  !riscv.reg<xID> (with 0 <= ID <= 31) for architectural integer registers,
  !riscv.reg<jID> (with 0 <= ID) for virtual integer registers,
  !riscv.stack<jID> (with 0 <= ID ) for virtual stack registers.
  As stack registers are inherently virtual, parsing !riscv.stack<xID> throws an error.
-/
def parseOptionalRegisterType : AttrParserM (Option RegisterType) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  let (cls, expectedForm) ←
    if typeName = "riscv.reg".toByteArray then
      pure (RegisterClass.int, "expected RV64 register of the form xID or jID")
    else if typeName = "riscv.stack".toByteArray then
      pure (RegisterClass.stack, "expected stack register of the form jID")
    else return none
  let _ ← consumeToken
  if ← parseOptionalPunctuation "<" then
    match ← peekToken with
    | { kind := .bareIdent, slice := slice } =>
      if slice.size < 2 then
        throwAtCurrentPos expectedForm
      let registerPrefix := (← (getThe ParserState)).input.getD slice.start.byteOffset 0
      let isVirtual := registerPrefix == 'j'.toUInt8
      if isVirtual || (cls == .int && registerPrefix == 'x'.toUInt8) then
        let bitwidthSlice : Slice := {start := slice.start + 1, stop := slice.stop}
        let identifier := bitwidthSlice.of (← (getThe ParserState)).input
        let some reg := (String.fromUTF8? identifier).bind String.toInt? | return none
        if !isVirtual && reg > 31 then throwAtCurrentPos "RV64 registers range from x0 to x31"
        let _ ← consumeToken
        parsePunctuation ">"
        -- `j<n>` is the virtual register with index `-(n + 1)`, as the printer writes it.
        return some (RegisterType.mk cls (some (if isVirtual then -(reg + 1) else reg)))
      throwAtCurrentPos expectedForm
    | _ => throwAtCurrentPos expectedForm
  else
    return some $ RegisterType.mk cls none

/--
  Resolve a just-consumed `!name` as a type alias. Returns `none` when the name denotes a dialect
  type instead, i.e. it contains a `.` or is directly followed by `<body>`.
-/
def resolveOptionalTypeAlias (startPos : Location) (name : ByteArray) :
    AttrParserM (Option TypeAttr) := do
  let next ← peekToken
  -- `startPos + 1 + name.size` is the end of the `!name` token, so this `<` has no space before it.
  let hasBody := next.kind == .less
    && next.slice.start.byteOffset == startPos.byteOffset + 1 + name.size
  if hasBody || name.toList.contains '.'.toUInt8 then
    return none
  let some type := (← getThe AttrParserState).typeAliases[name]?
    | throwAt startPos s!"undefined symbol alias id '{String.fromUTF8! name}'"
  return some type

/--
  Parse a builtin type via `parseOptional`, or a `!name` alias whose definition is an `α`. Used
  where MLIR requires a specific builtin type but still accepts an alias for it, e.g. the type of
  `1 : i32` or the element type of `array<i32: 1, 2>`.
-/
def parseBuiltinTypeOrAlias {α : Type} [IsTypeAttr α] (parseOptional : AttrParserM (Option α))
    (errorMsg : String) : AttrParserM α := do
  if let some type ← parseOptional then
    return type
  let startPos ← getPos
  let some name ← parseOptionalPrefixedKeyword .exclamationIdent | throwAtCurrentPos errorMsg
  let some type := (← resolveOptionalTypeAlias startPos name).bind (·.cast? α)
    | throwAt startPos errorMsg
  return type

/--
  Parse an integer type, throwing an error if it is not present.
  An integer type is represented as `i` followed by a positive integer indicating
  its width, e.g., `i32`, or by a type alias standing for one.
-/
def parseIntegerType (errorMsg : String := "integer type expected") : AttrParserM IntegerType :=
  parseBuiltinTypeOrAlias parseOptionalIntegerType errorMsg

/--
  Parse a float type, throwing an error if it is not present.
  A float type is represented as `f` followed by its width, e.g., `f64`, or by a type alias
  standing for one.
-/
def parseFloatType (errorMsg : String := "float type expected") : AttrParserM FloatType :=
  parseBuiltinTypeOrAlias parseOptionalFloatType errorMsg

/--
  Parse a register type, throwing an error if it is not present.
  An integer type is represented as `!riscv.reg`
-/
def parseRegisterType (errorMsg : String := "register type expected") : AttrParserM RegisterType := do
  match ← parseOptionalRegisterType with
  | some registerType => return registerType
  | none => throwAtCurrentPos errorMsg

/--
  Parse a string attribute, if present.
  Its syntax is a string literal enclosed in double quotes, e.g., `"foo"`.
-/
def parseOptionalStringAttr : AttrParserM (Option StringAttr) := do
  let some bytes ← parseOptionalStringLiteral
    | return none
  return some (StringAttr.mk bytes)

/--
  Parse an integer or floating-point attribute, if present.
  The attribute has the form `false`, `true` or `value : type`.
  For an integer type, `value` must be a (possibly negated) integer literal in decimal or
  `0x`-prefixed hexadecimal form.
  For a floating-point type, `value` may be a (possibly negated) decimal floating-point
  literal, or a `0x`-prefixed hexadecimal integer literal interpreted as the raw IEEE-754
  bit pattern of the type. A decimal integer literal is rejected for a floating-point type,
  and a hex bit pattern wider than the type's bitwidth is rejected as well.

  MLIR accepts the following floating point numbers: [-+]?[0-9]+[.][0-9]*([eE][-+]?[0-9]+)?
  The regex is taken from AsmParser/Lexer.cpp in LLVM repository.
-/
def parseOptionalNumericAttr : AttrParserM (Option Attribute) := do
  if (← parseOptionalKeyword "false".toByteArray) then
    return some (IntegerAttr.mk 0 (IntegerType.signless 1) : Attribute)
  if (← parseOptionalKeyword "true".toByteArray) then
    return some (IntegerAttr.mk 1 (IntegerType.signless 1) : Attribute)

  -- Parse the optional leading '-'.
  let isNegative := Option.isSome (← parseOptionalToken .minus)

  -- Parse the value literal (integer or floating-point). At most one of the two is present.
  let valueStartPos ← getPos
  let valueInput := (← getThe ParserState).input
  let intTok : Option Token ← parseOptionalToken .intLit
  let floatTok : Option Token ← parseOptionalToken .floatLit
  let valueTokOpt : Option Token := match intTok, floatTok with
    | some t, _ => some t
    | none, some t => some t
    | none, none => none
  let some valueToken := valueTokOpt
    | if isNegative then
        throwAtCurrentPos "expected number after '-'"
      else
        return none
  let value := valueToken.slice.of valueInput
  let isFloatLit : Bool := valueToken.kind == .floatLit

  parsePunctuation ":"
  let startPos ← getPos

  -- Parse the literal as an integer, rejecting values for which `inRange` fails
  -- unless `raw` is set.
  let parseIntLiteral (attrKind : String) (raw : Bool) (inRange : Int → Bool) :
      AttrParserM Int := do
    if isFloatLit then
      throwAtCurrentPos s!"integer literal expected in {attrKind} attribute"
    let some n := numericValueToNat? value
      | throwAt startPos s!"invalid integer literal '{String.fromUTF8! value}'"
    let literal := if isNegative then Int.negOfNat n else Int.ofNat n
    if !raw && ((isNegative && n == 0) || !inRange literal) then
      throwAt valueStartPos "integer constant out of range for attribute"
    return literal

  -- Build the integer attribute from the parsed literal.
  let integerAttr (integerType : IntegerType) : AttrParserM Attribute := do
    let raw := (← get).rawIntegerLiterals
    let literal ← parseIntLiteral "integer" raw fun literal =>
      let bits := BitVec.ofInt integerType.bitwidth literal
      literal == bits.toInt || literal == bits.toNat
    return if raw then IntegerAttr.mk literal integerType else IntegerAttr.ofInt literal integerType

  -- Build the index attribute from the parsed literal. MLIR stores index
  -- attributes as signed `IndexType.bitwidth`-bit integers, so the literal is
  -- always range-checked, even with raw integer literals.
  let indexAttr : AttrParserM Attribute := do
    let literal ← parseIntLiteral "index" false fun literal =>
      literal == (BitVec.ofInt IndexType.bitwidth literal).toInt
    return IndexAttr.mk (BitVec.ofInt IndexType.bitwidth literal)

  -- Compute the floating-point value from the parsed literal.
  let floatValue (floatType : FloatType) :
      AttrParserM (Data.Float.FloatValue floatType.format) := do
    if isFloatLit then
      let str := if isNegative then "-" ++ String.fromUTF8! value else String.fromUTF8! value
      match parseDecimalFloat str with
      | some f =>
        return .ofScientific floatType.format f.negative f.significand f.exponent
      | none   => throwAtCurrentPos s!"invalid floating-point literal '{str}'"
    else
      if isNegative then
        throwAt valueStartPos "unexpected '-' before float bit pattern"
      else if isHexValue value then
        let some n := numericValueToNat? value
          | throwAt valueStartPos s!"invalid hex bit pattern '{String.fromUTF8! value}'"
        -- Reject a bit pattern that does not fit in the type, rather than
        -- silently truncating it to the type's low bits (as `ofNat` would).
        if n ≥ 2 ^ floatType.bitwidth then
          throwAt valueStartPos "hexadecimal float constant out of range for type"
        return .ofNat _ n
      else
        throwAt valueStartPos "expected a decimal float or 0x-prefixed hex bit pattern in float attribute"

  -- Determine the type after ':'.
  if let some integerType ← parseOptionalIntegerType then
    return some (← integerAttr integerType)
  else if (← parseOptionalIndexType).isSome then
    return some (← indexAttr)
  else if let some floatType ← parseOptionalFloatType then
    return some (FloatAttr.mk floatType (← floatValue floatType) : Attribute)
  else if let some name ← parseOptionalPrefixedKeyword .exclamationIdent then
    let some typeAttr := (← resolveOptionalTypeAlias startPos name)
      | throwAt startPos "integer or float type expected after ':' in numeric attribute"
    if let some integerType := typeAttr.cast? IntegerType then
      return some (← integerAttr integerType)
    else if (typeAttr.cast? IndexType).isSome then
      return some (← indexAttr)
    else if let some floatType := typeAttr.cast? FloatType then
      return some (FloatAttr.mk floatType (← floatValue floatType) : Attribute)
    else
      throwAt startPos "integer or float type expected after ':' in numeric attribute"
  else
    throwAt startPos "integer or float type expected after ':' in numeric attribute"

/--
  Parse a string attribute.
  Its syntax is a string literal enclosed in double quotes, e.g., `"foo"`.
-/
def parseStringAttr (errorMsg : String := "string attribute expected") :
    AttrParserM StringAttr := do
  match ← parseOptionalStringAttr with
  | some stringAttr => return stringAttr
  | none => throwAtCurrentPos errorMsg

/--
  Parse a unit attribute, if present.
  Its syntax is the keyword `unit`.
-/
def parseOptionalUnitAttr : AttrParserM (Option UnitAttr) := do
  if ← parseOptionalKeyword "unit".toByteArray then
    return some UnitAttr.mk
  return none

/--
  Parse a dense array attribute, if present.
  Its syntax is `array<iN>` or `array<iN: v1, v2, ...>`.
-/
def parseOptionalDenseArrayAttr : AttrParserM (Option DenseArrayAttr) := do
  if !(← parseOptionalKeyword "array".toByteArray) then
    return none
  parsePunctuation "<"
  let elementType ← parseIntegerType "integer type expected in dense array attribute"
  let mut values : Array Int := #[]
  if ← parseOptionalPunctuation ":" then
    values ← parseList (parseInteger false true)
  parsePunctuation ">"
  return some (DenseArrayAttr.mk elementType values)

def parseFastMathFlag : AttrParserM FastMathFlagsAttr := do
  if (← parseOptionalKeyword "fast".toByteArray) then
    return { nnan := true, ninf := true, nsz := true }
  else if (← parseOptionalKeyword "nnan".toByteArray) then
    return { nnan := true, ninf := false, nsz := false }
  else if (← parseOptionalKeyword "ninf".toByteArray) then
    return { nnan := false, ninf := true, nsz := false }
  else if (← parseOptionalKeyword "nsz".toByteArray) then
    return { nnan := false, ninf := false, nsz := true }
  else if (← parseOptionalKeyword "none".toByteArray) then
    return { nnan := false, ninf := false, nsz := false }
  else
    return { nnan := false, ninf := false, nsz := false }

/--
  Parse an optional fastmath flags attribute, if present.
-/
def parseFloatFastMathFlagsAttr : AttrParserM (Option FastMathFlagsAttr) := do
  parsePunctuation "<"
  let values ← parseList parseFastMathFlag
  parsePunctuation ">"
  let mut floatFastMathFlags := FastMathFlagsAttr.mk false false false
  for flag in values do
    floatFastMathFlags := { floatFastMathFlags with
      nnan := floatFastMathFlags.nnan || flag.nnan,
      ninf := floatFastMathFlags.ninf || flag.ninf,
      nsz := floatFastMathFlags.nsz || flag.nsz }
  return some floatFastMathFlags

def parseIntegerOverflowFlag : AttrParserM (Bool × Bool) := do
  if ← parseOptionalKeyword "none".toByteArray then
    return (false, false)
  if ← parseOptionalKeyword "nsw".toByteArray then
    return (true, false)
  if ← parseOptionalKeyword "nuw".toByteArray then
    return (false, true)
  throwAtCurrentPos "expected integer overflow flag to be one of: none, nsw, nuw"

def parseIntegerOverflowFlags : AttrParserM (Bool × Bool) := do
  parsePunctuation "<"
  let values ← parseList parseIntegerOverflowFlag
  parsePunctuation ">"
  let mut nsw := false
  let mut nuw := false
  for (flagNsw, flagNuw) in values do
    nsw := nsw || flagNsw
    nuw := nuw || flagNuw
  return (nsw, nuw)

def isClosingBracket (kind : TokenKind) : Bool :=
  kind = .greater || kind = .rParen || kind = .rSquare || kind = .rBrace

def isOpeningBracket (kind : TokenKind) : Bool :=
  kind = .less || kind = .lParen || kind = .lSquare || kind = .lBrace

def matchingBracket! (kind : TokenKind) : TokenKind :=
  match kind with
  | .greater => .less
  | .rParen => .lParen
  | .rSquare => .lSquare
  | .rBrace => .lBrace
  | .less => .greater
  | .lParen => .rParen
  | .lSquare => .rSquare
  | _ => .rBrace

/--
  Parse the body of an unregistered attribute, which is a balanced
  string for `<`, `(`, `[`, `{`, and may contain string literals.
  The opening token is expected to have already been consumed when this function is called.
  The ending token (by default `>`) is not consumed by this function.
-/
private def parseUnregisteredAttrBody (endToken : TokenKind := .greater)
    (startPos : Option Parser.Location := none) : AttrParserM String := do
  let startPos := startPos.getD (← peekToken).slice.start

  /- This stack corresponds to the brackets that are still open. -/
  let mut bracketStack : Array TokenKind := #[]
  let mut endPos : Parser.Location := { byteOffset := 0 }

  /- Read tokens one by one until we close the last `>` -/
  repeat
    let token ← peekToken

    /- Open a new bracket -/
    if isOpeningBracket token.kind then
      let _ ← consumeToken
      bracketStack := bracketStack.push token.kind

    /- Close a bracket -/
    else if isClosingBracket token.kind then
      let expected := matchingBracket! token.kind
      let closingName := match token.kind with
        | .greater => "`>`" | .rParen => "`)`" | .rSquare => "`]`" | _ => "`}`"
      /- If we don't have any open bracket, either we end the parsing if
         the bracket is the last `>`, or we raise an error. -/
      if bracketStack.isEmpty then
        if token.kind == endToken then
          endPos := token.slice.start
          break
        throwAt token.slice.start s!"unexpected closing bracket {closingName} in attribute body"
      /- If we have an open bracket, check that we are closing it
         with the right bracket kind. -/
      if bracketStack.back! != expected then
        throwAt token.slice.start s!"unexpected closing bracket {closingName} in attribute body"
      let _ ← consumeToken
      bracketStack := bracketStack.pop

    /- Checking for unexpected EOF -/
    else if token.kind == .eof then
      throwAt token.slice.start "unexpected end of file before closing of attribute body"

    /- Other tokens -/
    else
      let _ ← consumeToken
  let input := (← getThe ParserState).input
  let body := (Slice.mk startPos endPos).of input
  match String.fromUTF8? body with
  | some s => return s
  | none => throwAt startPos "failed converting attribute body to string"

/--
  Parse a dialect type or a type alias, if present.
  A dialect type has the form `!dialect.name`, `!dialect.name<body>` or `!name<body>`; a bare
  `!name` is an alias.
-/
partial def parseOptionalDialectType : AttrParserM (Option TypeAttr) := do
  let startPos ← getPos
  let dialectName ← parseOptionalPrefixedKeyword .exclamationIdent
  let some dialectName := dialectName | return none
  if let some type ← resolveOptionalTypeAlias startPos dialectName then
    return some type
  if !(← getThe AttrParserState).allowUnregisteredDialect then
    throwAt startPos s!"type '!{String.fromUTF8! dialectName}' is not registered. \
      Consider using --allow-unregistered-dialect."
  if let true ← parseOptionalPunctuation "<" then
    let _ ← parseUnregisteredAttrBody
    let endPos := (← peekToken).slice.stop
    parsePunctuation ">"
    let value := (Slice.mk startPos endPos).of (← getThe ParserState).input
    return some (⟨UnregisteredAttr.mk (String.fromUTF8! value) true none, by grind⟩)
  else
    return some (⟨UnregisteredAttr.mk ("!" ++ String.fromUTF8! dialectName) true none, by grind⟩)

/--
  Consume the type name `!name`, or (exclusively) `name` without the dialect prefix when
  `short`. Consumes nothing if the name is not there.
-/
private def parseOptionalTypeName (name : String) (short : Bool) : AttrParserM Bool := do
  if short then
    let mnemonic := match name.splitOn "." with
      | _dialect :: mnemonic@(_ :: _) => ".".intercalate mnemonic
      | _ => name
    return ← parseOptionalKeyword mnemonic.toByteArray
  let token ← peekToken
  let .exclamationIdent := token.kind | return false
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ name.toByteArray then return false
  let _ ← consumeToken
  return true

/--
  The LLVM types that take no parameters. `void` and `ptr` have their own parsers.
-/
private def llvmParameterlessTypes : List String :=
  ["llvm.x86_amx", "llvm.ppc_fp128", "llvm.label", "llvm.metadata", "llvm.token"]

/--
  Parse the parameterless type `!name`, or (exclusively) `name` without the dialect prefix
  when `short`.
-/
def parseOptionalUnregisteredSingletonType (name : String) (short := false) :
    AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName name short) then return none
  return some ⟨UnregisteredAttr.mk ("!" ++ name) true none, by grind⟩

/--
  Parse the type `!dialect.name<...>`, or (exclusively) `name<...>` without the dialect prefix when
  `short`. The body is kept as written, so both spellings print as `!dialect.name<...>`.
-/
def parseOptionalUnregisteredType (name : String) (short := false) :
    AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName name short) then return none
  let startPos ← getPos
  parsePunctuation "<"
  let _ ← parseUnregisteredAttrBody
  let endPos := (← peekToken).slice.stop
  parsePunctuation ">"
  let body := (Slice.mk startPos endPos).of (← getThe ParserState).input
  return some ⟨UnregisteredAttr.mk ("!" ++ name ++ String.fromUTF8! body) true none, by grind⟩

/--
  Attributes VeIR registers but does not interpret: everything between `<` and
  `>` is kept verbatim and printed back unchanged.
-/
private def verbatimBodyAttrs : List (ByteArray × (String → Attribute)) :=
  [ ("llvm.cconv".toByteArray, fun body => (CConvAttr.mk body : Attribute)),
    ("llvm.linkage".toByteArray, fun body => (LinkageAttr.mk body : Attribute)),
    ("llvm.framePointerKind".toByteArray, fun body => (FramePointerKindAttr.mk body : Attribute)),
    ("llvm.uwtableKind".toByteArray, fun body => (UwtableKindAttr.mk body : Attribute)),
    ("llvm.tailcallkind".toByteArray, fun body => (TailCallKindAttr.mk body : Attribute)),
    ("llvm.mlir.module_flag".toByteArray, fun body => (ModuleFlagAttr.mk body : Attribute)),
    ("llvm.constant_range".toByteArray, fun body => (ConstantRangeAttr.mk body : Attribute)),
    ("llvm.tbaa_tag".toByteArray, fun body => (TbaaTagAttr.mk body : Attribute)),
    ("llvm.memory_effects".toByteArray, fun body => (MemoryEffectsAttr.mk body : Attribute)),
    ("llvm.loop_annotation".toByteArray, fun body => (LoopAnnotationAttr.mk body : Attribute)),
    ("llvm.target_features".toByteArray, fun body => (TargetFeaturesAttr.mk body : Attribute)),
    ("llvm.captures".toByteArray, fun body => (CapturesAttr.mk body : Attribute)),
    ("dlti.dl_spec".toByteArray, fun body => (DlSpecAttr.mk body : Attribute)),
    ("vector.kind".toByteArray, fun body => (VectorKindAttr.mk body : Attribute)) ]

/--
  Resolve a just-consumed `#name` as an attribute alias. Returns `none` when the name denotes a
  dialect attribute instead, i.e. it contains a `.` or is directly followed by `<body>`.
-/
def resolveOptionalAttrAlias (startPos : Location) (name : ByteArray) :
    AttrParserM (Option Attribute) := do
  let next ← peekToken
  -- `startPos + 1 + name.size` is the end of the `#name` token, so this `<` has no space before it.
  let hasBody := next.kind == .less
    && next.slice.start.byteOffset == startPos.byteOffset + 1 + name.size
  if hasBody || name.toList.contains '.'.toUInt8 then
    return none
  let some attr := (← getThe AttrParserState).attrAliases[name]?
    | throwAt startPos s!"undefined attribute alias id '{String.fromUTF8! name}'"
  return some attr

/--
  Parse a dialect attribute or an attribute alias, if present.
  A dialect attribute has the form `#dialect.name` or `#dialect.name<body>`; a bare `#name` is an
  alias. Attributes VeIR understands are decoded; any other one is kept as an `UnregisteredAttr`
  when unregistered dialects are allowed. Its optional trailing `: type` is parsed by
  `parseOptionalAttribute`, since the type parser is defined further down.
-/
partial def parseOptionalDialectAttr : AttrParserM (Option Attribute) := do
  let startPos ← getPos
  let dialectName ← parseOptionalPrefixedKeyword .hashIdent
  let some dialectName := dialectName | return none

  if let some attr ← resolveOptionalAttrAlias startPos dialectName then
    return some attr

  if dialectName = "llvm.fastmath".toByteArray then do
    return ← parseFloatFastMathFlagsAttr

  if dialectName = "arith.overflow".toByteArray then do
    let (nsw, nuw) ← parseIntegerOverflowFlags
    return some (ArithIntegerOverflowFlagsAttr.mk nsw nuw : Attribute)

  if let some (_, toAttr) := verbatimBodyAttrs.find? (fun (name, _) => dialectName == name) then
    parsePunctuation "<"
    let body ← parseUnregisteredAttrBody
    parsePunctuation ">"
    return some (toAttr body)

  if !(← getThe AttrParserState).allowUnregisteredDialect then
    throwAt startPos s!"attribute '#{String.fromUTF8! dialectName}' is not registered. \
      Consider using --allow-unregistered-dialect."
  /- The body is optional: `#foo.bar` is as valid as `#foo.bar<baz>`. -/
  if !(← parseOptionalPunctuation "<") then
    return some (UnregisteredAttr.mk ("#" ++ String.fromUTF8! dialectName) false none)
  let _ ← parseUnregisteredAttrBody
  let endPos := (← peekToken).slice.stop
  parsePunctuation ">"
  let value := (Slice.mk startPos endPos).of (← getThe ParserState).input
  return some (UnregisteredAttr.mk (String.fromUTF8! value) false none)

/--
  Parse a flat symbol reference attribute, if present.
  Its syntax is `@ident` or `@"string"`.
-/
def parseOptionalFlatSymbolRefAttr : AttrParserM (Option FlatSymbolRefAttr) := do
  let some name ← parseOptionalPrefixedKeyword .atIdent | return none
  return some (FlatSymbolRefAttr.mk ("@" ++ String.fromUTF8! name))

/--
  Parse a symbol reference attribute, if present: a flat reference `@root`,
  optionally followed by nested references as in `@comdat::@selector`.
-/
def parseOptionalSymbolRefAttr : AttrParserM (Option Attribute) := do
  let some root ← parseOptionalFlatSymbolRefAttr | return none
  let mut nested := #[]
  repeat
    if (← peekToken).kind != .colon then break
    parsePunctuation ":"
    parsePunctuation ":" "Expected '::' before a nested symbol reference"
    let pos := (← peekToken).slice.start
    let some name ← parseOptionalFlatSymbolRefAttr
      | throwAt pos "Expected a symbol reference after '::'"
    nested := nested.push name
  if nested.isEmpty then
    return some (.flatSymbolRefAttr root)
  return some (.symbolRefAttr ⟨root, nested⟩)

/--
  Parse a location attribute, if present.
  A location attribute has the form `loc(body)`.
-/
partial def parseOptionalLocationAttr : AttrParserM (Option Attribute) := do
  if !(← parseOptionalKeyword "loc".toByteArray) then
    return none
  parsePunctuation "("
  let body ← parseUnregisteredAttrBody .rParen
  parsePunctuation ")"
  return some (LocationAttr.mk body)

/-! ## Affine maps -/

/--
  The source names of the binders of an affine map being parsed. The names are only
  used to resolve identifiers and to report diagnostics in the user's spelling; the
  parsed `AffineMap` uses positional binders and does not keep them.
-/
structure AffineBinderEnv where
  dims : Array ByteArray := #[]
  syms : Array ByteArray := #[]
  simplify : Bool := true

namespace AffineBinderEnv

/-- In raw mode keep the syntax tree, but use its folded form for legality checks. -/
private def forCheck (env : AffineBinderEnv) (e : AffineExpr) : AffineExpr :=
  if env.simplify then e else e.simplify

/-- Resolve a binder name to the dimension or symbol it denotes. -/
def lookup? (env : AffineBinderEnv) (name : ByteArray) : Option AffineExpr :=
  match env.dims.findIdx? (· == name) with
  | some i => some (.dim i)
  | none => (env.syms.findIdx? (· == name)).map AffineExpr.sym

def dimName (env : AffineBinderEnv) (i : Nat) : String :=
  (env.dims[i]?.bind String.fromUTF8?).getD s!"d{i}"

def symName (env : AffineBinderEnv) (j : Nat) : String :=
  (env.syms[j]?.bind String.fromUTF8?).getD s!"s{j}"

/-- Print an expression with the source binder names, for diagnostics. -/
def render (env : AffineBinderEnv) (e : AffineExpr) : String :=
  e.toStringWith env.dimName env.symName

end AffineBinderEnv

/-- Keywords of the affine expression syntax, which cannot be used as binder names. -/
def affineKeywords : List ByteArray :=
  ["floordiv", "ceildiv", "mod"].map String.toByteArray

/--
  Parse a binder list up to and including its closing bracket (the opening bracket
  has already been consumed), adding the names to `env` as dimensions if `isDim`,
  or as symbols otherwise.
-/
def parseAffineBinders (parseClose : AttrParserM Bool) (isDim : Bool)
    (env : AffineBinderEnv) : AttrParserM AffineBinderEnv := do
  let mut env := env
  if ← parseClose then return env
  repeat
    let pos ← getPos
    let name ← parseIdentifier "expected bare identifier in affine map binder list"
    let nameStr := String.fromUTF8! name
    if affineKeywords.contains name then
      throwAt pos s!"'{nameStr}' is a reserved keyword and cannot be used as an affine binder"
    if (env.lookup? name).isSome then
      throwAt pos s!"redefinition of identifier '{nameStr}'"
    env := if isDim then { env with dims := env.dims.push name }
      else { env with syms := env.syms.push name }
    if ← parseClose then return env
    parsePunctuation "," "expected ',' or closing bracket in affine map binder list"
  return env

/--
  Check that a product is semi-affine, as MLIR's parser does: one operand must be
  symbolic or constant.
-/
def checkAffineMul (env : AffineBinderEnv) (pos : Location) (lhs rhs : AffineExpr) :
    AttrParserM Unit := do
  if (env.forCheck lhs).isSymbolicOrConstant || (env.forCheck rhs).isSymbolicOrConstant then return
  throwAt pos s!"non-affine expression '{env.render (.mul lhs rhs)}': at least one of the multiply operands has to be either a constant or symbolic"

/--
  Check that the right operand of `floordiv`, `ceildiv`, or `mod` is symbolic or
  constant, as MLIR's parser does.
-/
def checkAffineDivisor (env : AffineBinderEnv) (pos : Location) (op : String)
    (lhs rhs : AffineExpr) (mk : AffineExpr → AffineExpr → AffineExpr) : AttrParserM Unit := do
  if (env.forCheck rhs).isSymbolicOrConstant then return
  throwAt pos s!"non-affine expression '{env.render (mk lhs rhs)}': right operand of {op} has to be either a constant or symbolic"

mutual

/-- Parse a parenthesized expression, a binder name, or an integer literal. -/
partial def parseAffinePrimary (env : AffineBinderEnv) : AttrParserM AffineExpr := do
  let pos ← getPos
  if ← parseOptionalPunctuation "(" then
    let e ← parseAffineExpr env
    parsePunctuation ")" "expected ')' in affine expression"
    return e
  if let some name ← parseOptionalIdentifier then
    match env.lookup? name with
    | some e => return e
    | none => throwAt pos s!"use of undeclared identifier '{String.fromUTF8! name}'"
  if let some n ← parseOptionalInteger (allowBoolean := false) (allowNegative := false) then
    if n > 2 ^ 63 then throwAt pos "constant too large for index"
    return .const (if n = 2 ^ 63 then -n else n)
  throwAt pos "expected affine expression"

/-- Parse an operand, with optional unary minus: `-x` is `x * -1`. -/
partial def parseAffineOperand (env : AffineBinderEnv) : AttrParserM AffineExpr := do
  if ← parseOptionalPunctuation "-" then
    match ← parseAffineOperand env with
    | .const c => return if AffineExpr.fitsInt64 (-c) then .const (-c) else .mul (.const c) (.const (-1))
    | e => return if env.simplify then e.mkNeg else .mul e (.const (-1))
  parseAffinePrimary env

/-- Parse a left-associative chain of `*`, `floordiv`, `ceildiv`, and `mod`. -/
partial def parseAffineTerm (env : AffineBinderEnv) : AttrParserM AffineExpr := do
  let mut lhs ← parseAffineOperand env
  repeat
    let pos ← getPos
    if ← parseOptionalPunctuation "*" then
      let rhs ← parseAffineOperand env
      checkAffineMul env pos lhs rhs
      lhs := if env.simplify then lhs.mkMul rhs else .mul lhs rhs
    else if ← parseOptionalKeyword "floordiv".toByteArray then
      let rhs ← parseAffineOperand env
      checkAffineDivisor env pos "floordiv" lhs rhs .floorDiv
      lhs := if env.simplify then lhs.mkFloorDiv rhs else .floorDiv lhs rhs
    else if ← parseOptionalKeyword "ceildiv".toByteArray then
      let rhs ← parseAffineOperand env
      checkAffineDivisor env pos "ceildiv" lhs rhs .ceilDiv
      lhs := if env.simplify then lhs.mkCeilDiv rhs else .ceilDiv lhs rhs
    else if ← parseOptionalKeyword "mod".toByteArray then
      let rhs ← parseAffineOperand env
      checkAffineDivisor env pos "mod" lhs rhs .mod
      lhs := if env.simplify then lhs.mkMod rhs else .mod lhs rhs
    else
      break
  return lhs

/-- Parse a left-associative chain of `+` and `-`: `a - b` is `a + b * -1`. -/
partial def parseAffineExpr (env : AffineBinderEnv) : AttrParserM AffineExpr := do
  let mut lhs ← parseAffineTerm env
  repeat
    if ← parseOptionalPunctuation "+" then
      let rhs ← parseAffineTerm env
      lhs := if env.simplify then lhs.mkAdd rhs else .add lhs rhs
    else if ← parseOptionalPunctuation "-" then
      let rhs ← parseAffineTerm env
      lhs := if env.simplify then lhs.mkAdd (rhs.mkMul (.const (-1)))
        else .add lhs (.mul rhs (.const (-1)))
    else
      break
  return lhs

end

/--
  Parse an affine map body `(d0, …)[s0, …] -> (e0, …)`.
  The result is simplified by default, as MLIR does when building the map.
  Pass `simplify := false` to keep the expressions as written.
-/
def parseAffineMapBody (simplify : Bool := true) : AttrParserM AffineMap := do
  parsePunctuation "(" "expected '(' at start of affine map dimension list"
  let mut env ← parseAffineBinders (parseOptionalPunctuation ")") true { simplify }
  if ← parseOptionalPunctuation "[" then
    env ← parseAffineBinders (parseOptionalPunctuation "]") false env
  parsePunctuation "->" "expected '->' in affine map"
  parsePunctuation "(" "expected '(' at start of affine map results"
  let mut results : Array AffineExpr := #[]
  if !(← parseOptionalPunctuation ")") then
    repeat
      results := results.push (← parseAffineExpr env)
      if ← parseOptionalPunctuation ")" then break
      parsePunctuation "," "expected ',' or ')' in affine map results"
  return { numDims := env.dims.size, numSymbols := env.syms.size, results }

/--
  Parse an affine map attribute, if present.
  Its syntax is `affine_map<...>`, e.g. `affine_map<(d0, d1) -> (d0, d1)>`.
-/
def parseOptionalAffineMapAttr : AttrParserM (Option AffineMapAttr) := do
  if !(← parseOptionalKeyword "affine_map".toByteArray) then
    return none
  parsePunctuation "<" "expected '<' after 'affine_map'"
  let map ← parseAffineMapBody
  parsePunctuation ">" "expected '>' to close affine map"
  return some (AffineMapAttr.mk map)

/--
  Parse an LLVM void type `!llvm.void`, if present.
-/
partial def parseOptionalLLVMVoidType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "llvm.void".toByteArray then return none
  let _ ← consumeToken
  return some LLVM.VoidType.mk

/--
  Parse a PDL range handle type `!pdl.range<...>`, if present. MLIR restricts
  the element to the four handle types, so a range never nests.
-/
partial def parseOptionalPDLRangeType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "pdl.range".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let element ←
    if ← parseOptionalKeyword "attribute".toByteArray then
      pure PDL.RangeElement.attribute
    else if ← parseOptionalKeyword "operation".toByteArray then
      pure PDL.RangeElement.operation
    else if ← parseOptionalKeyword "type".toByteArray then
      pure PDL.RangeElement.type
    else if ← parseOptionalKeyword "value".toByteArray then
      pure PDL.RangeElement.value
    else
      throwAtCurrentPos "expected the element of a '!pdl.range' to be one of 'attribute', 'operation', 'type' or 'value'"
  parsePunctuation ">"
  return some (PDL.RangeType.mk element)

/--
  Parse a PDL attribute handle type `!pdl.attribute`, if present.
-/
partial def parseOptionalPDLAttributeType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "pdl.attribute".toByteArray then return none
  let _ ← consumeToken
  return some PDL.AttributeType.mk

/--
  Parse a PDL operation handle type `!pdl.operation`, if present.
-/
partial def parseOptionalPDLOperationType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "pdl.operation".toByteArray then return none
  let _ ← consumeToken
  return some PDL.OperationType.mk

/--
  Parse a PDL value handle type `!pdl.value`, if present.
-/
partial def parseOptionalPDLValueType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "pdl.value".toByteArray then return none
  let _ ← consumeToken
  return some PDL.ValueType.mk

/--
  Parse a PDL type handle type `!pdl.type`, if present.
-/
partial def parseOptionalPDLTypeType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "pdl.type".toByteArray then return none
  let _ ← consumeToken
  return some PDL.TypeType.mk

/--
  Parse cuda-tile's pointer type, if present
  Its syntax is `!cuda_tile.ptr<type>`, where type will be a CudaTileNumberType
  At present, this is just integer types.
-/
partial def parseOptionalCudaTilePointerType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "cuda_tile.ptr".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let intTy ← parseIntegerType
  parsePunctuation ">"
  return some (CudaTile.PointerType.mk intTy)

/--
  Parse the IO address type `!io.address`, if present.
-/
partial def parseOptionalIoAddressType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "io.address".toByteArray then return none
  let _ ← consumeToken
  return some Io.AddressType.mk

/--
  Parse HEIR's modarith type, if present.
  Its syntax is `!mod_arith.int<{IntegerAttr}>`, e.g., `!mod_arith.int<17 : i32>`.
  The modulus is kept as written (see `AttrParserState.rawIntegerLiterals`).
-/
def parseOptionalModArithType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "mod_arith.int".toByteArray then
    return none
  let _ ← consumeToken
  parsePunctuation "<"
  let some modulus ← withRawIntegerLiterals parseOptionalNumericAttr
    | throwAtCurrentPos "modarith type modulus expected"
  let some modulus := modulus.cast? IntegerAttr
    | throwAtCurrentPos "modarith type modulus expected"
  parsePunctuation ">"
  return some (ModArithType.mk modulus)

/--
  Parse an optional felt-type field-name annotation: `<"name">`.
-/
def parseOptionalFeltFieldName : AttrParserM (Option ByteArray) := do
  if ← parseOptionalPunctuation "<" then
    let some name ← parseOptionalStringLiteral
      | throwString "felt type field name (string literal) expected"
    parsePunctuation ">"
    return some name
  return none

/--
  Parse an LLZK felt type, if present.
  Its syntax is `!felt.type` or `!felt.type<"name">`.
-/
def parseOptionalFeltType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "felt.type".toByteArray then
    return none
  let _ ← consumeToken
  let fieldName ← parseOptionalFeltFieldName
  return some (FeltType.mk fieldName)

/--
  Parse an LLZK felt-const attribute, if present.
  Current named-field syntax is `#felt<const N : !felt.type<"name">>`;
  unnamed constants use `#felt<const N>`. Legacy named-field spellings and
  outer type annotations are accepted and canonicalized when printed.
-/
def parseOptionalFeltConstAttr : AttrParserM (Option FeltConstAttr) := do
  let token ← peekToken
  let .hashIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let name := { token.slice with start := token.slice.start + 1 }.of input
  if name ≠ "felt".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  if !(← parseOptionalKeyword "const".toByteArray) then
    throwString "#felt<...> attribute body must begin with `const`"
  let some val ← parseOptionalInteger false true
    | throwString "#felt<const ...> expects an integer value"

  -- Current LLZK syntax carries a named felt type inside the attribute body.
  if ← parseOptionalPunctuation ":" then
    if let some ftAttr ← parseOptionalFeltType then
      parsePunctuation ">"
      let Attribute.feltType ft := ftAttr.val
        | throwString "#felt<const N>'s type annotation must be !felt.type"
      return some (FeltConstAttr.mk val ft)

    -- Compatibility with the historical `: <"name">` spelling.
    let some innerFieldName ← parseOptionalFeltFieldName
      | throwString "#felt<const N : ...> expects a !felt.type"
    parsePunctuation ">"
    parsePunctuation ":"
    let some ftAttr ← parseOptionalFeltType
      | throwString "#felt<const N> expects a !felt.type annotation"
    let Attribute.feltType ft := ftAttr.val
      | throwString "#felt<const N>'s type annotation must be !felt.type"
    if ft.fieldName ≠ some innerFieldName then
      throwString "#felt<const N : <\"...\">> inner field name disagrees with outer !felt.type<\"...\"> annotation"
    return some (FeltConstAttr.mk val ft)

  -- Also accept the original legacy body `N <"name">`.
  let innerFieldName ← parseOptionalFeltFieldName
  parsePunctuation ">"
  if ← parseOptionalPunctuation ":" then
    let some ftAttr ← parseOptionalFeltType
      | throwString "#felt<const N> expects a !felt.type annotation"
    let Attribute.feltType ft := ftAttr.val
      | throwString "#felt<const N>'s type annotation must be !felt.type"
    if let some inner := innerFieldName then
      if ft.fieldName ≠ some inner then
        throwString "#felt<const N : <\"...\">> inner field name disagrees with outer !felt.type<\"...\"> annotation"
    return some (FeltConstAttr.mk val ft)
  return some (FeltConstAttr.mk val (FeltType.mk innerFieldName))

/-! ## ClangIR (`cir`) types and attributes -/

/--
  Parse ClangIR's integer type, if present.
  Its syntax is `!cir.int<s, N>` (signed) or `!cir.int<u, N>` (unsigned).
-/
def parseOptionalCirIntType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "cir.int".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let isSigned ←
    if ← parseOptionalKeyword "s".toByteArray then pure true
    else if ← parseOptionalKeyword "u".toByteArray then pure false
    else throwAtCurrentPos "cir.int signedness expected ('s' or 'u')"
  parsePunctuation ","
  let some width ← parseOptionalInteger false false
    | throwAtCurrentPos "cir.int bitwidth expected"
  if width ≤ 0 then throwAtCurrentPos "cir.int bitwidth must be positive"
  parsePunctuation ">"
  return some (CirIntType.mk isSigned width.toNat)

/-- Parse ClangIR's boolean type `!cir.bool`, if present. -/
def parseOptionalCirBoolType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "cir.bool".toByteArray then return none
  let _ ← consumeToken
  return some CirBoolType.mk

/--
  Parse ClangIR's integer attribute, if present.
  Its syntax is `#cir.int<N> : !cir.int<s|u, W>`; the type annotation is mandatory.
-/
def parseOptionalCirIntAttr : AttrParserM (Option CirIntAttr) := do
  let token ← peekToken
  let .hashIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let name := { token.slice with start := token.slice.start + 1 }.of input
  if name ≠ "cir.int".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let some value ← parseOptionalInteger false true
    | throwAtCurrentPos "#cir.int<...> expects an integer value"
  parsePunctuation ">"
  parsePunctuation ":"
  let some tyAttr ← parseOptionalCirIntType
    | throwAtCurrentPos "#cir.int<N> expects a !cir.int type annotation"
  let .cirIntType ty := tyAttr.val
    | throwAtCurrentPos "#cir.int<N> expects a !cir.int type annotation"
  return some (CirIntAttr.mk value ty)

/-- Parse ClangIR's boolean attribute `#cir.bool<true|false> : !cir.bool`, if present. -/
def parseOptionalCirBoolAttr : AttrParserM (Option CirBoolAttr) := do
  let token ← peekToken
  let .hashIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let name := { token.slice with start := token.slice.start + 1 }.of input
  if name ≠ "cir.bool".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let value ←
    if ← parseOptionalKeyword "true".toByteArray then pure true
    else if ← parseOptionalKeyword "false".toByteArray then pure false
    else throwAtCurrentPos "#cir.bool<...> expects `true` or `false`"
  parsePunctuation ">"
  parsePunctuation ":"
  let some _ ← parseOptionalCirBoolType
    | throwAtCurrentPos "#cir.bool<b> expects a !cir.bool type annotation"
  return some (CirBoolAttr.mk value)

/--
  Parse CIRCT's HW dialect's `ModulePort::Direction` type.
  Its syntax is `(input|output|inout)`.
-/
def parseOptionalHWModulePortDirection : AttrParserM (Option HW.ModulePort.Direction) := do
  if (← parseOptionalKeyword "input".toByteArray) then
    return some .input
  if (← parseOptionalKeyword "output".toByteArray) then
    return some .output
  if (← parseOptionalKeyword "inout".toByteArray) then
    return some .inout
  return none

/--
  Parse CIRCT's HW dialect's `ModulePort` type.
  Its syntax is `(input|output|inout) name : iN`.
-/
def parseOptionalHWModulePort : AttrParserM (Option HW.ModulePort) := do
  let .some dir ← parseOptionalHWModulePortDirection | return none
  let name := String.fromUTF8! (← parseIdentifier)
  parsePunctuation ":"
  let type ← parseIntegerType
  return some { dir, name, type }

def parseHWModulePort (errorMsg : String := "module port expected") : AttrParserM (HW.ModulePort) := do
  match ← parseOptionalHWModulePort with
  | some ty => return ty
  | none => throwAtCurrentPos errorMsg

/--
  Parse CIRCT's HW dialect's `ModuleType` type.
  Its syntax is `!hw.modty<ports>` where `ports` is a comma delimited list of `ModulePort`s.
-/
def parseOptionalHWModuleType : AttrParserM (Option HW.ModuleType) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "hw.modty".toByteArray then return none
  let _ ← consumeToken
  let ports ← parseDelimitedList .angle parseHWModulePort
  return some { ports }

/--
  Parse CIRCT's `seq` dialect's `ClockType` type.
  Its syntax is `!seq.clock` (no parameters).
-/
def parseOptionalSeqClockType : AttrParserM (Option Seq.ClockType) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "seq.clock".toByteArray then return none
  let _ ← consumeToken
  return some {}

/--
  Parse CIRCT's `seq` dialect's `FirMemType` type.
  Its syntax is `!seq.firmem<depth x width>`, with an optional `, mask maskWidth` for a
  masked memory.
-/
def parseOptionalSeqFirMemType : AttrParserM (Option Seq.FirMemType) := do
  if !(← parseOptionalTypeName "seq.firmem" false) then return none
  parsePunctuation "<"
  let depth ← parseInteger false false "memory depth expected"
  parseShapeSeparator
  let width ← parseInteger false false "memory word width expected"
  let maskWidth ←
    if ← parseOptionalPunctuation "," then
      parseKeyword "mask".toByteArray
      pure (some (← parseInteger false false "mask width expected").toNat)
    else
      pure none
  parsePunctuation ">"
  return some { depth := depth.toNat, width := width.toNat, maskWidth }

/-
  Parse an SMT sort type, if present.
  Its syntax is `!smt.bool` or `!smt.bv<width>`.
-/
def parseOptionalSMTSortType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  let isBool := typeName == "smt.bool".toByteArray
  let isBv := typeName == "smt.bv".toByteArray
  if !isBool && !isBv then return none
  let _ ← consumeToken
  if isBool then
    return some (TypeAttr.of SMT.SortType .bool)
  parsePunctuation "<"
  let width ← parseInteger false false
  parsePunctuation ">"
  if width ≤ 0 then
    throwAtCurrentPos "SMT bit-vector width must be positive"
  return some (TypeAttr.of SMT.SortType (.bv width.toNat))

/-- A parsed entry in an LLVM function type's parameter list. -/
inductive LLVMFuncParam
  | type (ty : TypeAttr)
  | ellipsis

/-- The error for an opaque LLVM struct, which VeIR rejects. -/
private def opaqueStructError := "opaque LLVM struct types are not supported"

mutual

/--
  Parse the body of a shaped type, `<dim x ... x element-type>`, after its keyword.
  `kind` names the type in error messages. Zero-sized dimensions are only accepted if
  `allowZero` is set, and the element type must satisfy `isValidElementType`.
-/
partial def parseShapedTypeBody (kind : String) (allowZero : Bool)
    (isValidElementType : Attribute → Bool) (allowScalable := false) :
    AttrParserM (Array Nat × Array Bool × TypeAttr) := do
  parsePunctuation "<"
  let mut shape := #[]
  let mut scalableDims := #[]
  repeat
    /- Only look for the bracket when scalable dimensions are allowed: a
       nested `←` in the condition would consume it unconditionally. -/
    let isScalable ← if allowScalable then parseOptionalPunctuation "[" else pure false
    if isScalable then
      let some dim ← parseOptionalShapeDimension allowZero
        | throwAtCurrentPos "expected a scalable dimension size"
      parsePunctuation "]"
      shape := shape.push dim
      scalableDims := scalableDims.push true
    else
      let some dim ← parseOptionalShapeDimension allowZero | break
      shape := shape.push dim
      scalableDims := scalableDims.push false
    parseShapeSeparator
  /- Fixed-size shapes are represented by an empty `scalableDims`. -/
  if !scalableDims.any id then
    scalableDims := #[]
  if (← peekToken).kind matches .question | .star then
    throwAtCurrentPos s!"dynamic and unranked {kind} types are not supported"
  let elementTypePos := (← peekToken).slice.start
  let elementType ← parseType s!"{kind} element type expected"
  if !isValidElementType elementType.val then
    throwAt elementTypePos s!"invalid {kind} element type"
  parsePunctuation ">"
  return (shape, scalableDims, elementType)

/--
  Parse a builtin vector type, if present.
  Its syntax is `vector<dimension-list x element-type>`, e.g. `vector<2x4xi32>`;
  the dimension list may be empty, as in `vector<i32>`. A dimension in brackets
  is scalable, as in `vector<[4]xi32>`.
-/
partial def parseOptionalVectorType : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalKeyword "vector".toByteArray) then
    return none
  let (shape, scalableDims, elementType) ←
    parseShapedTypeBody "vector" false VectorType.isValidElementType (allowScalable := true)
  return some (VectorType.mk shape elementType scalableDims)

/--
  Parse a ranked tensor type with a static shape, if present.
  Its syntax is `tensor<dim x ... x type>`, e.g., `tensor<4xf32>` or `tensor<2x4xi32>`.
-/
partial def parseOptionalTensorType : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalKeyword "tensor".toByteArray) then
    return none
  let (shape, _, elementType) ← parseShapedTypeBody "tensor" true TensorType.isValidElementType
  return some (TensorType.mk shape elementType)

/--
  Parse an LLVM pointer type, if present.
  Its syntax is `!llvm.ptr` or `!llvm.ptr<addressSpace>`.
  At present, this is just natural numbers.
-/
partial def parseOptionalLLVMPointerType (short := false) : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName "llvm.ptr" short) then return none
  let mut addressSpace := 0
  if ← parseOptionalPunctuation "<" then
    addressSpace := (← parseInteger false false).toNat
    parsePunctuation ">"
  return some (LLVM.PointerType.mk addressSpace)

/--
  Parse an LLVM array type, if present.
  Its syntax is `!llvm.array<size x type>`,
  or (exclusively) the shorter form `array<size x type>` if the corresponding argument is set.
-/
partial def parseOptionalLLVMArrayType (short := false) : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName "llvm.array" short) then return none
  parsePunctuation "<"
  let size ← parseInteger false false
  parseKeyword "x".toByteArray
  let ty ← parseLLVMType
  parsePunctuation ">"
  return some (LLVM.ArrayType.mk size.toNat ty)

/--
  Parse a function type, if present.
  A function type has the form `(input1, input2, ...) -> (output1, output2, ...)` or
  `(input1, input2, ...) -> output`.
-/
partial def parseOptionalFunctionType : AttrParserM (Option FunctionType) := do
  -- Parse the input types.
  let some inputs ← parseOptionalDelimitedList .paren parseType
    | return none
  -- Convert the parsed types to attributes, as FunctionType stores attributes instead
  -- of types.
  let inputs := inputs.map (fun x => x.val)
  parsePunctuation "->"
  -- Parse the output types as a list.
  match ← parseOptionalDelimitedList .paren parseType with
  | some outputs =>
    -- Convert the parsed types to attributes, as FunctionType stores attributes instead
    -- of types.
    let outputs := outputs.map (fun x => x.val)
    return some (FunctionType.mk inputs outputs (isVarArg := false))
  | none =>
    -- If there is no list of output, check for a single output type.
    let outputType ← parseType "function type output expected"
    return some (FunctionType.mk inputs #[outputType] (isVarArg := false))

/--
  Parse an LLVM struct type, if present.
  Its syntax is `!llvm.struct<...>`, or (exclusively) the shorter form
  `struct<...>` if the corresponding argument is set.

  A struct with a body, literal (`struct<packed? (...)>`) or identified
  (`struct<"name", packed? (...)>`), becomes an `LLVM.StructType` when its
  fields can be parsed. Otherwise, preserve its text as an `UnregisteredAttr`.

  Opaque identified structs (`struct<"name", opaque>`) are rejected.

  LIMITATION: a bare reference to an identified struct (`struct<"name">`, used
  for recursive types) is kept opaquely as an `UnregisteredAttr` holding its
  text, so VeIR cannot resolve such a reference against its definition.
-/
partial def parseOptionalLLVMStructType (short := false) : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName "llvm.struct" short) then return none
  let startPos ← getPos
  parsePunctuation "<"
  let bodyState ← getThe ParserState
  let name ← parseOptionalStringLiteral
  /- A bare reference: keep the text, normalized to the full `!llvm.struct<...>`
     spelling, so both forms produce identical output. -/
  let isReference ← if name.isNone then pure false else do
    if ← parseOptionalPunctuation "," then
      if ← parseOptionalKeyword "opaque".toByteArray then
        throwAt startPos opaqueStructError
      pure false
    else
      pure true
  if isReference then
    let endPos := (← peekToken).slice.stop
    parsePunctuation ">"
    let body := (Slice.mk startPos endPos).of (← getThe ParserState).input
    return some ⟨UnregisteredAttr.mk ("!llvm.struct" ++ String.fromUTF8! body) true none, by grind⟩
  try
    let packed ← parseOptionalKeyword "packed".toByteArray
    let body ← parseDelimitedList .paren parseLLVMType
    parsePunctuation ">"
    return some (LLVM.StructType.mk name packed (body.map (·.val)))
  catch err =>
    /- A nested opaque struct must not be hidden by the fallback below. -/
    if err.msg == opaqueStructError then throw err
    /- Preserve the old opaque parsing for fields VeIR cannot yet model, such
       as address-space pointers. -/
    set bodyState
    let _ ← parseUnregisteredAttrBody
    let endPos := (← peekToken).slice.stop
    parsePunctuation ">"
    let body := (Slice.mk startPos endPos).of (← getThe ParserState).input
    return some ⟨UnregisteredAttr.mk ("!llvm.struct" ++ String.fromUTF8! body) true none, by grind⟩

/--
  Parse a type within an LLVM-dialect type body, accepting the LLVM "pretty-print"
  sugar keywords `void`, `ptr`, `x86_amx`, `ppc_fp128`, `label`, `metadata`, `token`, and
  the bare nested forms `byte<...>`, `array<...>`, `struct<...>`, `func<...>`, and
  `target<...>` in addition to the regular MLIR type forms.

  The bare nested form exists because the LLVM dialect has a custom directive
  `PrettyLLVMType`, which allows types from the LLVM dialect to be written
  without the `!llvm.` prefix when they're already nested inside a LLVM-dialect
  type. For example, `!llvm.array<2 x struct<...>>` is the same as
  `!llvm.array<2 x !llvm.struct<...>>`.

  In practice, this syntax (`PrettyLLVMType`) is used almost everywhere in the
  LLVM dialect wherever a nested type is allowed. So we can always turn on the
  shorthand whenever we know that we're parsing a LLVM-dialect type.

  Upstream MLIR handles this convenience syntax by rolling their own parser and
  printer. VeIR needs to do the same. We only handle the parser part for now
  since always printing the full `!llvm.` prefix is still valid syntax.

  Source: see `dispatchParse` and `LLVM::parsePrettyLLVMType` in
  `mlir/lib/Dialect/LLVMIR/IR/LLVMTypeSyntax.cpp`.
-/
partial def parseLLVMType (errorMsg : String := "type expected") : AttrParserM TypeAttr := do
  if ← parseOptionalKeyword "void".toByteArray then
    return LLVM.VoidType.mk
  if let some type ← parseOptionalLLVMPointerType true then
    return type
  if let some type ← parseOptionalByteType true then
    return type
  if let some type ← parseOptionalLLVMArrayType true then
    return type
  if let some type ← parseOptionalLLVMStructType true then
    return type
  if let some type ← parseOptionalLLVMFunctionType true then
    return type
  for name in llvmParameterlessTypes do
    if let some type ← parseOptionalUnregisteredSingletonType name true then
      return type
  if let some type ← parseOptionalUnregisteredType "llvm.target" true then
    return type
  parseType errorMsg

/--
  Parse an LLVM function type `!llvm.func<...>`, or `func<...>` when `short`, if present.
  A trailing `...` parameter marks the function as variadic; the ellipsis is invalid
  in any position other than the last.
-/
partial def parseOptionalLLVMFunctionType (short := false) : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName "llvm.func" short) then return none
  parsePunctuation "<"
  let result ← parseLLVMType "llvm.func result type expected"
  let params ← parseDelimitedList .paren do
    if (← parseOptionalToken .ellipsis).isSome then
      return LLVMFuncParam.ellipsis
    return LLVMFuncParam.type (← parseLLVMType)
  parsePunctuation ">"
  if params.pop.any (· matches .ellipsis) then
    throwAtCurrentPos "'...' is only valid as the last parameter of an LLVM function type"
  let isVarArg := params.any (· matches .ellipsis)
  let paramTypes := params.filterMap fun
    | .type ty => some ty.val
    | .ellipsis => none
  let ft := FunctionType.mk paramTypes #[result.val] isVarArg
  return some ⟨.llvmFunctionType ft, by simp⟩

/--
  Parse ClangIR's function type, if present.
  Its syntax is `!cir.func<(inputs) -> result>`, or `!cir.func<(inputs)>` for a function
  without results. A trailing `...` in the inputs marks a variadic function.
-/
partial def parseOptionalCirFuncType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "cir.func".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let params ← parseDelimitedList .paren do
    if (← parseOptionalToken .ellipsis).isSome then
      return LLVMFuncParam.ellipsis
    return LLVMFuncParam.type (← parseType)
  if params.pop.any (· matches .ellipsis) then
    throwAtCurrentPos "'...' is only valid as the last parameter of a cir function type"
  let isVarArg := params.any (· matches .ellipsis)
  let inputs := params.filterMap fun
    | .type ty => some ty.val
    | .ellipsis => none
  let outputs ←
    if ← parseOptionalPunctuation "->" then
      match ← parseOptionalDelimitedList .paren parseType with
      | some outputs => pure (outputs.map (·.val))
      | none => pure #[(← parseType "cir.func result type expected").val]
    else
      pure #[]
  parsePunctuation ">"
  let ft := FunctionType.mk inputs outputs isVarArg
  return some ⟨.cirFuncType (CirFuncType.mk ft), by simp⟩

/--
  Parse a `match` optional handle type `!match.optional<...>`, if present.

  The wrapped type is parsed with the general type parser rather than a fixed
  enumeration: MLIR's `!match.optional` takes any type, and it is the verifier
  that narrows it to a PDL handle. That recursion is why this sits in the
  mutual block with `parseType`, unlike the PDL handle parsers above.
-/
partial def parseOptionalMatchOptionalType : AttrParserM (Option TypeAttr) := do
  let token ← peekToken
  let .exclamationIdent := token.kind | return none
  let input := (← getThe ParserState).input
  let typeName := { token.slice with start := token.slice.start + 1 }.of input
  if typeName ≠ "match.optional".toByteArray then return none
  let _ ← consumeToken
  parsePunctuation "<"
  let inner ← parseType "expected the wrapped type of a '!match.optional'"
  parsePunctuation ">"
  return some (Match.OptionalType.mk inner)

/--
  Parse CIRCT's `seq` dialect's immutable type `!seq.immutable<T>`, if present.
  It wraps an arbitrary type, so like `!match.optional` it sits in the mutual block with
  `parseType`.
-/
partial def parseOptionalSeqImmutableType : AttrParserM (Option TypeAttr) := do
  if !(← parseOptionalTypeName "seq.immutable" false) then return none
  parsePunctuation "<"
  let inner ← parseType "expected the wrapped type of a '!seq.immutable'"
  parsePunctuation ">"
  return some (Seq.ImmutableType.mk inner)

/--
  Parse a type, if present.
-/
partial def parseOptionalType : AttrParserM (Option TypeAttr) := do
  if let some integerType ← parseOptionalIntegerType then
    return some integerType
  if let some indexType ← parseOptionalIndexType then
    return some indexType
  if let some floatType ← parseOptionalFloatType then
    return some floatType
  if let some vectorType ← parseOptionalVectorType then
    return some vectorType
  if let some tensorType ← parseOptionalTensorType then
    return some tensorType
  if let some byteType ← parseOptionalByteType then
    return some byteType
  if let some registerType ← parseOptionalRegisterType then
    return some registerType
  if let some modArithType ← parseOptionalModArithType then
    return some modArithType
  if let some feltType ← parseOptionalFeltType then
    return some feltType
  if let some cirIntType ← parseOptionalCirIntType then
    return some cirIntType
  if let some cirBoolType ← parseOptionalCirBoolType then
    return some cirBoolType
  if let some cirFuncType ← parseOptionalCirFuncType then
    return some cirFuncType
  if let some llvmVoidType := ← parseOptionalLLVMVoidType then
    return some llvmVoidType
  if let some llvmPointerType := ← parseOptionalLLVMPointerType then
    return some llvmPointerType
  if let some llvmArrayType := ← parseOptionalLLVMArrayType then
    return some llvmArrayType
  if let some llvmStructType ← parseOptionalLLVMStructType then
    return some llvmStructType
  if let some llvmFunctionType ← parseOptionalLLVMFunctionType then
    return some llvmFunctionType
  for name in llvmParameterlessTypes do
    if let some llvmParameterlessType ← parseOptionalUnregisteredSingletonType name then
      return some llvmParameterlessType
  if let some llvmTargetType ← parseOptionalUnregisteredType "llvm.target" then
    return some llvmTargetType
  if let some cudaTilePointerType := ← parseOptionalCudaTilePointerType then
    return some cudaTilePointerType
  if let some ioAddressType := ← parseOptionalIoAddressType then
    return some ioAddressType
  if let some hwModuleType ← parseOptionalHWModuleType then
    return some hwModuleType
  if let some seqClockType ← parseOptionalSeqClockType then
    return some seqClockType
  if let some seqFirMemType ← parseOptionalSeqFirMemType then
    return some seqFirMemType
  if let some smtSortType ← parseOptionalSMTSortType then
    return some smtSortType
  if let some pdlRangeType ← parseOptionalPDLRangeType then
    return some pdlRangeType
  if let some pdlAttributeType ← parseOptionalPDLAttributeType then
    return some pdlAttributeType
  if let some pdlOperationType ← parseOptionalPDLOperationType then
    return some pdlOperationType
  if let some pdlValueType ← parseOptionalPDLValueType then
    return some pdlValueType
  if let some pdlTypeType ← parseOptionalPDLTypeType then
    return some pdlTypeType
  if let some matchOptionalType ← parseOptionalMatchOptionalType then
    return some matchOptionalType
  if let some seqImmutableType ← parseOptionalSeqImmutableType then
    return some seqImmutableType
  if let some dialectType ← parseOptionalDialectType then
    return some dialectType
  else if let some functionType := ← parseOptionalFunctionType then
    return some functionType
  else
    return none

/--
  Parse a type, throwing an error if it is not present.
-/
partial def parseType (errorMsg : String := "type expected") : AttrParserM TypeAttr := do
  match ← parseOptionalType with
  | some ty => return ty
  | none => throwAtCurrentPos errorMsg

/--
  Parse a dense elements attribute, if present.
  Its syntax is `dense<value> : type`, e.g. `dense<0> : tensor<4xi8>`
  or `dense<[32, 64]> : vector<2xi64>`.
  Both the value body and the type are stored as raw strings pending full
  tensor/vector type support.
-/
partial def parseOptionalDenseElementsAttr : AttrParserM (Option DenseElementsAttr) := do
  if !(← parseOptionalKeyword "dense".toByteArray) then
    return none
  parsePunctuation "<"
  let value ← parseUnregisteredAttrBody
  parsePunctuation ">"
  parsePunctuation ":"
  -- tensor<4xi8> and vector<2xi64> are unregistered types: capture them as a balanced string
  -- using the same scheme as parseOptionalDialectAttr's fallback case.
  let typeStartPos ← getPos
  if !(← parseOptionalKeyword "tensor".toByteArray) then
    parseKeyword "vector".toByteArray
      "'tensor' or 'vector' type expected in dense elements attribute"
  parsePunctuation "<"
  let _ ← parseUnregisteredAttrBody
  let typeEndPos := (← peekToken).slice.stop
  parsePunctuation ">"
  let typeStr := (Slice.mk typeStartPos typeEndPos).of (← getThe ParserState).input
  return some (DenseElementsAttr.mk value (String.fromUTF8! typeStr))

/--
  Parse an entry in an attribute dictionary, which has the form `name = value`
  or the shorthand `name` (equivalent to `name = unit`).
-/
partial def parseAttributeDictionaryEntry : AttrParserM (ByteArray × Attribute) := do
  let name ← parseIdentifierOrStringLiteral
  if ← parseOptionalPunctuation "=" then
    let value ← parseAttribute
    return (name, value)
  else
    return (name, UnitAttr.mk)

/--
  Parse an attribute dictionary, if present.
-/
partial def parseOptionalAttributeDictionary :
    AttrParserM (Option (Array (ByteArray × Attribute))) := do
  parseOptionalDelimitedList .braces parseAttributeDictionaryEntry

/--
  Parse an attribute dictionary, throwing an error if it is not present.
-/
partial def parseAttributeDictionary (errorMsg : String := "attribute dictionary expected") :
    AttrParserM (Array (ByteArray × Attribute)) := do
  match ← parseOptionalAttributeDictionary with
  | some dict => return dict
  | none => throwAtCurrentPos errorMsg

/--
  Parse an array attribute, if present.
  Its syntax is a bracket-enclosed comma-separated list of attributes, e.g., `[1 : i32, "foo"]`.
-/
partial def parseOptionalArrayAttr : AttrParserM (Option ArrayAttr) := do
  let some elems ← parseOptionalDelimitedList .square parseAttribute
    | return none
  return some (ArrayAttr.mk elems)

/--
  Parse a dictionary attribute, if present.
  A dictionary attribute has the form `{key = value, key2 = value2, ...}`.
-/
partial def parseOptionalDictionaryAttr : AttrParserM (Option DictionaryAttr) := do
  let some entries ← parseOptionalDelimitedList .braces parseAttributeDictionaryEntry
    | return none
  return some (DictionaryAttr.fromArray entries)

/--
  Parse the optional trailing `: type` of an unregistered dialect attribute.
  MLIR lets any dialect attribute carry one, e.g. `#foo.bar<baz> : i32`. Nothing else can
  follow a dialect attribute with a `:`, so the token is unambiguous.
-/
partial def parseOptionalUnregisteredAttrType (attr : Attribute) : AttrParserM Attribute := do
  let .unregisteredAttr ⟨value, false, none⟩ := attr | return attr
  if ← parseOptionalPunctuation ":" then
    return (UnregisteredAttr.mk value false (some (← parseType).val) : Attribute)
  return attr

/--
  Parse an attribute, if present.
-/
partial def parseOptionalAttribute : AttrParserM (Option Attribute) := do
  if let some feltConstAttr ← parseOptionalFeltConstAttr then
    return some feltConstAttr
  if let some cirIntAttr ← parseOptionalCirIntAttr then
    return some cirIntAttr
  if let some cirBoolAttr ← parseOptionalCirBoolAttr then
    return some cirBoolAttr
  if let some affineMapAttr ← parseOptionalAffineMapAttr then
    return some affineMapAttr
  if let some dialectAttr ← parseOptionalDialectAttr then
    return some (← parseOptionalUnregisteredAttrType dialectAttr)
  else if let some locationAttr ← parseOptionalLocationAttr then
    return some locationAttr
  else if let some type ← parseOptionalType then
    return some type.val
  else if let some numericAttr ← parseOptionalNumericAttr then
    return some numericAttr
  else if let some stringAttr ← parseOptionalStringAttr then
    return some stringAttr
  else if let some denseArrayAttr ← parseOptionalDenseArrayAttr then
    return some denseArrayAttr
  else if let some denseElementsAttr ← parseOptionalDenseElementsAttr then
    return some denseElementsAttr
  else if let some unitAttr ← parseOptionalUnitAttr then
    return some unitAttr
  else if let some arrayAttr ← parseOptionalArrayAttr then
    return some arrayAttr
  else if let some dictAttr ← parseOptionalDictionaryAttr then
    return some dictAttr
  else if let some symRefAttr ← parseOptionalSymbolRefAttr then
    return some symRefAttr
  else
    return none

/--
  Parse an attribute, throwing an error if it is not present.
-/
partial def parseAttribute (errorMsg : String := "attribute expected") :
    AttrParserM Attribute := do
  match ← parseOptionalAttribute with
  | some attr => return attr
  | none => throwAtCurrentPos errorMsg

end

end Veir.AttrParser
