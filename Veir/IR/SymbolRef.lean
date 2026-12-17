module

public import Veir.IR.Attribute
import Veir.Parser.Parser

open Veir.Parser

namespace Veir

/--
  The decoded bytes of `ref`, without the leading `@`, as stored in `sym_name`.
  Return `none` unless the `@` is followed by exactly one identifier or string literal.
-/
public def FlatSymbolRefAttr.getName? (ref : FlatSymbolRefAttr) : Option ByteArray := do
  let name ← ref.value.dropPrefix? "@"
  let state ← (ParserState.fromInput name.toString.toUTF8).toOption
  -- The lexer skips leading whitespace and comments. The name must span the whole input.
  guard (state.pos.byteOffset == 0 && state.lexer.isEof)
  let parse : EStateM ParserError ParserState (Option ByteArray) :=
    parseOptionalIdentifierOrStringLiteral
  match parse.run state with
  | .ok name _ => name
  | .error _ _ => none

end Veir
