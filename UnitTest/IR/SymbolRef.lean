import Veir.IR.SymbolRef

open Veir

/-- Construct the reference directly so we can test malformed input. -/
private def name? (s : String) : Option ByteArray := (FlatSymbolRefAttr.mk s).getName?

-- An opening quote cannot also close an empty name.
#guard name? r#"@""# = none
#guard name? r#"@"""# = some ByteArray.empty
#guard name? r#"@"unterminated"# = none
#guard name? r#"@"a"b""# = none
#guard name? "@\"a\nb\"" = none
#guard name? r#"@"a\xb""# = none
#guard name? r#"@"a\"b\n\t""# = some "a\"b\n\t".toUTF8
#guard name? r#"@"\FF""# = some ⟨#[0xff]⟩

-- A flat reference must contain exactly one identifier or string literal after the `@`.
#guard name? "foo" = none
#guard name? "@" = none
#guard name? "@1" = none
#guard name? "@ foo" = none
#guard name? "@// comment\nfoo" = none
#guard name? "@foo " = none
#guard name? "@foo// comment" = none
#guard name? "@foo::@bar" = none
#guard name? "@a b" = none
#guard name? "@_x1.$" = some "_x1.$".toUTF8
