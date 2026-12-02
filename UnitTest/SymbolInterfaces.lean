import Veir.Interfaces.SymbolInterfaces
import Veir.Input
import UnitTest.Helpers

open Veir
open Veir.Input

/-! ## Symbols -/

/-- The name of the symbol defined by the operation in `s`. -/
private def parseSymName? (s : String) : Option String := do
  let parsed ← (parseSourceStringWithBounds s.toUTF8 (verifyAfterParse := false)).toOption
  let symbol ← SymbolOp.of? parsed.op parsed.ctx.raw parsed.opIn
  String.fromUTF8? symbol.getSymName.value

-- Functions are symbols, and so are operations such as globals that are not functions.

#guard parseSymName? r#""func.func"() <{function_type = () -> (), sym_name = "f"}> ({
}) : () -> ()"# = some "f"
#guard parseSymName? r#""llvm.mlir.global"() <{global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "x"}> ({
}) : () -> ()"# = some "x"

-- `pdl.pattern` and `builtin.module` are optional symbols: as in MLIR, they are only symbols
-- when they have a name.

#guard parseSymName? r#""pdl.pattern"() <{benefit = 1 : i16, sym_name = "p"}> ({
}) : () -> ()"# = some "p"
#guard parseSymName? r#""pdl.pattern"() <{benefit = 1 : i16}> ({
}) : () -> ()"# = none

#guard parseSymName? r#""builtin.module"() <{sym_name = "m"}> ({
}) : () -> ()"# = some "m"
#guard parseSymName? r#""builtin.module"() ({
}) : () -> ()"# = none

-- An operation which is not a symbol.

#guard parseSymName? r#"%0 = "arith.constant"() <{value = 0 : i32}> : () -> i32"# = none

/-! ## Symbol Tables -/

/--
A module with a function `caller` calling a function `callee`, and a comdat, which is a nested
symbol table with a selector.
-/
private def parsedResult := parseSourceStringWithBounds r#""builtin.module"() ({
  "func.func"() <{function_type = () -> (), sym_name = "caller"}> ({
    "func.call"() <{callee = @callee}> : () -> ()
    "func.return"() : () -> ()
  }) : () -> ()
  "func.func"() <{function_type = () -> (), sym_name = "callee"}> ({
    "func.return"() : () -> ()
  }) : () -> ()
  "llvm.comdat"() <{sym_name = "comdat"}> ({
    "llvm.comdat_selector"() <{comdat = 0 : i64, sym_name = "selector"}> : () -> ()
  }) : () -> ()
}) : () -> ()"#.toUTF8

private def parsed := parsedResult.toOption.get (by native_decide)
private def ctx := parsed.ctx.raw
private theorem ctxFields : ctx.FieldsInBounds := parsed.ctx.wellFormed.inBounds

private def moduleOp : {op : OperationPtr // op.InBounds ctx} := ⟨parsed.op, parsed.opIn⟩
private def caller := (moduleOp.val.body parsed.ctx moduleOp.property).get (by native_decide)
private def callOp := (caller.val.body parsed.ctx caller.property).get (by native_decide)
private def callee := (caller.val.next parsed.ctx caller.property).get (by native_decide)
private def comdat := (callee.val.next parsed.ctx callee.property).get (by native_decide)
private def selector := (comdat.val.body parsed.ctx comdat.property).get (by native_decide)

private def lookup (table : {op : OperationPtr // op.InBounds ctx}) (name : String)
    (htable : table.val.isSymbolTable ctx table.property := by native_decide) : Option OperationPtr :=
  (table.val.lookupSymbolIn ctx ⟨name.toUTF8⟩ table.property ctxFields htable).map (·.val)

private def nearest (op : {op : OperationPtr // op.InBounds ctx}) : Option OperationPtr :=
  (op.val.getNearestSymbolTable? ctx op.property ctxFields).map (·.1)

private def lookupNearest (op : {op : OperationPtr // op.InBounds ctx}) (name : String) :
    Option OperationPtr :=
  (op.val.lookupNearestSymbolFrom? ctx ⟨name.toUTF8⟩ op.property ctxFields).map (·.val)

-- Modules and comdats are symbol tables, and functions are not.

#guard moduleOp.val.isSymbolTable ctx moduleOp.property
#guard comdat.val.isSymbolTable ctx comdat.property
#guard !caller.val.isSymbolTable ctx caller.property

-- A symbol table defines the symbols directly in its body, but not those of nested tables.

#guard lookup moduleOp "callee" = some callee.val
-- TODO: Implement lookup for nested references (`@comdat::@selector`)
#guard lookup moduleOp "selector" = none
#guard lookup comdat "selector" = some selector.val
#guard lookup moduleOp "unknown" = none

-- An operation is its own nearest symbol table if it is one.

#guard nearest callOp = some moduleOp.val
#guard nearest selector = some comdat.val
#guard nearest comdat = some comdat.val

-- Lookup uses the nearest symbol table only, so `callee` is not visible from the comdat.

#guard lookupNearest callOp "callee" = some callee.val
#guard lookupNearest selector "callee" = none
