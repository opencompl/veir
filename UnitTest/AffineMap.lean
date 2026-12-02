import Veir.IR.AffineMap
import UnitTest.AttrParser

/-!
  Unit tests for `Veir/IR/AffineMap.lean`: semantics, simplification, printing,
  and the API used by operation definitions.
-/

open Veir
open Veir.Parser
open Veir.AttrParser

/-! ## Integer semantics of the division operators (rounding as in MLIR) -/

#assert AffineExpr.floorDivInt 7 2 == 3
#assert AffineExpr.floorDivInt (-7) 2 == -4
#assert AffineExpr.ceilDivInt 7 2 == 4
#assert AffineExpr.ceilDivInt (-7) 2 == -3
#assert AffineExpr.modInt (-7) 2 == 1
#assert AffineExpr.modInt 7 2 == 1

/-! ## Evaluation -/

#assert (AffineMap.identity 3).eval #[4, 5, 6] #[] == some #[4, 5, 6]
#assert (AffineMap.permutation #[1, 0]).eval #[4, 5] #[] == some #[5, 4]
-- `(d0, d1)[s0] -> (d0 * 2 + s0, d1 floordiv 2, d1 mod 3, d1 ceildiv 4)`
#assert ({ numDims := 2, numSymbols := 1,
           results := #[.add (.mul (.dim 0) (.const 2)) (.sym 0),
                        .floorDiv (.dim 1) (.const 2), .mod (.dim 1) (.const 3),
                        .ceilDiv (.dim 1) (.const 4)] } : AffineMap).eval #[3, -7] #[10]
  == some #[16, -4, 2, -1]
-- Out-of-range binders and zero divisors have no value.
#assert (AffineMap.identity 2).eval #[1] #[] == none
#assert (AffineExpr.floorDiv (.dim 0) (.const 0)).eval #[1] #[] == none
-- As in the MLIR LangRef, divisors must be positive: a negative divisor has no value.
#assert (AffineExpr.floorDiv (.dim 0) (.const (-2))).eval #[3] #[] == none
#assert (AffineExpr.mod (.dim 0) (.sym 0)).eval #[3] #[-2] == none
#assert (AffineExpr.ceilDiv (.dim 0) (.sym 0)).eval #[3] #[2] == some 2
-- Index evaluation rejects negative results.
#assert (AffineMap.ofDimPositions 3 #[0, 2]).evalIndices #[1, 2, 3] #[] == some #[1, 3]
#assert ({ numDims := 1, results := #[.mul (.dim 0) (.const (-1))] } : AffineMap).evalIndices
  #[1] #[] == none

/-! ## Simplification and printing -/

#assert (AffineExpr.add (.const 3) (.dim 0)).simplify == .add (.dim 0) (.const 3)
#assert (AffineExpr.add (.add (.dim 0) (.const 1)) (.const (-1))).simplify == .dim 0
#assert (AffineExpr.mul (.dim 0) (.const 0)).simplify == .const 0
#assert (AffineExpr.mod (.dim 0) (.const 1)).simplify == .const 0
#assert (AffineExpr.floorDiv (.const 7) (.const (-2))).simplify == .const (-4)
#assert toString (AffineExpr.add (.dim 0) (.mul (.dim 1) (.const (-3)))) == "d0 - d1 * 3"
#assert toString (AffineMap.empty 2 1) == "(d0, d1)[s0] -> ()"
-- As in MLIR, constants are not folded when the result would overflow `int64_t`.
#assert (AffineExpr.add (.const (2 ^ 63 - 1)) (.const 1)).simplify
  == .add (.const (2 ^ 63 - 1)) (.const 1)
#assert (AffineExpr.mul (.const (2 ^ 62)) (.const 2)).simplify == .mul (.const (2 ^ 62)) (.const 2)
-- The parser can keep the expressions as written.
#assert ((do
    let parser ← ParserState.fromInput "(i,j) -> (i * (j - j))".toByteArray
    (parseAffineMapBody (simplify := false)).run' {} parser) : Except _ AffineMap)
  == .ok { numDims := 2, results := #[.mul (.dim 0) (.add (.dim 1) (.mul (.dim 1) (.const (-1))))] }

/-! ## Construction-time simplification matches `mlir-opt`

  Each pair is (input, output printed by `mlir-opt --mlir-print-op-generic`,
  LLVM 24.0.0git). MLIR only applies local rewrites when building expressions:
  it does not flatten sums or collect coefficients, so e.g. `d0 + d1 - d0` is
  printed unchanged.
-/

/-- Inputs and the maps `mlir-opt` prints for them. -/
def mlirOptOracle : List (String × String) := [
  ("(i,j) -> (i * (j - j), i floordiv (j - j + 1))", "(d0, d1) -> (0, d0)"),
  ("(d0) -> ((d0 + 1) + d0)", "(d0) -> (d0 * 2 + 1)"),
  ("(d0, d1) -> (d1 + d0)", "(d0, d1) -> (d0 + d1)"),
  ("(d0, d1) -> (d0 + d1 - d0)", "(d0, d1) -> (d0 + d1 - d0)"),
  ("(d0)[s0] -> (s0 + d0)", "(d0)[s0] -> (d0 + s0)"),
  ("(d0)[s0] -> (s0 + 2 + d0 + 3)", "(d0)[s0] -> (d0 + s0 + 2 + 3)"),
  ("(d0, d1) -> (2 * (d0 + d1))", "(d0, d1) -> ((d0 + d1) * 2)"),
  ("(d0, d1) -> (d0 * 2 + d1 * 3 + d0 * 4)", "(d0, d1) -> (d0 * 2 + d1 * 3 + d0 * 4)"),
  ("(d0) -> (d0 - d0)", "(d0) -> (0)"),
  ("(d0) -> ((d0 * 4) floordiv 2)", "(d0) -> (d0 * 2)"),
  ("(d0) -> ((d0 * 4) mod 2)", "(d0) -> (0)"),
  ("(d0) -> ((d0 * 4 + 6) floordiv 2)", "(d0) -> (d0 * 2 + 3)"),
  ("(d0) -> ((d0 floordiv 2) floordiv 3)", "(d0) -> ((d0 floordiv 2) floordiv 3)"),
  ("(d0) -> ((d0 mod 4) mod 2)", "(d0) -> (d0 mod 2)"),
  ("(d0) -> ((d0 * 6) ceildiv 3)", "(d0) -> (d0 * 2)"),
  ("(d0, d1) -> (d1 * 2 + d0)", "(d0, d1) -> (d1 * 2 + d0)"),
  ("(d0) -> (-(d0 + 1))", "(d0) -> (-(d0 + 1))"),
  ("(d0) -> (3 - d0)", "(d0) -> (-d0 + 3)"),
  ("(d0, d1) -> ((d0 + d1) * 3)", "(d0, d1) -> ((d0 + d1) * 3)"),
  ("(d0) -> (d0 mod 2 + d0 floordiv 2 * 2)", "(d0) -> (d0 mod 2 + (d0 floordiv 2) * 2)"),
  ("(d0, d1)[s0] -> (d1 + s0 + d0 + 1)", "(d0, d1)[s0] -> (d1 + s0 + d0 + 1)"),
  ("(d0) -> (d0 floordiv 2 + d0)", "(d0) -> (d0 floordiv 2 + d0)"),
  ("(d0) -> ((d0 + 2) mod 2)", "(d0) -> (d0 mod 2)"),
  ("(d0) -> ((d0 * 2 + 1) mod 2)", "(d0) -> (1)"),
  ("(d0) -> (d0 mod 2 + d0 mod 2)", "(d0) -> ((d0 mod 2) * 2)"),
  ("(d0, d1) -> ((d0 floordiv 2) * 2 + d1)", "(d0, d1) -> ((d0 floordiv 2) * 2 + d1)"),
  ("(d0) -> (-d0 + 5)", "(d0) -> (-d0 + 5)"),
  ("(d0, d1) -> (d0 - d1 * 2)", "(d0, d1) -> (d0 - d1 * 2)"),
  ("(d0) -> ((d0 floordiv 4) * 4 + d0 mod 4)", "(d0) -> ((d0 floordiv 4) * 4 + d0 mod 4)"),
  ("(d0) -> ((d0 + 3) floordiv 2 + 1)", "(d0) -> ((d0 + 3) floordiv 2 + 1)"),
  ("(d0) -> (5 * (d0 * 2))", "(d0) -> (d0 * 10)"),
  ("(d0) -> (d0 - (d0 floordiv 4) * 4)", "(d0) -> (d0 mod 4)"),
  ("(d0, d1) -> (d1 + d0 - (d0 floordiv 8) * 8)", "(d0, d1) -> (d0 + d1 - (d0 floordiv 8) * 8)"),
  ("(d0)[s0, s1] -> (s1 + s0 + d0)", "(d0)[s0, s1] -> (d0 + s0 + s1)"),
  ("(d0)[s0, s1] -> (s1 + s0)", "(d0)[s0, s1] -> (s0 + s1)"),
  ("(d0, d1) -> (d0 + d1 + d0)", "(d0, d1) -> (d0 + d1 + d0)"),
  ("(d0) -> (d0 * 3 - d0 * 3)", "(d0) -> (0)"),
  ("(d0) -> (d0 + 2 - 2)", "(d0) -> (d0)"),
  ("(d0) -> (-(-d0))", "(d0) -> (d0)"),
  ("(d0) -> (-(d0 * 2))", "(d0) -> (d0 * -2)"),
  ("(d0) -> ((d0 * -4) floordiv 2)", "(d0) -> (d0 * -2)"),
  ("(d0) -> ((-7) floordiv 2, (-7) ceildiv 2, (-7) mod 2)", "(d0) -> (-4, -3, 1)"),
  ("(d0) -> (d0 ceildiv 1, d0 floordiv 1, d0 mod 1)", "(d0) -> (d0, d0, 0)"),
  ("(d0) -> ((d0 * 8 + 4) ceildiv 4)", "(d0) -> ((d0 * 8 + 4) ceildiv 4)"),
  ("(d0) -> ((d0 * 8 + d0 * 4) mod 4)", "(d0) -> (0)"),
  ("(d0, d1) -> ((d0 * 4 + d1) floordiv 4)", "(d0, d1) -> (d0 + d1 floordiv 4)"),
  ("(d0, d1) -> ((d0 * 4 + d1) mod 4)", "(d0, d1) -> (d1 mod 4)"),
  ("(d0, d1) -> ((d1 + d0 * 4) mod 2)", "(d0, d1) -> (d1 mod 2)"),
  ("(d0) -> ((d0 mod 6) mod 3)", "(d0) -> (d0 mod 3)"),
  ("(d0) -> ((d0 mod 4) mod 3)", "(d0) -> ((d0 mod 4) mod 3)"),
  ("(d0, d1) -> (d1 * 2 * 3 + d0)", "(d0, d1) -> (d1 * 6 + d0)"),
  ("(d0)[s0] -> (d0 * 2 + s0 + 1 + d0)", "(d0)[s0] -> (d0 * 2 + s0 + d0 + 1)"),
  ("(d0) -> (3 + d0 * 0)", "(d0) -> (3)"),
  ("(d0, d1, d2) -> (d2 + d1 + d0)", "(d0, d1, d2) -> (d1 + d2 + d0)"),
  ("(d0) -> ((d0 + 1) * 2)", "(d0) -> ((d0 + 1) * 2)"),
  ("(d0) -> (d0 - 1 - 1)", "(d0) -> (d0 - 2)"),
  ("(d0)[s0] -> (s0 * 4 + d0 * 2)", "(d0)[s0] -> (d0 * 2 + s0 * 4)"),
  ("(d0) -> (-(d0 floordiv 2))", "(d0) -> (-(d0 floordiv 2))")]

/-- The oracle cases whose printed output differs from `mlir-opt`'s. -/
def oracleMismatches : List String :=
  mlirOptOracle.filterMap fun (input, expected) =>
    match testAttr s!"affine_map<{input}>" with
    | .ok attr => if attr.toString == s!"affine_map<{expected}>" then none else some input
    | .error _ => some input

#assert oracleMismatches.isEmpty
-- MLIR rejects a dimension as divisor; so do we.
#assert expectErrorAttr "affine_map<(d0) -> (d0 floordiv d0)>"
  "non-affine expression 'd0 floordiv d0': right operand of floordiv has to be either a constant or symbolic"
  (some 23)

/-! ## Full simplification matches `mlir-opt --affine-simplify-structures`

  Each pair is (input, output printed by `mlir-opt --affine-simplify-structures`,
  LLVM 24.0.0git), which calls `mlir::simplifyAffineMap`. Unlike the parser,
  `simplifyFull` flattens sums and collects coefficients.
-/

/-- Inputs and the maps `mlir-opt --affine-simplify-structures` prints for them. -/
def mlirOptFullOracle : List (String × String) := [
  ("(d0, d1) -> (d0 + d1 - d0)", "(d0, d1) -> (d1)"),
  ("(d0, d1) -> (d0 * 2 + d1 * 3 + d0 * 4)", "(d0, d1) -> (d0 * 6 + d1 * 3)"),
  ("(d0) -> ((d0 floordiv 4) * 4 + d0 mod 4)", "(d0) -> (d0)"),
  ("(d0, d1) -> (2 * (d0 + d1))", "(d0, d1) -> (d0 * 2 + d1 * 2)"),
  ("(d0, d1) -> (d1 * 2 + d0)", "(d0, d1) -> (d0 + d1 * 2)"),
  ("(d0) -> (d0 mod 2 + d0 mod 2)", "(d0) -> (d0 * 2 - (d0 floordiv 2) * 4)"),
  ("(d0) -> ((d0 + 1) * 2)", "(d0) -> (d0 * 2 + 2)"),
  ("(d0, d1)[s0] -> (d1 + s0 + d0 + 1)", "(d0, d1)[s0] -> (d0 + d1 + s0 + 1)"),
  ("(d0)[s0] -> (s0 + 2 + d0 + 3)", "(d0)[s0] -> (d0 + s0 + 5)"),
  ("(d0) -> ((d0 * 8 + 4) ceildiv 4)", "(d0) -> (d0 * 2 + 1)"),
  ("(d0) -> ((d0 * 6 + 3) floordiv 6)", "(d0) -> (d0)"),
  ("(d0) -> (d0 floordiv 2 + d0 floordiv 2)", "(d0) -> ((d0 floordiv 2) * 2)"),
  ("(d0, d1) -> ((d0 + d1) mod 4 + d1)", "(d0, d1) -> (d0 + d1 * 2 - ((d0 + d1) floordiv 4) * 4)"),
  ("(d0, d1, d2) -> (d2 + d1 + d0)", "(d0, d1, d2) -> (d0 + d1 + d2)"),
  ("(d0) -> (d0 mod 4 - d0)", "(d0) -> ((d0 floordiv 4) * -4)"),
  ("(d0) -> ((d0 * 2) mod 4)", "(d0) -> (d0 * 2 - (d0 floordiv 2) * 4)"),
  ("(d0) -> ((d0 * 4 + 2) floordiv 2)", "(d0) -> (d0 * 2 + 1)"),
  ("(d0, d1) -> ((d0 floordiv 2) * 2 + d1)", "(d0, d1) -> (d1 + (d0 floordiv 2) * 2)"),
  ("(d0) -> (-(d0 + 1))", "(d0) -> (-d0 - 1)"),
  ("(d0) -> ((d0 + 3) floordiv 2 + 1)", "(d0) -> ((d0 + 3) floordiv 2 + 1)"),
  ("(d0, d1) -> (d0 floordiv 3 + d1 floordiv 3 + d0 floordiv 3)",
    "(d0, d1) -> ((d0 floordiv 3) * 2 + d1 floordiv 3)"),
  ("(d0)[s0] -> (s0 * 4 + d0 * 2 - s0 * 4)", "(d0)[s0] -> (d0 * 2)"),
  ("(d0) -> (d0 ceildiv 4 - d0 floordiv 4)", "(d0) -> (d0 ceildiv 4 - d0 floordiv 4)"),
  ("(d0, d1) -> ((d0 * 3 + d1 * 6) floordiv 3)", "(d0, d1) -> (d0 + d1 * 2)"),
  ("(d0) -> (d0 mod 3 + (d0 floordiv 3) * 3 - d0)", "(d0) -> (0)")]

/-- The full-simplification oracle cases whose output differs from `mlir-opt`'s. -/
def fullOracleMismatches : List String :=
  mlirOptFullOracle.filterMap fun (input, expected) =>
    match testAttr s!"affine_map<{input}>" with
    | .ok (.affineMapAttr attr) =>
      if toString attr.map.simplifyFull == expected then none else some input
    | _ => some input

#assert fullOracleMismatches.isEmpty
-- A semi-affine product that does not simplify is given back unchanged.
#assert AffineExpr.simplifyFull 1 1 (.mul (.dim 0) (.sym 0)) == .mul (.dim 0) (.sym 0)

/-! ## Semi-affine maps match `mlir-opt`

  Each triple is (input, output of `mlir-opt --mlir-print-op-generic`, output of
  `mlir-opt --affine-simplify-structures`), LLVM 24.0.0git.
-/

/-- Semi-affine inputs, the maps `mlir-opt` parses them to, and their full simplification. -/
def mlirOptSemiOracle : List (String × String × String) := [
  ("(d0)[s0] -> (d0 * s0)", "(d0)[s0] -> (d0 * s0)", "(d0)[s0] -> (d0 * s0)"),
  ("(d0)[s0] -> (s0 * d0)", "(d0)[s0] -> (d0 * s0)", "(d0)[s0] -> (d0 * s0)"),
  ("(d0)[s0] -> (d0 floordiv s0, d0 ceildiv s0, d0 mod s0)",
    "(d0)[s0] -> (d0 floordiv s0, d0 ceildiv s0, d0 mod s0)",
    "(d0)[s0] -> (d0 floordiv s0, d0 ceildiv s0, d0 mod s0)"),
  ("(d0)[s0, s1] -> (d0 * (s0 + s1))", "(d0)[s0, s1] -> (d0 * (s0 + s1))",
    "(d0)[s0, s1] -> (d0 * (s0 + s1))"),
  ("(d0)[s0] -> ((d0 * s0) floordiv s0)", "(d0)[s0] -> ((d0 * s0) floordiv s0)",
    "(d0)[s0] -> (d0)"),
  ("(d0)[s0] -> ((d0 * s0) mod s0)", "(d0)[s0] -> ((d0 * s0) mod s0)", "(d0)[s0] -> (0)"),
  ("(d0)[s0] -> (s0 floordiv s0, d0 * s0 * 2, (d0 + 1) * s0)",
    "(d0)[s0] -> (1, (d0 * s0) * 2, (d0 + 1) * s0)",
    "(d0)[s0] -> (1, (d0 * s0) * 2, (d0 + 1) * s0)"),
  ("(d0)[s0] -> (-(d0 * s0), d0 - d0 * s0, d0 * s0 - d0 * s0)",
    "(d0)[s0] -> (-(d0 * s0), d0 - d0 * s0, 0)",
    "(d0)[s0] -> (-(d0 * s0), d0 - d0 * s0, 0)"),
  ("(d0, d1)[s0, s1] -> (d1 * s1 + d0 * s0 + s1 + d0)",
    "(d0, d1)[s0, s1] -> (d1 * s1 + d0 * s0 + s1 + d0)",
    "(d0, d1)[s0, s1] -> (d0 + d0 * s0 + d1 * s1 + s1)"),
  ("(d0)[s0] -> ((d0 * s0 + s0) floordiv s0, (d0 * s0 + s0) ceildiv s0)",
    "(d0)[s0] -> ((d0 * s0 + s0) floordiv s0, (d0 * s0 + s0) ceildiv s0)",
    "(d0)[s0] -> (d0 + 1, d0 + 1)"),
  ("(d0)[s0] -> (((d0 * s0) floordiv 4) floordiv s0)",
    "(d0)[s0] -> (((d0 * s0) floordiv 4) floordiv s0)", "(d0)[s0] -> (d0 floordiv 4)"),
  ("(d0)[s0, s1] -> ((d0 * s0 * s1) floordiv s1, (d0 * s1) mod (s0 * s1))",
    "(d0)[s0, s1] -> (((d0 * s0) * s1) floordiv s1, (d0 * s1) mod (s0 * s1))",
    "(d0)[s0, s1] -> (d0 * s0, (d0 * s1) mod (s0 * s1))"),
  ("(d0)[s0] -> (d0 * s0 + d0 * s0, (d0 floordiv s0) * s0 + d0 mod s0)",
    "(d0)[s0] -> ((d0 * s0) * 2, (d0 floordiv s0) * s0 + d0 mod s0)",
    "(d0)[s0] -> ((d0 * s0) * 2, (d0 floordiv s0) * s0 + d0 mod s0)"),
  ("(d0)[s0] -> ((s0 - s0 mod 4) mod 4, d0 mod s0 + 3, s0 * 3 + d0 floordiv 2)",
    "(d0)[s0] -> ((s0 - s0 mod 4) mod 4, d0 mod s0 + 3, d0 floordiv 2 + s0 * 3)",
    "(d0)[s0] -> (0, d0 mod s0 + 3, d0 floordiv 2 + s0 * 3)"),
  ("(d0, d1)[s0] -> (d0 * s0 + d1 + d0 floordiv 2 + s0 + 1)",
    "(d0, d1)[s0] -> (d0 * s0 + d1 + d0 floordiv 2 + s0 + 1)",
    "(d0, d1)[s0] -> (d0 floordiv 2 + d0 * s0 + s0 + d1 + 1)")]

/-- The semi-affine oracle cases where parsing or full simplification differs from `mlir-opt`. -/
def semiOracleMismatches : List String :=
  mlirOptSemiOracle.filterMap fun (input, parsed, full) =>
    match testAttr s!"affine_map<{input}>" with
    | .ok (.affineMapAttr attr) =>
      if toString attr.map == parsed && toString attr.map.simplifyFull == full then none
      else some input
    | _ => some input

#assert semiOracleMismatches.isEmpty

/-! ### Divergence from MLIR: an unsound upstream rewrite

  MLIR's `simplifySemiAffine` treats a sum of `floordiv`s of multiples of `s0` as a
  multiple of `s0`, and `mlir-opt --affine-simplify-structures` rewrites
  `((d0 * s0) floordiv 4 + (d1 * s0) floordiv 4) floordiv s0` to
  `d0 floordiv 4 + d1 floordiv 4`. This is wrong: at `s0 = 3`, `d0 = d1 = 7` the
  input is `3` and MLIR's output is `2`. `simplifyFull` is proved sound, so it keeps
  the expression unchanged instead.
-/

def mlirUnsoundInput : String :=
  "(d0, d1)[s0] -> (((s0 * d0) floordiv 4 + (s0 * d1) floordiv 4) floordiv s0)"

-- MLIR's output for `mlirUnsoundInput` (not ours).
def mlirUnsoundOutput : String := "(d0, d1)[s0] -> (d0 floordiv 4 + d1 floordiv 4)"

def parsedMap (s : String) : Option AffineMap :=
  match testAttr s!"affine_map<{s}>" with
  | .ok (.affineMapAttr attr) => some attr.map
  | _ => none

-- We keep the expression.
#assert (parsedMap mlirUnsoundInput).map (toString ·.simplifyFull)
  == some "(d0, d1)[s0] -> (((d0 * s0) floordiv 4 + (d1 * s0) floordiv 4) floordiv s0)"
-- MLIR's rewrite changes the value: 3 versus 2.
#assert (parsedMap mlirUnsoundInput).bind (·.eval #[7, 7] #[3]) == some #[3]
#assert (parsedMap mlirUnsoundOutput).bind (·.eval #[7, 7] #[3]) == some #[2]
-- The sound special case, a single nested division, is simplified as in MLIR.
#assert (parsedMap "(d0)[s0] -> (((d0 * s0) floordiv 4) floordiv s0)").map
    (toString ·.simplifyFull) == some "(d0)[s0] -> (d0 floordiv 4)"
-- Out-of-scope binders cannot be flattened and are left unchanged.
#assert AffineExpr.simplifyFull 1 0 (.add (.dim 3) (.dim 3)) == .add (.dim 3) (.dim 3)

/-! ## Queries -/

#assert (AffineMap.identity 3).isIdentity
#assert !(AffineMap.permutation #[1, 0]).isIdentity
#assert (AffineMap.minorIdentity 3 2).isMinorIdentity
#assert (AffineMap.minorIdentity 3 2) == AffineMap.ofDimPositions 3 #[1, 2]
#assert (AffineMap.permutation #[2, 0, 1]).isPermutation
#assert (AffineMap.ofDimPositions 3 #[0, 2]).isProjectedPermutation
#assert !(AffineMap.ofDimPositions 3 #[0, 0]).isProjectedPermutation
#assert !({ AffineMap.identity 1 with numSymbols := 1 }).isProjectedPermutation
#assert ({ numDims := 2, results := #[.dim 0, .const 0] } : AffineMap).isProjectedPermutation
  (allowZeroInResults := true)
#assert (AffineMap.constant #[5]).isSingleConstant
#assert (AffineMap.constant #[1, 2]).getConstantResults? == some #[1, 2]
#assert (AffineMap.ofDimPositions 3 #[0, 2]).isFunctionOfDim 2
#assert !(AffineMap.ofDimPositions 3 #[0, 2]).isFunctionOfDim 1
#assert (AffineMap.ofDimPositions 3 #[0, 2]).getDimPosition? 1 == some 2
#assert (AffineMap.identity 3).compatibleWithRank 3
#assert !(AffineMap.identity 3).compatibleWithRank 2
#assert ({ numDims := 1, numSymbols := 2, results := #[.add (.dim 0) (.sym 1)] } : AffineMap).isFunctionOfSym 1
#assert !({ numDims := 1, numSymbols := 2, results := #[.add (.dim 0) (.sym 1)] } : AffineMap).isFunctionOfSym 0
#assert (AffineExpr.add (.dim 2) (.mul (.dim 0) (.sym 3))).maxDim? == some 2
#assert (AffineExpr.add (.dim 2) (.mul (.dim 0) (.sym 3))).maxSym? == some 3
#assert (AffineExpr.const 1).maxDim? == none
#assert !({ numDims := 1, results := #[.dim 1] } : AffineMap).isWellFormed
#assert ({ numDims := 1, numSymbols := 1, results := #[.mul (.dim 0) (.sym 0)] } : AffineMap).isSemiAffine
#assert !({ numDims := 1, numSymbols := 1, results := #[.mul (.dim 0) (.sym 0)] } : AffineMap).isPureAffine

/-! ## Transformations -/

-- `((d0, d1) -> (d1, d0)) ∘ ((d0) -> (d0, d0 * 2)) = (d0) -> (d0 * 2, d0)`
#assert (AffineMap.permutation #[1, 0]).compose
    { numDims := 1, results := #[.dim 0, .mul (.dim 0) (.const 2)] }
  == some { numDims := 1, results := #[.mul (.dim 0) (.const 2), .dim 0] }
#assert (AffineMap.identity 2).compose (AffineMap.identity 3) == none
-- Substitution skips unused results; sequential evaluation does not.
#assert
  let g : AffineMap := { numDims := 0, results := #[.const 7, .floorDiv (.const 1) (.const 0)] }
  g.eval #[] #[] == none &&
    (((AffineMap.ofDimPositions 2 #[0]).compose g).bind (·.eval #[] #[])) == some #[7]
-- With symbols, the composition takes the symbols of `f` followed by those of `g`:
-- `f = (d0)[s0] -> (d0 + s0)`, `g = (d0)[s0] -> (d0 * 2 + s0)`, so at `d0 = 3`,
-- `sf = [10]`, `sg = [100]`: `g` gives `106` and `f` gives `116`.
#assert (({ numDims := 1, numSymbols := 1, results := #[.add (.dim 0) (.sym 0)] } : AffineMap).compose
    { numDims := 1, numSymbols := 1, results := #[.add (.mul (.dim 0) (.const 2)) (.sym 0)] }).bind
    (fun h => if h.numSymbols == 2 then h.eval #[3] #[10, 100] else none)
  == some #[116]
-- Substitution is simultaneous and does not simplify.
#assert (AffineExpr.add (.dim 0) (.sym 0)).substSyms #[.const 5] == .add (.dim 0) (.const 5)
#assert (AffineMap.identity 2).replaceDimsAndSymbols #[.dim 1, .const 0] #[] 2 0
  == { numDims := 2, results := #[.dim 1, .const 0] }
#assert (AffineMap.permutation #[1, 2, 0]).inversePermutation? == some (AffineMap.permutation #[2, 0, 1])
#assert ((AffineMap.permutation #[1, 2, 0]).inversePermutation?.bind
    (·.compose (AffineMap.permutation #[1, 2, 0]))).map AffineMap.isIdentity == some true
#assert (AffineMap.ofDimPositions 3 #[0, 2]).inversePermutation? == none
#assert (AffineMap.identity 3).dropResult 1 == AffineMap.ofDimPositions 3 #[0, 2]
#assert (AffineMap.identity 3).getSubMap #[2, 0] == AffineMap.ofDimPositions 3 #[2, 0]
#assert (AffineMap.identity 3).getMajorSubMap 2 == AffineMap.ofDimPositions 3 #[0, 1]
#assert (AffineMap.identity 3).getMinorSubMap 2 == AffineMap.ofDimPositions 3 #[1, 2]
#assert (AffineMap.identity 2).shiftDims 1 == AffineMap.ofDimPositions 3 #[1, 2]
#assert (AffineMap.identity 2).shiftDims 1 (offset := 1) == AffineMap.ofDimPositions 3 #[0, 2]
#assert ({ numDims := 1, numSymbols := 1, results := #[.add (.dim 0) (.sym 0)] } : AffineMap).shiftSymbols 2
  == { numDims := 1, numSymbols := 3, results := #[.add (.dim 0) (.sym 2)] }
#assert (AffineMap.ofDimPositions 3 #[0, 2]).inferShape #[4, 8, 16] == some #[4, 16]
#assert (AffineMap.constant #[0]).inferShape #[4] == none

/-! ## Verification helpers -/

/-- The error message of a failed check, or `none` if it succeeded. -/
def errorOf : Except String Unit → Option String
  | .ok () => none
  | .error e => some e

-- The `indexing_maps` of a matmul `vector.contract`: `(m, n, k) -> (m, k), (k, n), (m, n)`.
def matmulMaps : Array AffineMap :=
  #[AffineMap.ofDimPositions 3 #[0, 2], AffineMap.ofDimPositions 3 #[2, 1],
    AffineMap.ofDimPositions 3 #[0, 1]]

#assert errorOf (AffineMap.verifyIndexingMaps matmulMaps 3 #[2, 2, 2]) == none
#assert errorOf (AffineMap.verifyIndexingMaps matmulMaps 3 #[2, 2])
  == some "expected 2 indexing maps, got 3"
#assert errorOf (AffineMap.verifyIndexingMaps matmulMaps 4 #[2, 2, 2])
  == some "expected indexing map 0 to have 4 dims, got 3"
#assert errorOf (AffineMap.verifyIndexingMaps matmulMaps 3 #[2, 3, 2])
  == some "expected indexing map 1 to have 3 results, got 2"
#assert errorOf (AffineMap.verifyIndexingMaps
    #[{ numDims := 1, numSymbols := 1, results := #[.dim 0] }] 1 #[1])
  == some "expected indexing map 0 to have no symbols"
#assert errorOf (AffineMap.verifyIndexingMaps #[{ numDims := 1, results := #[.dim 3] }] 1 #[1])
  == some "expected indexing map 0 to be well formed"
-- A strided access is affine but not a projected permutation: rejected unless allowed.
#assert errorOf (AffineMap.verifyIndexingMaps
    #[{ numDims := 1, results := #[.mul (.dim 0) (.const 2)] }] 1 #[1])
  == some "expected indexing map 0 to be a projected permutation of its inputs"
#assert errorOf (AffineMap.verifyIndexingMaps
    #[{ numDims := 1, results := #[.mul (.dim 0) (.const 2)] }] 1 #[1]
    (requireProjectedPermutation := false)) == none

-- A transposing `permutation_map` from a rank-2 source to a rank-2 vector.
#assert errorOf (AffineMap.verifyPermutationMap (AffineMap.permutation #[1, 0]) 2 2) == none
-- A minor identity, reading the last dimension of a rank-3 source.
#assert errorOf (AffineMap.verifyPermutationMap (AffineMap.minorIdentity 3 1) 3 1) == none
-- A broadcast: more results than inputs, which `isProjectedPermutation` rejects.
#assert errorOf (AffineMap.verifyPermutationMap
    { numDims := 1, results := #[.const 0, .dim 0] } 1 2) == none
#assert !({ numDims := 1, results := #[.const 0, .dim 0] } : AffineMap).isProjectedPermutation true
#assert errorOf (AffineMap.verifyPermutationMap (AffineMap.identity 2) 3 2)
  == some "requires a permutation_map with input dims of the same rank as the source type"
#assert errorOf (AffineMap.verifyPermutationMap (AffineMap.identity 2) 2 1)
  == some "requires a permutation_map with result dims of the same rank as the vector type"
#assert errorOf (AffineMap.verifyPermutationMap { AffineMap.identity 1 with numSymbols := 1 } 1 1)
  == some "requires permutation_map without symbols"
#assert errorOf (AffineMap.verifyPermutationMap (AffineMap.ofDimPositions 2 #[0, 0]) 2 2)
  == some "requires a projected permutation_map (at most one dim or the zero constant can appear in each result)"
#assert errorOf (AffineMap.verifyPermutationMap
    { numDims := 1, results := #[.const 1] } 1 1)
  == some "requires a projected permutation_map (at most one dim or the zero constant can appear in each result)"
