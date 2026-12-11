module

/- Definitions are exposed so that lemmas in `Veir/IR/AffineMap/Lemmas.lean` and
   downstream semantics proofs can unfold them. -/
@[expose] public section

/-!
  # Affine maps

  This file defines `AffineExpr` and `AffineMap`, the structured representation of
  MLIR affine maps such as `affine_map<(d0, d1)[s0] -> (d0 + s0, d1 floordiv 2)>`.

  Binders are positional: `AffineExpr.dim i` is the `i`-th dimension and
  `AffineExpr.sym j` is the `j`-th symbol. Source binder names are not part of the
  IR, so `(m, n) -> (m)` and `(d0, d1) -> (d0)` are the same map, as in MLIR. The
  parser keeps the source names only to report diagnostics.

  As in MLIR, there are no subtraction or negation constructors: `a - b` is
  represented as `a + b * -1`, and `-a` as `a * -1`. The printer recognizes these
  forms and prints them as subtraction and negation, matching `mlir-opt`.

  Well-formedness (binders in scope, affine products and divisors) is expressed as
  `Bool` predicates with `Prop` wrappers rather than as type indices, so that the
  data types keep derived `DecidableEq` and `Hashable` instances.
-/

namespace Veir

/--
  An affine (or semi-affine) expression over dimensions and symbols, mirroring
  `mlir::AffineExpr`.
-/
inductive AffineExpr where
  /-- The dimension at the given position. -/
  | dim (pos : Nat)
  /-- The symbol at the given position. -/
  | sym (pos : Nat)
  /-- An integer constant. -/
  | const (val : Int)
  | add (lhs rhs : AffineExpr)
  | mul (lhs rhs : AffineExpr)
  | mod (lhs rhs : AffineExpr)
  | floorDiv (lhs rhs : AffineExpr)
  | ceilDiv (lhs rhs : AffineExpr)
deriving Inhabited, Repr, DecidableEq, Hashable

/--
  An affine map `(d0, …, d{numDims-1})[s0, …, s{numSymbols-1}] -> (results…)`,
  mirroring `mlir::AffineMap`.
-/
structure AffineMap where
  numDims : Nat
  numSymbols : Nat := 0
  results : Array AffineExpr
deriving Inhabited, Repr, DecidableEq, Hashable

namespace AffineExpr

/-! ## Integer semantics of the division operators -/

/-- Floor division, rounding towards negative infinity, as MLIR's `floorDiv`. -/
@[inline] def floorDivInt (x y : Int) : Int := Int.fdiv x y

/-- Ceiling division, rounding towards positive infinity, as MLIR's `ceilDiv`. -/
@[inline] def ceilDivInt (x y : Int) : Int := -Int.fdiv (-x) y

/-
  MLIR's `mod` is Lean's `Int` `%` (Euclidean modulo): it is non-negative for any
  non-zero divisor, which matches MLIR for the positive divisors MLIR allows.
-/

/-! ## Structural predicates -/

/-- Whether the expression is a constant. -/
def isConst : AffineExpr → Bool
  | .const _ => true
  | _ => false

/-- Whether the expression does not use any dimension. -/
def isSymbolicOrConstant : AffineExpr → Bool
  | .dim _ => false
  | .sym _ | .const _ => true
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b =>
    a.isSymbolicOrConstant && b.isSymbolicOrConstant

/-! ## Construction-time simplification

  A port of the simplifications MLIR applies whenever it builds an affine
  expression (`simplifyAdd`, `simplifyMul`, `simplifyFloorDiv`, `simplifyCeilDiv`,
  `simplifyMod`, and `orderCommutativeArgs` in `mlir/lib/IR/AffineExpr.cpp`).
  The parser applies them bottom-up, so parsed maps print exactly as `mlir-opt`
  prints them.

  These are local rewrites only: MLIR does *not* flatten sums or collect
  coefficients at construction time, so `d0 + d1 - d0` stays as written. Full
  canonicalization is `simplifyFull` (a port of `mlir::simplifyAffineExpr`).

  MLIR's rules call each other recursively. To keep the definitions total (and
  provable), each takes a `fuel` argument. When the fuel runs out, the operation
  is built without further simplification, which is always sound. `defaultFuel`
  is far above the recursion depth of any rule chain on realistic expressions.

  Differences from MLIR: integers are unbounded. MLIR skips constant folding when
  the `int64_t` result would overflow; we do the same via `fitsInt64`. Other
  intermediate products are computed exactly here, where MLIR's would wrap.
-/

/-- Whether `v` fits in MLIR's `int64_t` constants. -/
def fitsInt64 (v : Int) : Bool := -(2 ^ 63 : Int) ≤ v && v < 2 ^ 63

/--
  The largest integer known to divide the expression, as MLIR's
  `AffineExpr::getLargestKnownDivisor`.
-/
def largestKnownDivisor : AffineExpr → Int
  | .dim _ | .sym _ => 1
  | .const c => c.natAbs
  | .mul a b => a.largestKnownDivisor * b.largestKnownDivisor
  | .add a b | .mod a b => Int.gcd a.largestKnownDivisor b.largestKnownDivisor
  | .floorDiv a b | .ceilDiv a b =>
    match b with
    | .const r =>
      let lhsDiv := a.largestKnownDivisor
      if r ≠ 0 && lhsDiv % r = 0 then (lhsDiv / r).natAbs else 1
    | _ => 1

/--
  MLIR's `orderCommutativeArgs`: order two dimensions or two symbols by position,
  and put a dimension before a symbol. Any other pair keeps its order.
-/
def orderCommutativeArgs (a b : AffineExpr) : AffineExpr × AffineExpr :=
  match a, b with
  | .sym i, .sym j => if i < j then (a, b) else (b, a)
  | .dim i, .dim j => if i < j then (a, b) else (b, a)
  | .sym _, .dim _ => (b, a)
  | _, _ => (a, b)

/-- The node `a + b` with operands in MLIR's canonical order, without simplification. -/
def addNode (a b : AffineExpr) : AffineExpr :=
  .add (orderCommutativeArgs a b).1 (orderCommutativeArgs a b).2

/-- The node `a * b` with operands in MLIR's canonical order, without simplification. -/
def mulNode (a b : AffineExpr) : AffineExpr :=
  .mul (orderCommutativeArgs a b).1 (orderCommutativeArgs a b).2

/--
  View an expression as `e * c`: `(e, c)` for `e * c` with a constant `c`, and
  `(e, 1)` otherwise. Used to merge `e * c1 + e * c2` into `e * (c1 + c2)`.
-/
def coeffView : AffineExpr → AffineExpr × Int
  | .mul e (.const c) => (e, c)
  | e => (e, 1)

/-- Whether the expression is a positive constant. -/
def isPosConst : AffineExpr → Bool
  | .const c => decide (c > 0)
  | _ => false

/--
  Whether the expression is not a non-positive constant: MLIR's guard for simplifying
  `e floordiv e` and `e ceildiv e` to `1`, and `e mod e` to `0`.
-/
def mayBePositive : AffineExpr → Bool
  | .const c => decide (c ≥ 1)
  | _ => true

mutual

/-- `lhs + rhs` with MLIR's construction-time simplification. -/
def addF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .add lhs rhs
  | n + 1, lhs, rhs =>
    match trySimplifyAdd n lhs rhs with
    | some e => e
    | none => addNode lhs rhs

/-- MLIR's `simplifyAdd`: `none` if no rule applies. -/
def trySimplifyAdd : Nat → AffineExpr → AffineExpr → Option AffineExpr
  | 0, _, _ => none
  | n + 1, lhs, rhs =>
    match lhs, rhs with
    -- Constant folding.
    | .const x, .const y => if fitsInt64 (x + y) then some (.const (x + y)) else none
    | _, _ =>
    -- Only the RHS may be a constant; a lone symbolic operand goes to the RHS.
    if lhs.isConst || (lhs.isSymbolicOrConstant && !rhs.isSymbolicOrConstant) then
      some (addF n rhs lhs)
    else if rhs == .const 0 then some lhs
    else match lhs, rhs with
    -- `(e + c1) + c2 = e + (c1 + c2)`.
    | .add e (.const c1), .const c2 => some (addF n e (.const (c1 + c2)))
    | _, _ =>
    -- `e * c1 + e * c2 = e * (c1 + c2)`, where a bare `e` has coefficient 1.
    if (coeffView lhs).1 == (coeffView rhs).1 then
      some (mulF n (coeffView lhs).1 (.const ((coeffView lhs).2 + (coeffView rhs).2)))
    else match lhs with
    -- `(e + c) + rhs = (e + rhs) + c`.
    | .add e (.const c) => some (addF n (addF n e rhs) (.const c))
    | _ =>
    match rhs with
    | .mul lrhs rrhs =>
      match lrhs with
      -- `e + ((e floordiv q) * q) * -1 = e mod q`.
      | .mul llrhs rlrhs =>
        if rrhs == .const (-1) then
          match llrhs with
          | .floorDiv a q => if q == rlrhs && lhs == a then some (modF n lhs rlrhs) else none
          | _ => none
        else none
      -- `e + (e floordiv c) * -c = e mod c` for `c > 0`.
      | .floorDiv llrhs rlrhs =>
        if rlrhs.isPosConst && lhs == llrhs && rlrhs == mulF n rrhs (.const (-1)) then
          some (modF n lhs rlrhs)
        -- Try the rules above on the last summand of the LHS.
        else match lhs with
          | .add a b => (trySimplifyAdd n b rhs).map (addF n a ·)
          | _ => none
      | _ => none
    | _ => none

/-- `lhs * rhs` with MLIR's construction-time simplification (`simplifyMul`). -/
def mulF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .mul lhs rhs
  | n + 1, lhs, rhs =>
    match lhs, rhs with
    | .const x, .const y => if fitsInt64 (x * y) then .const (x * y) else mulNode lhs rhs
    | _, _ =>
      if !lhs.isSymbolicOrConstant && !rhs.isSymbolicOrConstant then mulNode lhs rhs
      -- The constant (or symbolic) operand goes to the RHS.
      else if !rhs.isSymbolicOrConstant || lhs.isConst then mulF n rhs lhs
      else if rhs == .const 1 then lhs
      else if rhs == .const 0 then .const 0
      else match lhs, rhs with
        -- `(e * c1) * c2 = e * (c1 * c2)`.
        | .mul e (.const c1), .const c2 => mulF n e (.const (c1 * c2))
        -- `(e * c) * rhs = (e * rhs) * c`.
        | .mul e (.const c), _ => mulF n (mulF n e rhs) (.const c)
        | _, _ => mulNode lhs rhs

/-- `lhs floordiv rhs` with MLIR's construction-time simplification (`simplifyFloorDiv`). -/
def floorDivF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .floorDiv lhs rhs
  | n + 1, lhs, rhs =>
    -- `e floordiv e = 1`.
    if lhs == rhs && rhs.mayBePositive then .const 1 else
    match lhs, rhs with
    -- Division by zero is left as is.
    | _, .const 0 => .floorDiv lhs rhs
    -- Constant folding, except `INT64_MIN floordiv -1`, which overflows `int64_t`.
    | .const x, .const r =>
      if x = -(2 ^ 63 : Int) && r = -1 then .floorDiv lhs rhs else .const (floorDivInt x r)
    -- `e floordiv 1 = e`.
    | _, .const 1 => lhs
    -- `(e * c) floordiv r = e * (c / r)` when `r` divides `c`.
    | .mul e (.const c), .const r =>
      if c % r = 0 then mulF n e (.const (c / r)) else .floorDiv lhs rhs
    -- Distribute over a sum when `r` divides one of the summands.
    | .add a b, .const r =>
      if a.largestKnownDivisor % r = 0 || b.largestKnownDivisor % r = 0 then
        addF n (floorDivF n a (.const r)) (floorDivF n b (.const r))
      else .floorDiv lhs rhs
    | _, _ => .floorDiv lhs rhs

/-- `lhs ceildiv rhs` with MLIR's construction-time simplification (`simplifyCeilDiv`). -/
def ceilDivF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .ceilDiv lhs rhs
  | n + 1, lhs, rhs =>
    -- `e ceildiv e = 1`.
    if lhs == rhs && rhs.mayBePositive then .const 1 else
    match lhs, rhs with
    -- Division by zero is left as is.
    | _, .const 0 => .ceilDiv lhs rhs
    -- Constant folding, except `INT64_MIN ceildiv -1`, which overflows `int64_t`.
    | .const x, .const r =>
      if x = -(2 ^ 63 : Int) && r = -1 then .ceilDiv lhs rhs else .const (ceilDivInt x r)
    -- `e ceildiv 1 = e`.
    | _, .const 1 => lhs
    -- `(e * c) ceildiv r = e * (c / r)` when `r` divides `c`.
    | .mul e (.const c), .const r =>
      if c % r = 0 then mulF n e (.const (c / r)) else .ceilDiv lhs rhs
    | _, _ => .ceilDiv lhs rhs

/-- `lhs mod rhs` with MLIR's construction-time simplification (`simplifyMod`). -/
def modF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .mod lhs rhs
  | n + 1, lhs, rhs =>
    -- `e mod e = 0`.
    if lhs == rhs && rhs.mayBePositive then .const 0
    -- Only `mod` by a positive constant simplifies.
    else if !rhs.isPosConst then .mod lhs rhs
    else match lhs, rhs with
    -- Constant folding.
    | .const x, .const r => .const (x % r)
    -- `(a + b) mod r`: `0` if `r` divides the sum, else drop a summand that `r` divides.
    | .add a b, .const r =>
      if lhs.largestKnownDivisor % r = 0 then .const 0
      else if a.largestKnownDivisor % r = 0 then modF n b (.const r)
      else if b.largestKnownDivisor % r = 0 then modF n a (.const r)
      else .mod lhs rhs
    -- `(e mod a) mod r = e mod r` when `r` divides `a`.
    | .mod e (.const a), .const r =>
      if lhs.largestKnownDivisor % r = 0 then .const 0
      else if a ≥ 1 && a % r = 0 then modF n e (.const r)
      else .mod lhs rhs
    -- `e mod r = 0` when `r` divides `e`.
    | _, .const r => if lhs.largestKnownDivisor % r = 0 then .const 0 else .mod lhs rhs
    -- Unreachable: `rhs` is a positive constant here.
    | _, _ => .mod lhs rhs

end

/-- Fuel for the construction-time simplification rules. -/
def defaultFuel : Nat := 256

/-- Build `a + b`, simplified as MLIR does. -/
def mkAdd (a b : AffineExpr) : AffineExpr := addF defaultFuel a b
/-- Build `a * b`, simplified as MLIR does. -/
def mkMul (a b : AffineExpr) : AffineExpr := mulF defaultFuel a b
/-- Build `a floordiv b`, simplified as MLIR does. -/
def mkFloorDiv (a b : AffineExpr) : AffineExpr := floorDivF defaultFuel a b
/-- Build `a ceildiv b`, simplified as MLIR does. -/
def mkCeilDiv (a b : AffineExpr) : AffineExpr := ceilDivF defaultFuel a b
/-- Build `a mod b`, simplified as MLIR does. -/
def mkMod (a b : AffineExpr) : AffineExpr := modF defaultFuel a b
/-- Build `-a` as MLIR does (`a * -1`). -/
def mkNeg (a : AffineExpr) : AffineExpr := mkMul (.const (-1)) a

/--
  Rebuild the expression bottom-up with the construction-time simplifications.
  This is what MLIR does while parsing, so parsed maps match `mlir-opt`.
-/
def simplify : AffineExpr → AffineExpr
  | .add a b => mkAdd a.simplify b.simplify
  | .mul a b => mkMul a.simplify b.simplify
  | .mod a b => mkMod a.simplify b.simplify
  | .floorDiv a b => mkFloorDiv a.simplify b.simplify
  | .ceilDiv a b => mkCeilDiv a.simplify b.simplify
  | e => e

/-! ## Printing -/

def wrap (strong : Bool) (s : String) : String :=
  if strong then "(" ++ s ++ ")" else s

/--
  Print the expression with the given binder names, following MLIR's
  `printAffineExprInternal`: `x * -1` prints as `-x`, `a + x * -1` as `a - x`,
  `a + x * -c` as `a - x * c`, and `a + -c` as `a - c`. Parentheses are only added
  around binary operations in operand position of `*`, `floordiv`, `ceildiv`, and
  `mod`.
-/
def toStringWith (dimName symName : Nat → String) (e : AffineExpr) : String :=
  go false e
where
  go (strong : Bool) : AffineExpr → String
    | .dim i => dimName i
    | .sym j => symName j
    | .const c => toString c
    | .mul lhs (.const c) =>
      if c = -1 then wrap strong ("-" ++ go true lhs)
      else wrap strong (go true lhs ++ " * " ++ toString c)
    | .mul lhs rhs => wrap strong (go true lhs ++ " * " ++ go true rhs)
    | .floorDiv lhs rhs => wrap strong (go true lhs ++ " floordiv " ++ go true rhs)
    | .ceilDiv lhs rhs => wrap strong (go true lhs ++ " ceildiv " ++ go true rhs)
    | .mod lhs rhs => wrap strong (go true lhs ++ " mod " ++ go true rhs)
    | .add lhs (.mul x (.const c)) =>
      if c = -1 then
        let rhs := match x with
          | .add .. => go true x
          | _ => go false x
        wrap strong (go false lhs ++ " - " ++ rhs)
      else if c < -1 then
        wrap strong (go false lhs ++ " - " ++ go true x ++ " * " ++ toString (-c))
      else
        wrap strong (go false lhs ++ " + " ++ go true x ++ " * " ++ toString c)
    | .add lhs (.const c) =>
      if c < 0 then wrap strong (go false lhs ++ " - " ++ toString (-c))
      else wrap strong (go false lhs ++ " + " ++ toString c)
    | .add lhs rhs => wrap strong (go false lhs ++ " + " ++ go false rhs)

instance : ToString AffineExpr := ⟨toStringWith (fun i => s!"d{i}") (fun j => s!"s{j}")⟩

end AffineExpr

namespace AffineMap

/-! ## Constructors -/

/-- The map with `nd` dimensions, `ns` symbols, and no results. -/
def empty (nd : Nat) (ns : Nat := 0) : AffineMap :=
  { numDims := nd, numSymbols := ns, results := #[] }

/-- The map `(d0, …, d{nd-1}) -> (d{pos[0]}, d{pos[1]}, …)`. -/
def ofDimPositions (nd : Nat) (pos : Array Nat) : AffineMap :=
  { numDims := nd, results := pos.map AffineExpr.dim }

/-- The identity map on `n` dimensions. -/
def identity (n : Nat) : AffineMap := ofDimPositions n (Array.range n)

/--
  The minor identity map `(d0, …, d{nd-1}) -> (d{nd-nr}, …, d{nd-1})`, keeping the
  last `nr` dimensions.
-/
def minorIdentity (nd nr : Nat) : AffineMap :=
  ofDimPositions nd ((Array.range nr).map (· + (nd - nr)))

/-- The permutation map `(d0, …) -> (d{perm[0]}, d{perm[1]}, …)`. -/
def permutation (perm : Array Nat) : AffineMap := ofDimPositions perm.size perm

/-- The map `() -> (c0, c1, …)`. -/
def constant (cs : Array Int) : AffineMap := { numDims := 0, results := cs.map AffineExpr.const }

/-! ## Printing -/

/-- Print the map body (without `affine_map<…>`) with the given binder names. -/
def toStringWith (dimName symName : Nat → String) (m : AffineMap) : String :=
  let dims := ", ".intercalate ((List.range m.numDims).map dimName)
  let syms :=
    if m.numSymbols = 0 then ""
    else "[" ++ ", ".intercalate ((List.range m.numSymbols).map symName) ++ "]"
  let results := ", ".intercalate (m.results.toList.map (AffineExpr.toStringWith dimName symName))
  "(" ++ dims ++ ")" ++ syms ++ " -> (" ++ results ++ ")"

instance : ToString AffineMap :=
  ⟨AffineMap.toStringWith (fun i => s!"d{i}") (fun j => s!"s{j}")⟩

end AffineMap

end Veir
