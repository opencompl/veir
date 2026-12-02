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

/--
  Euclidean modulo, which is non-negative for any non-zero divisor. This matches
  MLIR's `mod` for the positive divisors that MLIR allows.
-/
@[inline] def modInt (x y : Int) : Int := x % y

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

/--
  Whether the expression is pure affine, following `AffineExpr::isPureAffine` in
  MLIR: products need a constant operand, and divisors and moduli are constants.
-/
def isPureAffine : AffineExpr → Bool
  | .dim _ | .sym _ | .const _ => true
  | .add a b => a.isPureAffine && b.isPureAffine
  | .mul a b => a.isPureAffine && b.isPureAffine && (a.isConst || b.isConst)
  | .mod a b | .floorDiv a b | .ceilDiv a b => a.isPureAffine && b.isConst

/--
  Whether the expression is semi-affine, i.e. accepted by MLIR's affine parser:
  products need a symbolic or constant operand, and divisors and moduli are
  symbolic or constant. Every pure affine expression is semi-affine.
-/
def isSemiAffine : AffineExpr → Bool
  | .dim _ | .sym _ | .const _ => true
  | .add a b => a.isSemiAffine && b.isSemiAffine
  | .mul a b =>
    a.isSemiAffine && b.isSemiAffine && (a.isSymbolicOrConstant || b.isSymbolicOrConstant)
  | .mod a b | .floorDiv a b | .ceilDiv a b =>
    a.isSemiAffine && b.isSemiAffine && b.isSymbolicOrConstant

/-- Whether the expression contains no `mod`, `floordiv`, or `ceildiv`. -/
def isDivFree : AffineExpr → Bool
  | .dim _ | .sym _ | .const _ => true
  | .add a b | .mul a b => a.isDivFree && b.isDivFree
  | .mod .. | .floorDiv .. | .ceilDiv .. => false

/-- Whether every dimension is below `nd` and every symbol is below `ns`. -/
def isWellScoped (nd ns : Nat) : AffineExpr → Bool
  | .dim i => i < nd
  | .sym j => j < ns
  | .const _ => true
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b =>
    a.isWellScoped nd ns && b.isWellScoped nd ns

/-- `Prop` version of `isWellScoped`. -/
def WellScoped (e : AffineExpr) (nd ns : Nat) : Prop := e.isWellScoped nd ns = true

instance (e : AffineExpr) (nd ns : Nat) : Decidable (e.WellScoped nd ns) :=
  inferInstanceAs (Decidable (e.isWellScoped nd ns = true))

/-- Whether the expression uses the dimension `d`. -/
def isFunctionOfDim (d : Nat) : AffineExpr → Bool
  | .dim i => i == d
  | .sym _ | .const _ => false
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b =>
    a.isFunctionOfDim d || b.isFunctionOfDim d

/-- Whether the expression uses the symbol `s`. -/
def isFunctionOfSym (s : Nat) : AffineExpr → Bool
  | .sym j => j == s
  | .dim _ | .const _ => false
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b =>
    a.isFunctionOfSym s || b.isFunctionOfSym s

/-- The largest dimension position used in the expression, if any. -/
def maxDim? : AffineExpr → Option Nat
  | .dim i => some i
  | .sym _ | .const _ => none
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b => a.maxDim?.max b.maxDim?

/-- The largest symbol position used in the expression, if any. -/
def maxSym? : AffineExpr → Option Nat
  | .sym j => some j
  | .dim _ | .const _ => none
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b => a.maxSym?.max b.maxSym?

/-- The position of the dimension, if the expression is one. -/
def asDim? : AffineExpr → Option Nat
  | .dim i => some i
  | _ => none

/-- The value of the constant, if the expression is one. -/
def asConst? : AffineExpr → Option Int
  | .const c => some c
  | _ => none

/-! ## Substitution -/

/-- Rename dimensions with `fd` and symbols with `fs`. -/
def rename (fd fs : Nat → Nat) : AffineExpr → AffineExpr
  | .dim i => .dim (fd i)
  | .sym j => .sym (fs j)
  | .const c => .const c
  | .add a b => .add (a.rename fd fs) (b.rename fd fs)
  | .mul a b => .mul (a.rename fd fs) (b.rename fd fs)
  | .mod a b => .mod (a.rename fd fs) (b.rename fd fs)
  | .floorDiv a b => .floorDiv (a.rename fd fs) (b.rename fd fs)
  | .ceilDiv a b => .ceilDiv (a.rename fd fs) (b.rename fd fs)

/--
  Simultaneously replace dimension `i` by `dimRepl[i]` and symbol `j` by
  `symRepl[j]`. Binders without a replacement are left unchanged. The result is
  not simplified.
-/
def replaceDimsAndSymbols (dimRepl symRepl : Array AffineExpr) : AffineExpr → AffineExpr
  | .dim i => dimRepl[i]?.getD (.dim i)
  | .sym j => symRepl[j]?.getD (.sym j)
  | .const c => .const c
  | .add a b => .add (a.replaceDimsAndSymbols dimRepl symRepl) (b.replaceDimsAndSymbols dimRepl symRepl)
  | .mul a b => .mul (a.replaceDimsAndSymbols dimRepl symRepl) (b.replaceDimsAndSymbols dimRepl symRepl)
  | .mod a b => .mod (a.replaceDimsAndSymbols dimRepl symRepl) (b.replaceDimsAndSymbols dimRepl symRepl)
  | .floorDiv a b =>
    .floorDiv (a.replaceDimsAndSymbols dimRepl symRepl) (b.replaceDimsAndSymbols dimRepl symRepl)
  | .ceilDiv a b =>
    .ceilDiv (a.replaceDimsAndSymbols dimRepl symRepl) (b.replaceDimsAndSymbols dimRepl symRepl)

/-- Replace dimension `i` by `repl[i]`. -/
def substDims (repl : Array AffineExpr) (e : AffineExpr) : AffineExpr :=
  e.replaceDimsAndSymbols repl #[]

/-- Replace symbol `j` by `repl[j]`. -/
def substSyms (repl : Array AffineExpr) (e : AffineExpr) : AffineExpr :=
  e.replaceDimsAndSymbols #[] repl

/-- Shift every dimension at position `offset` or above by `shift`. -/
def shiftDims (shift : Nat) (offset : Nat := 0) (e : AffineExpr) : AffineExpr :=
  e.rename (fun i => if i < offset then i else i + shift) id

/-- Shift every symbol at position `offset` or above by `shift`. -/
def shiftSymbols (shift : Nat) (offset : Nat := 0) (e : AffineExpr) : AffineExpr :=
  e.rename id (fun j => if j < offset then j else j + shift)

/-! ## Semantics -/

/--
  Apply `floordiv`, `ceildiv`, or `mod`. As in the MLIR LangRef, the right operand
  must be positive: a non-positive divisor has no value.
-/
def evalDivLike (f : Int → Int → Int) (x y : Option Int) : Option Int := do
  let x ← x
  let y ← y
  if y ≤ 0 then none else some (f x y)

/--
  Evaluate the expression with the given dimension and symbol values. Returns
  `none` when a binder is out of range or a divisor is not positive (MLIR
  requires positive divisors for `floordiv`, `ceildiv`, and `mod`).
-/
def eval (e : AffineExpr) (dims syms : Array Int) : Option Int :=
  match e with
  | .dim i => dims[i]?
  | .sym j => syms[j]?
  | .const c => some c
  | .add a b => do return (← a.eval dims syms) + (← b.eval dims syms)
  | .mul a b => do return (← a.eval dims syms) * (← b.eval dims syms)
  | .mod a b => evalDivLike modInt (a.eval dims syms) (b.eval dims syms)
  | .floorDiv a b => evalDivLike floorDivInt (a.eval dims syms) (b.eval dims syms)
  | .ceilDiv a b => evalDivLike ceilDivInt (a.eval dims syms) (b.eval dims syms)

theorem WellScoped.dim_lt {i nd ns : Nat} (h : (dim i).WellScoped nd ns) : i < nd := by
  simpa [WellScoped, isWellScoped] using h

theorem WellScoped.sym_lt {j nd ns : Nat} (h : (sym j).WellScoped nd ns) : j < ns := by
  simpa [WellScoped, isWellScoped] using h

theorem WellScoped.left {a b : AffineExpr} {nd ns : Nat}
    (h : (a.isWellScoped nd ns && b.isWellScoped nd ns) = true) : a.WellScoped nd ns := by
  revert h; unfold WellScoped; cases a.isWellScoped nd ns <;> simp

theorem WellScoped.right {a b : AffineExpr} {nd ns : Nat}
    (h : (a.isWellScoped nd ns && b.isWellScoped nd ns) = true) : b.WellScoped nd ns := by
  revert h; unfold WellScoped; cases a.isWellScoped nd ns <;> cases b.isWellScoped nd ns <;> simp

/--
  Total evaluation of a well-scoped expression, for proofs: binder values come
  from vectors of the right length, so no lookup can fail. Unlike `eval`, a
  non-positive divisor is not an error: `floordiv`, `ceildiv`, and `mod` are
  applied as they are (`AffineExpr.eval_eq_some_eval'` links the two wherever
  `eval` has a value).
-/
def eval' {nd ns : Nat} : (e : AffineExpr) → e.WellScoped nd ns → Vector Int nd →
    Vector Int ns → Int
  | .dim i, h, dims, _ => dims[i]'(WellScoped.dim_lt h)
  | .sym j, h, _, syms => syms[j]'(WellScoped.sym_lt h)
  | .const c, _, _, _ => c
  | .add a b, h, d, s => a.eval' (WellScoped.left h) d s + b.eval' (WellScoped.right h) d s
  | .mul a b, h, d, s => a.eval' (WellScoped.left h) d s * b.eval' (WellScoped.right h) d s
  | .mod a b, h, d, s =>
    modInt (a.eval' (WellScoped.left h) d s) (b.eval' (WellScoped.right h) d s)
  | .floorDiv a b, h, d, s =>
    floorDivInt (a.eval' (WellScoped.left h) d s) (b.eval' (WellScoped.right h) d s)
  | .ceilDiv a b, h, d, s =>
    ceilDivInt (a.eval' (WellScoped.left h) d s) (b.eval' (WellScoped.right h) d s)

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
    if lhs == rhs && (match rhs with | .const r => decide (r ≥ 1) | _ => true) then .const 1
    else match rhs with
    | .const r =>
      if r = 0 then .floorDiv lhs rhs
      else match lhs with
      | .const x =>
        if x = -(2 ^ 63 : Int) && r = -1 then .floorDiv lhs rhs else .const (floorDivInt x r)
      | _ =>
        if r = 1 then lhs
        else match lhs with
        | .mul e (.const c) =>
          if c % r = 0 then mulF n e (.const (c / r)) else .floorDiv lhs rhs
        | .add a b =>
          if a.largestKnownDivisor % r = 0 || b.largestKnownDivisor % r = 0 then
            addF n (floorDivF n a (.const r)) (floorDivF n b (.const r))
          else .floorDiv lhs rhs
        | _ => .floorDiv lhs rhs
    | _ => .floorDiv lhs rhs

/-- `lhs ceildiv rhs` with MLIR's construction-time simplification (`simplifyCeilDiv`). -/
def ceilDivF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .ceilDiv lhs rhs
  | n + 1, lhs, rhs =>
    if lhs == rhs && (match rhs with | .const r => decide (r ≥ 1) | _ => true) then .const 1
    else match rhs with
    | .const r =>
      if r = 0 then .ceilDiv lhs rhs
      else match lhs with
      | .const x =>
        if x = -(2 ^ 63 : Int) && r = -1 then .ceilDiv lhs rhs else .const (ceilDivInt x r)
      | _ =>
        if r = 1 then lhs
        else match lhs with
        | .mul e (.const c) =>
          if c % r = 0 then mulF n e (.const (c / r)) else .ceilDiv lhs rhs
        | _ => .ceilDiv lhs rhs
    | _ => .ceilDiv lhs rhs

/-- `lhs mod rhs` with MLIR's construction-time simplification (`simplifyMod`). -/
def modF : Nat → AffineExpr → AffineExpr → AffineExpr
  | 0, lhs, rhs => .mod lhs rhs
  | n + 1, lhs, rhs =>
    if lhs == rhs && (match rhs with | .const r => decide (r ≥ 1) | _ => true) then .const 0
    else match rhs with
    | .const r =>
      if r < 1 then .mod lhs rhs
      else match lhs with
      | .const x => .const (modInt x r)
      | _ =>
        if lhs.largestKnownDivisor % r = 0 then .const 0
        else match lhs with
        | .add a b =>
          if a.largestKnownDivisor % r = 0 then modF n b (.const r)
          else if b.largestKnownDivisor % r = 0 then modF n a (.const r)
          else .mod lhs rhs
        -- `(e mod a) mod b = e mod b` when `b` divides `a`.
        | .mod e (.const a) =>
          if a ≥ 1 && modInt a r = 0 then modF n e (.const r) else .mod lhs rhs
        | _ => .mod lhs rhs
    | _ => .mod lhs rhs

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
/-- Build `a - b` as MLIR does: `a + -c` for a constant `b = c`, else `a + b * -1`. -/
def mkSub (a b : AffineExpr) : AffineExpr :=
  match b with
  | .const c => mkAdd a (.const (-c))
  | _ => mkAdd a (mkNeg b)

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

instance : Add AffineExpr := ⟨mkAdd⟩
instance : Mul AffineExpr := ⟨mkMul⟩
instance : Neg AffineExpr := ⟨mkNeg⟩
instance : Sub AffineExpr := ⟨mkSub⟩
instance : OfNat AffineExpr n := ⟨.const n⟩

/-! ## Semi-affine simplification

  A port of MLIR's `simplifySemiAffine`, which `simplifyFull` applies to semi-affine
  expressions before flattening: a `floordiv`, `ceildiv`, or `mod` by a symbol is
  simplified when the dividend is a multiple of that symbol.

  Only the sound part is ported. MLIR also treats a `floordiv` or `ceildiv` by the
  symbol inside a sum as divisible by it, which is wrong:
  `((d0 * s0) floordiv 4 + (d1 * s0) floordiv 4) floordiv s0` becomes
  `d0 floordiv 4 + d1 floordiv 4`, but at `s0 = 3`, `d0 = d1 = 7` the former is `3`
  and the latter `2`. Here, a nested division is only commuted at the top of the
  dividend, where `(x floordiv c) floordiv s = (x floordiv s) floordiv c` holds.
  MLIR's `isModOfModSubtraction` rule is not ported.
-/

/-- The operands of a binary expression. -/
def binOperands? : AffineExpr → Option (AffineExpr × AffineExpr)
  | .add a b | .mul a b | .mod a b | .floorDiv a b | .ceilDiv a b => some (a, b)
  | _ => none

/--
  An expression `q` with `e = q * s`, where `s` is the symbol at position `sym`, if `e`
  is visibly a multiple of `s` (MLIR's `symbolicDivide`, restricted to exact divisions).
-/
def exactDivBySym (sym : Nat) : AffineExpr → Option AffineExpr
  | .const c => if c = 0 then some (.const 0) else none
  | .sym j => if j = sym then some (.const 1) else none
  | .add a b => (exactDivBySym sym a).bind fun qa => (exactDivBySym sym b).map (mkAdd qa ·)
  | .mul a b =>
    match exactDivBySym sym a with
    | some qa => some (mkMul qa b)
    | none => (exactDivBySym sym b).map (mkMul a ·)
  | .mod a b => (exactDivBySym sym a).bind fun qa => (exactDivBySym sym b).map (mkMod qa ·)
  | _ => none

/--
  `e floordiv s` (or `e ceildiv s` if `ceil`), for the symbol `s` at position `sym`, if it
  simplifies: when `e` is a multiple of `s`, or when `e = x floordiv c` (resp.
  `x ceildiv c`) and `x floordiv s` (resp. `x ceildiv s`) simplifies.
-/
def divBySym (ceil : Bool) (sym : Nat) : AffineExpr → Option AffineExpr
  | .floorDiv x c => if ceil then none else (divBySym ceil sym x).map (mkFloorDiv · c)
  | .ceilDiv x c => if ceil then (divBySym ceil sym x).map (mkCeilDiv · c) else none
  | e => exactDivBySym sym e

/-- `a floordiv b` (or `a ceildiv b` if `ceil`, built with `mk`), simplified when `b` is a symbol. -/
def simplifyDivBySym (ceil : Bool) (mk : AffineExpr → AffineExpr → AffineExpr)
    (a b : AffineExpr) : AffineExpr :=
  match b with
  | .sym s => (divBySym ceil s a).getD (mk a b)
  | _ => mk a b

/-- `a mod b`, simplified to `0` when `b` is a symbol and `a` a multiple of it. -/
def simplifyModBySym (a b : AffineExpr) : AffineExpr :=
  match b with
  | .sym s => if (exactDivBySym s a).isSome then .const 0 else mkMod a b
  | _ => mkMod a b

/-- MLIR's `simplifySemiAffine` (the sound part, see above). -/
def simplifySemiAffine : AffineExpr → AffineExpr
  | .add a b => mkAdd a.simplifySemiAffine b.simplifySemiAffine
  | .mul a b => mkMul a.simplifySemiAffine b.simplifySemiAffine
  | .floorDiv a b => simplifyDivBySym false mkFloorDiv a.simplifySemiAffine b.simplifySemiAffine
  | .ceilDiv a b => simplifyDivBySym true mkCeilDiv a.simplifySemiAffine b.simplifySemiAffine
  | .mod a b => simplifyModBySym a.simplifySemiAffine b.simplifySemiAffine
  | e => e

/-! ## Full simplification

  A port of `mlir::simplifyAffineExpr` for pure affine expressions: the
  expression is flattened into a linear combination of dimensions, symbols, and
  *local variables* (one per distinct `floordiv`/`ceildiv` quotient), then
  rebuilt with the construction-time rules. This flattens sums and collects
  coefficients: `d0 + d1 - d0` becomes `d1`, and
  `(d0 floordiv 4) * 4 + d0 mod 4` becomes `d0`.

  The parser does not apply it, because `mlir-opt` does not either; MLIR applies
  it in passes such as `--simplify-affine-structures`.

  Semi-affine expressions are first simplified with `simplifySemiAffine`. Products,
  divisions, and moduli with a symbolic operand become local variables, and the
  result is rebuilt with `FlatExpr.toSemiExpr`, which orders the terms as MLIR does.
  As in MLIR, the expression is returned unchanged when flattening fails: a
  non-positive constant divisor, a coefficient overflowing `int64_t`, or a binder out
  of scope.
-/

/--
  An affine expression in flat form, as a row of MLIR's
  `SimpleAffineExprFlattener`: coefficients for the dimensions and symbols, for
  the local variables, and a constant term.
-/
structure FlatExpr where
  /-- Coefficients of the dimensions followed by the symbols. -/
  coeffs : Array Int
  /-- Coefficients of the local variables. Missing entries are zero. -/
  locals : Array Int := #[]
  const : Int := 0
deriving Inhabited, Repr, BEq

namespace FlatExpr

/-- The zero expression over `n` dimensions and symbols. -/
def zero (n : Nat) : FlatExpr := { coeffs := Array.replicate n 0 }

/-- All coefficients, including the constant term. -/
def allCoeffs (f : FlatExpr) : Array Int := f.coeffs ++ f.locals ++ #[f.const]

def zipPad (op : Int → Int → Int) (a b : Array Int) : Array Int :=
  (Array.range (max a.size b.size)).map fun i => op (a.getD i 0) (b.getD i 0)

def add (a b : FlatExpr) : FlatExpr :=
  { coeffs := zipPad (· + ·) a.coeffs b.coeffs, locals := zipPad (· + ·) a.locals b.locals,
    const := a.const + b.const }

def scale (c : Int) (f : FlatExpr) : FlatExpr :=
  { coeffs := f.coeffs.map (· * c), locals := f.locals.map (· * c), const := f.const * c }

/-- Divide every coefficient by `g`, which must divide all of them. -/
def divExact (g : Int) (f : FlatExpr) : FlatExpr :=
  { coeffs := f.coeffs.map (· / g), locals := f.locals.map (· / g), const := f.const / g }

/-- Add `c` to the coefficient of local variable `i`, padding the locals with zeros. -/
def addLocal (i : Nat) (c : Int) (f : FlatExpr) : FlatExpr :=
  { f with locals := zipPad (· + ·) f.locals ((Array.replicate i 0).push c) }

/-- The value of the expression, if it is a constant. -/
def isConst? (f : FlatExpr) : Option Int :=
  if f.coeffs.all (· == 0) && f.locals.all (· == 0) then some f.const else none

/-- The GCD of `g` and every coefficient. -/
def gcdWith (g : Nat) (f : FlatExpr) : Nat :=
  f.allCoeffs.foldl (fun g x => Nat.gcd g x.natAbs) g

def fitsInt64 (f : FlatExpr) : Bool := f.allCoeffs.all AffineExpr.fitsInt64

/--
  Rebuild the expression with the construction-time rules, as MLIR's
  `getAffineExprFromFlatForm`. `nd` is the number of dimensions, and
  `localExprs[i]` is the expression of local variable `i`.
-/
def toExpr (nd : Nat) (localExprs : Array AffineExpr) (f : FlatExpr) : AffineExpr :=
  -- Dimensions and symbols, then local variables, then the constant term.
  let e := (List.range f.coeffs.size).foldl (init := .const 0) fun e j =>
    let c := f.coeffs.getD j 0
    if c != 0 then mkAdd e (mkMul (if j < nd then .dim j else .sym (j - nd)) (.const c)) else e
  let e := (List.range f.locals.size).foldl (init := e) fun e j =>
    let c := f.locals.getD j 0
    if c != 0 then mkAdd e (mkMul (localExprs.getD j (.const 0)) (.const c)) else e
  if f.const != 0 then mkAdd e (.const f.const) else e

/-- A term of `toSemiExpr`: its sort key (`none` for terms kept in order at the end), its
  expression, and its coefficient. -/
abbrev Term := Option (Nat × Int) × AffineExpr × Int

/-- The terms for the positions `0, …, n-1` with a non-zero coefficient, in order. `step`
  gives the sort key of each from a state threaded through the positions. -/
def genTerms {σ : Type} (step : σ → Nat → σ × Option (Nat × Int)) (expr : Nat → AffineExpr)
    (coeff : Nat → Int) : Nat → σ → σ × List Term
  | 0, init => (init, [])
  | n + 1, init =>
    let acc := genTerms step expr coeff n init
    if coeff n = 0 then acc
    else ((step acc.1 n).1, acc.2 ++ [((step acc.1 n).2, expr n, coeff n)])

/-- `e + x0 * c0 + x1 * c1 + …` for the terms `(_, xi, ci)`, with the construction-time rules. -/
def addTerms (e : AffineExpr) (ts : List Term) : AffineExpr :=
  ts.foldl (fun e t => mkAdd e (mkMul t.2.1 (.const t.2.2))) e

/-- The order of `toSemiExpr`'s terms: lexicographic on the sort keys. -/
def keyLe (a b : Term) : Bool :=
  let ka := a.1.getD (0, 0)
  let kb := b.1.getD (0, 0)
  ka.1 < kb.1 || (ka.1 == kb.1 && decide (ka.2 ≤ kb.2))

/-- The sort key of local variable `e`, given the next symbol and dimension offsets. -/
def localKey (nd ns : Nat) (st : Nat × Int) (e : AffineExpr) :
    (Nat × Int) × Option (Nat × Int) :=
  let mx : Int := max nd ns
  match e.binOperands? with
  | some (.dim p, .const _) => ((st.1, st.2 - 1), some (p, st.2))
  | some (.sym p, .const _) => ((st.1 + 1, st.2), some (p, mx + st.1))
  | some (.dim p, .sym q) => (st, some (p, q))
  | some (.sym p, .dim _) | some (.sym p, .sym _) => ((st.1 + 1, st.2), some (p, mx + st.1))
  | _ => (st, none)

/-- The terms of `toSemiExpr`: the symbols, the local variables, then the dimensions. -/
def semiTerms (nd ns : Nat) (localExprs : Array AffineExpr) (f : FlatExpr) : List Term :=
  let mx : Int := max nd ns
  let symT := genTerms (fun (st : Nat × Int) j => ((st.1 + 1, st.2), some (j, mx + st.1)))
    AffineExpr.sym (fun j => f.coeffs.getD (nd + j) 0) ns (0, -1)
  let locT := genTerms (fun st i => localKey nd ns st (localExprs.getD i (.const 0)))
    (fun i => localExprs.getD i (.const 0)) (fun i => f.locals.getD i 0) f.locals.size symT.1
  let dimT := genTerms (fun (st : Nat × Int) j => ((st.1, st.2 - 1), some (j, st.2)))
    AffineExpr.dim (fun j => f.coeffs.getD j 0) nd locT.1
  symT.2 ++ locT.2 ++ dimT.2

/-- The sum of the terms, the keyed ones sorted first, then the constant `k`. -/
def assemble (terms : List Term) (k : Int) : AffineExpr :=
  let e := addTerms (.const 0) ((terms.filter fun t => t.1.isSome).mergeSort keyLe)
  let e := addTerms e (terms.filter fun t => !t.1.isSome)
  if k != 0 then mkAdd e (.const k) else e

/--
  Rebuild a semi-affine expression, as MLIR's `getSemiAffineExprFromFlatForm`: the
  dimensions, the symbols, and the local variables that combine a dimension or symbol
  with a dimension, symbol, or constant are sorted by binder position (e.g.
  `d0 + d0 * s0 + d1 * s1 + s1`). The other local variables follow in order, then the
  constant term. Unlike MLIR, terms with the same sort key are all kept (MLIR keeps
  only one of them).
-/
def toSemiExpr (nd ns : Nat) (localExprs : Array AffineExpr) (f : FlatExpr) : AffineExpr :=
  assemble (semiTerms nd ns localExprs f) f.const

end FlatExpr

/-- The flattening monad: the local variable expressions found so far, and failure. -/
abbrev FlattenM := StateT (Array AffineExpr) Option

/-- Failure in `FlattenM`: as `failure`, with an exposed definition so proofs can unfold it. -/
def FlattenM.fail {α : Type} : FlattenM α := fun _ => none

/-- The index of local variable `e`, adding it if it is new (MLIR's `findLocalId`). -/
def findOrAddLocal (e : AffineExpr) : FlattenM Nat := do
  let ls ← get
  match ls.findIdx? (· == e) with
  | some i => return i
  | none =>
    set (ls.push e)
    return ls.size

/--
  Flatten the semi-affine product, division, or modulo `mk lhs rhs` as a new local
  variable (MLIR's `addLocalVariableSemiAffine`).
-/
def flattenSemi (nd : Nat) (mk : AffineExpr → AffineExpr → AffineExpr) (lhs rhs : FlatExpr) :
    FlattenM FlatExpr := do
  let ls ← get
  let i ← findOrAddLocal (mk (lhs.toExpr nd ls) (rhs.toExpr nd ls))
  return (FlatExpr.zero lhs.coeffs.size).addLocal i 1

/-- Flatten `lhs floordiv rhs` or `lhs ceildiv rhs` (MLIR's `visitDivExpr`). -/
def flattenDiv (nd : Nat) (isCeil : Bool) (lhs rhs : FlatExpr) : FlattenM FlatExpr := do
  let some r := rhs.isConst? | flattenSemi nd (if isCeil then mkCeilDiv else mkFloorDiv) lhs rhs
  if r ≤ 0 then FlattenM.fail
  -- Cancel the GCD of the dividend and the divisor.
  let g : Int := lhs.gcdWith r.natAbs
  let lhs := lhs.divExact g
  let divisor := r / g
  if divisor == 1 then return lhs
  let a := lhs.toExpr nd (← get)
  let i ← findOrAddLocal (if isCeil then mkCeilDiv a (.const divisor) else mkFloorDiv a (.const divisor))
  return (FlatExpr.zero lhs.coeffs.size).addLocal i 1

/-- Flatten `lhs mod rhs` as `lhs - rhs * (lhs floordiv rhs)` (MLIR's `visitModExpr`). -/
def flattenMod (nd : Nat) (lhs rhs : FlatExpr) : FlattenM FlatExpr := do
  let some r := rhs.isConst? | flattenSemi nd mkMod lhs rhs
  if r ≤ 0 then FlattenM.fail
  if lhs.allCoeffs.all (· % r == 0) then return lhs.scale 0
  let g : Int := lhs.gcdWith r.natAbs
  let dividend := (lhs.divExact g).toExpr nd (← get)
  let i ← findOrAddLocal (mkFloorDiv dividend (.const (r / g)))
  return lhs.addLocal i (-r)

/--
  Flatten a pure affine expression with `nd` dimensions and `ns` symbols, as
  MLIR's `SimpleAffineExprFlattener` (operands are visited left to right).
-/
def flatten (nd ns : Nat) : AffineExpr → FlattenM FlatExpr
  | .dim i => if i < nd then pure { coeffs := (Array.replicate (nd + ns) 0).set! i 1 } else FlattenM.fail
  | .sym j => if j < ns then pure { coeffs := (Array.replicate (nd + ns) 0).set! (nd + j) 1 }
    else FlattenM.fail
  | .const c => pure { coeffs := Array.replicate (nd + ns) 0, const := c }
  | .add a b => do
    let r := (← flatten nd ns a).add (← flatten nd ns b)
    if r.fitsInt64 then pure r else FlattenM.fail
  | .mul a b => do
    let fa ← flatten nd ns a
    let fb ← flatten nd ns b
    let r ← match fb.isConst?, fa.isConst? with
      | some c, _ => pure (fa.scale c)
      | none, some c => pure (fb.scale c)
      | none, none => flattenSemi nd mkMul fa fb
    if r.fitsInt64 then pure r else FlattenM.fail
  | .mod a b => do flattenMod nd (← flatten nd ns a) (← flatten nd ns b)
  | .floorDiv a b => do flattenDiv nd false (← flatten nd ns a) (← flatten nd ns b)
  | .ceilDiv a b => do flattenDiv nd true (← flatten nd ns a) (← flatten nd ns b)

/--
  Flatten the expression and rebuild it: with `toExpr` if it is pure affine, and
  otherwise with `toSemiExpr`, unless `toExpr` gives back the expression itself.
  Expressions that cannot be flattened are returned unchanged.
-/
def simplifyFlat (nd ns : Nat) (e : AffineExpr) : AffineExpr :=
  match (flatten nd ns e).run #[] with
  | some (f, localExprs) =>
    if e.isPureAffine then f.toExpr nd localExprs
    else if e == f.toExpr nd localExprs then e
    else f.toSemiExpr nd ns localExprs
  | none => e

/--
  Fully simplify an expression with `nd` dimensions and `ns` symbols, as
  `mlir::simplifyAffineExpr`: simplify semi-affine expressions with
  `simplifySemiAffine`, then flatten and rebuild (`simplifyFlat`).
-/
def simplifyFull (nd ns : Nat) (e : AffineExpr) : AffineExpr :=
  simplifyFlat nd ns (if e.isPureAffine then e else e.simplifySemiAffine)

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

/-! ## Queries -/

def numResults (m : AffineMap) : Nat := m.results.size

def numInputs (m : AffineMap) : Nat := m.numDims + m.numSymbols

/-- Whether the map has no results. -/
def isEmpty (m : AffineMap) : Bool := m.results.isEmpty

/-- The dimension position of result `i`, if that result is a dimension. -/
def getDimPosition? (m : AffineMap) (i : Nat) : Option Nat :=
  m.results[i]?.bind AffineExpr.asDim?

/-- The positions of the results that are dimensions, in order. -/
def resultDimPositions (m : AffineMap) : Array Nat :=
  m.results.filterMap AffineExpr.asDim?

/-- Whether the map is `(d0, …, d{n-1}) -> (d0, …, d{n-1})`, ignoring symbols, as in MLIR. -/
def isIdentity (m : AffineMap) : Bool :=
  m.numDims == m.numResults &&
    (Array.range m.numResults).all fun i => m.getDimPosition? i == some i

/-- Whether the map is a minor identity (see `minorIdentity`). -/
def isMinorIdentity (m : AffineMap) : Bool :=
  m.numResults ≤ m.numDims && m == minorIdentity m.numDims m.numResults

/--
  Whether every result is a distinct dimension (or the constant `0`, if
  `allowZeroInResults`), as MLIR's `isProjectedPermutation`. Maps with symbols are
  never projected permutations.
-/
def isProjectedPermutation (m : AffineMap) (allowZeroInResults : Bool := false) : Bool :=
  m.numSymbols == 0 && m.numResults ≤ m.numInputs &&
    m.results.all (fun
      | .dim d => d < m.numDims
      | .const c => allowZeroInResults && c == 0
      | _ => false) &&
    decide (m.resultDimPositions.toList.Nodup)

/-- Whether the map is a permutation of its dimensions. -/
def isPermutation (m : AffineMap) : Bool :=
  m.numDims == m.numResults && m.isProjectedPermutation

/-- Whether every result is a constant. -/
def isConstant (m : AffineMap) : Bool := m.results.all AffineExpr.isConst

/-- Whether the map has a single constant result. -/
def isSingleConstant (m : AffineMap) : Bool := m.numResults == 1 && m.isConstant

/-- The constant results, if every result is a constant. -/
def getConstantResults? (m : AffineMap) : Option (Array Int) :=
  m.results.mapM AffineExpr.asConst?

/-- Whether some result uses the dimension `d`. -/
def isFunctionOfDim (m : AffineMap) (d : Nat) : Bool := m.results.any (·.isFunctionOfDim d)

/-- Whether some result uses the symbol `s`. -/
def isFunctionOfSym (m : AffineMap) (s : Nat) : Bool := m.results.any (·.isFunctionOfSym s)

/-- Whether every result is pure affine. -/
def isPureAffine (m : AffineMap) : Bool := m.results.all AffineExpr.isPureAffine

/-- Whether every result is semi-affine. -/
def isSemiAffine (m : AffineMap) : Bool := m.results.all AffineExpr.isSemiAffine

/-- Whether every result is well-scoped and semi-affine. -/
def isWellFormed (m : AffineMap) : Bool :=
  m.results.all fun e => e.isWellScoped m.numDims m.numSymbols && e.isSemiAffine

/-- `Prop` version of `isWellFormed`. -/
def WellFormed (m : AffineMap) : Prop := m.isWellFormed = true

instance (m : AffineMap) : Decidable m.WellFormed :=
  inferInstanceAs (Decidable (m.isWellFormed = true))

/-- Whether the map has `rank` dimensions. -/
def compatibleWithRank (m : AffineMap) (rank : Nat) : Bool := m.numDims == rank

/-! ## Transformations -/

/-- Apply construction-time folding to each result. Successful evaluations are preserved,
but folding can discard undefined subexpressions. -/
def simplify (m : AffineMap) : AffineMap := { m with results := m.results.map AffineExpr.simplify }

/-- Fully simplify every result, as `mlir::simplifyAffineMap`. See `AffineExpr.simplifyFull`. -/
def simplifyFull (m : AffineMap) : AffineMap :=
  { m with results := m.results.map (AffineExpr.simplifyFull m.numDims m.numSymbols) }

/--
  Replace dimensions and symbols in every result (see
  `AffineExpr.replaceDimsAndSymbols`), producing a map with `nd` dimensions and
  `ns` symbols. The results are simplified.
-/
def replaceDimsAndSymbols (m : AffineMap) (dimRepl symRepl : Array AffineExpr)
    (nd ns : Nat) : AffineMap :=
  { numDims := nd, numSymbols := ns,
    results := m.results.map fun e => (e.replaceDimsAndSymbols dimRepl symRepl).simplify }

/--
  The composition `f ∘ g`, following MLIR's `AffineMap::compose`: the dimensions of
  `f` are replaced by the results of `g`. The result has the dimensions of `g`,
  and the symbols of `f` followed by the symbols of `g`. Returns `none` if `f` does
  not have one dimension per result of `g`.

  When `sf.size = f.numSymbols` and both sequential evaluations succeed, evaluating
  the composition with `sf ++ sg` gives the same result. An unused result of `g`
  need not be defined for the composition to succeed.
-/
def compose (f g : AffineMap) : Option AffineMap :=
  if f.numDims != g.numResults then
    none
  else
    let gResults := g.results.map (·.shiftSymbols f.numSymbols)
    some { numDims := g.numDims, numSymbols := f.numSymbols + g.numSymbols,
           results := f.results.map fun e => (e.substDims gResults).simplify }

/--
  The inverse of a projected permutation, as MLIR's `inversePermutation`: maps
  each dimension `d` to the first result equal to `d`. Returns `none` if the map
  has symbols or some dimension does not appear as a result.
-/
def inversePermutation? (m : AffineMap) : Option AffineMap := do
  guard (m.numSymbols = 0)
  let results ← (Array.range m.numDims).mapM fun d =>
    (m.results.findIdx? (· == AffineExpr.dim d)).map AffineExpr.dim
  some { numDims := m.numResults, results }

/-- Remove the result at position `i`. -/
def dropResult (m : AffineMap) (i : Nat) : AffineMap :=
  { m with results := (m.results.toList.eraseIdx i).toArray }

/-- The map with the results at the given positions. Out-of-range positions are skipped. -/
def getSubMap (m : AffineMap) (idx : Array Nat) : AffineMap :=
  { m with results := idx.filterMap (m.results[·]?) }

/-- The map with the first `n` results. -/
def getMajorSubMap (m : AffineMap) (n : Nat) : AffineMap :=
  { m with results := m.results.extract 0 n }

/-- The map with the last `n` results. -/
def getMinorSubMap (m : AffineMap) (n : Nat) : AffineMap :=
  { m with results := m.results.extract (m.numResults - n) m.numResults }

/-- Shift every dimension at position `offset` or above by `shift`, adding `shift` dimensions. -/
def shiftDims (m : AffineMap) (shift : Nat) (offset : Nat := 0) : AffineMap :=
  { m with numDims := m.numDims + shift, results := m.results.map (·.shiftDims shift offset) }

/-- Shift every symbol at position `offset` or above by `shift`, adding `shift` symbols. -/
def shiftSymbols (m : AffineMap) (shift : Nat) (offset : Nat := 0) : AffineMap :=
  { m with numSymbols := m.numSymbols + shift,
           results := m.results.map (·.shiftSymbols shift offset) }

/--
  The shape selected by a map whose results are all dimensions: result `d` selects
  `inputShape[d]`. Returns `none` if a result is not a dimension or is out of range.
-/
def inferShape (m : AffineMap) (inputShape : Array Nat) : Option (Array Nat) :=
  m.results.mapM fun
    | .dim d => inputShape[d]?
    | _ => none

/-! ## Semantics -/

/-- Evaluate every result. See `AffineExpr.eval`. -/
def eval (m : AffineMap) (dims syms : Array Int) : Option (Array Int) :=
  m.results.mapM (·.eval dims syms)

/-- Evaluate on natural numbers, for index and shape computations. Returns `none` on a negative result. -/
def evalIndices (m : AffineMap) (dims syms : Array Nat) : Option (Array Nat) := do
  let values ← m.eval (dims.map Int.ofNat) (syms.map Int.ofNat)
  values.mapM fun v => if v < 0 then none else some v.toNat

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

/-! ## Verification helpers

  Checks that operation verifiers can share, independent of any dialect. Errors use
  MLIR's wording where MLIR has an equivalent check.
-/

/--
  Verify the indexing maps of a structured operation, such as `vector.contract`'s
  `indexing_maps` or `linalg.generic`'s: one map per operand, each over the `numLoops`
  iteration dimensions without symbols, with one result per dimension of its operand.
  As in `vector.contract`, every map must also be a projected permutation, unless
  `requireProjectedPermutation` is `false` (as for `linalg`, which allows general affine
  indexing).
-/
def verifyIndexingMaps (maps : Array AffineMap) (numLoops : Nat) (operandRanks : Array Nat)
    (requireProjectedPermutation : Bool := true) : Except String Unit := do
  if maps.size != operandRanks.size then
    throw s!"expected {operandRanks.size} indexing maps, got {maps.size}"
  for i in [0:maps.size] do
    let m := maps[i]!
    let rank := operandRanks[i]!
    if m.numSymbols != 0 then
      throw s!"expected indexing map {i} to have no symbols"
    if m.numDims != numLoops then
      throw s!"expected indexing map {i} to have {numLoops} dims, got {m.numDims}"
    if m.numResults != rank then
      throw s!"expected indexing map {i} to have {rank} results, got {m.numResults}"
    if !m.isWellFormed then
      throw s!"expected indexing map {i} to be well formed"
    if requireProjectedPermutation && !m.isProjectedPermutation then
      throw s!"expected indexing map {i} to be a projected permutation of its inputs"

/--
  Verify the `permutation_map` of `vector.transfer_read`/`vector.transfer_write`, as
  MLIR's `verifyPermutationMap`: no symbols, one input per source dimension, one result
  per vector dimension, and every result either a distinct dimension or the constant
  `0` (a broadcast dimension). Unlike `isProjectedPermutation`, there may be more
  results than inputs, since broadcast results do not use any input.
-/
def verifyPermutationMap (m : AffineMap) (sourceRank vectorRank : Nat) : Except String Unit := do
  if m.numSymbols != 0 then
    throw "requires permutation_map without symbols"
  if m.numDims != sourceRank then
    throw "requires a permutation_map with input dims of the same rank as the source type"
  if m.numResults != vectorRank then
    throw "requires a permutation_map with result dims of the same rank as the vector type"
  let isDimOrZero : AffineExpr → Bool
    | .dim d => d < m.numDims
    | .const c => c == 0
    | _ => false
  if !(m.results.all isDimOrZero && decide m.resultDimPositions.toList.Nodup) then
    throw "requires a projected permutation_map (at most one dim or the zero constant can appear in each result)"

end AffineMap

end Veir
