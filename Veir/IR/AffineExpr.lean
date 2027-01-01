module

namespace Veir

public section

inductive AffineExpr where
  | dim (index: Nat)
  | symbol (index: Nat)
  | constant (value: Int)
  | add (lhs rhs: AffineExpr)
  | mulConst (factor: Int) (expr: AffineExpr)
deriving Inhabited, Repr, Hashable, DecidableEq

def AffineExpr.eval(expr: AffineExpr) (dims symbols: Array Int) : Option Int :=
  match expr with
  | .dim i => dims[i]?
  | .symbol i => symbols[i]?
  | .constant c => c
  | .add lhs rhs => do
    let a <- lhs.eval dims symbols
    let b <- rhs.eval dims symbols
    return (a + b)
  | .mulConst f expr => do
    let l <- expr.eval dims symbols
    return (f * l)

def AffineExpr.toString : AffineExpr -> String
  | .dim i => s!"d{i}"
  | .symbol i => s!"s{i}"
  | .constant v => ToString.toString v
  | .add lhs rhs => s!"({lhs.toString} + {rhs.toString})"
  | .mulConst f expr => s!"({f} * {expr.toString})"

end
