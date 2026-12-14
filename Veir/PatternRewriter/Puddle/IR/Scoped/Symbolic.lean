module

public import Veir.PatternRewriter.Puddle.IR.Scoped.Basic
public import Veir.PatternRewriter.Puddle.Simp
public import Veir.Interpreter.RuntimeValue.Basic

/-! # Symbolic scopes for CTree validity

Keep the operation's properties but forget its identity. A symbolic SSA
value records both the runtime value and its type.
-/

public section

/-- Normalize matcher predicates and creation bindings before interpreting CTrees. -/
register_simp_attr puddle_match

end

namespace Veir.Puddle.Scoped
public section

@[expose, reducible]
def Shape.V : Shape → Type
  | .unit => Unit
  | .type => TypeAttr
  | .prop c => propertiesOf c
  | .op => Unit
  | .value => RuntimeValue × TypeAttr
  | .pair a b => a.V × b.V

@[expose, puddle]
def Ref.symbolic (env : Γ.V) : Ref Γ α → α.V
  | .input => env
  | .unit => ()
  | .pair x y => (x.symbolic env, y.symbolic env)
  | .fst x => (x.symbolic env).1
  | .snd x => (x.symbolic env).2

@[expose, puddle]
def symbolicValues : (n : Nat) → (many n).V → List Shape.value.V
  | 0, _ => []
  | n + 1, vs => vs.1 :: symbolicValues n vs.2

end
end Veir.Puddle.Scoped
