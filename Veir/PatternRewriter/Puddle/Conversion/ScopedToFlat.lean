module

public import Veir.PatternRewriter.Puddle.IR.Scoped.Basic

/-! # Lowering scoped rules to Puddle declarations

Assign fresh handles in binding order. A reference projects handles from
the current scope. The matcher visits the root first, then the graph in
reverse order, then the checks in source order. -/

namespace Veir.Puddle.Scoped

public section

/-- Interpret a scope as the Puddle handles bound by its declarations. -/
@[expose, reducible]
def Shape.H : Shape → Type
  | .unit => Unit
  | .type => Handle OpCode .type
  | .prop c => Handle OpCode (.prop c)
  | .op => Handle OpCode .op
  | .value => Handle OpCode .value
  | .pair a b => a.H × b.H

@[expose]
def Ref.eval {Γ α : Shape} (env : Γ.H) : Ref Γ α → α.H
  | .input => env
  | .unit => ()
  | .pair x y => (x.eval env, y.eval env)
  | .fst x => (x.eval env).1
  | .snd x => (x.eval env).2

@[expose]
def flatten : (n : Nat) → (many n).H → List (Shape.value.H)
  | 0, _ => []
  | n + 1, vs => vs.1 :: flatten n vs.2

@[expose]
def fresh : Nat → (n : Nat) → (many n).H
  | _, 0 => ()
  | i, n + 1 => (⟨i⟩, fresh (i+1) n)

theorem fresh_length (i n : Nat) : (flatten n (fresh i n)).length = n := by
  induction n generalizing i <;> simp_all [flatten, fresh]

@[expose]
def _root_.Veir.Puddle.MetadataTuple.Shape.handles :
    (s : MetadataTuple.Shape OpCode H) → s.toScopedShape.H → H
  | .unit, _ => ()
  | .atom .type, x => x
  | .atom (.property _), x => x
  | .cons .type t, x => (x.1, t.handles x.2)
  | .cons (.property _) t, x => (x.1, t.handles x.2)

@[expose]
def _root_.Veir.Puddle.MetadataTuple.Shape.alloc :
    (s : MetadataTuple.Shape OpCode H) → Nat → s.toScopedShape.H × Nat
  | .unit, n => ((), n)
  | .atom .type, n => (⟨n⟩, n+1)
  | .atom (.property _), n => (⟨n⟩, n+1)
  | .cons .type t, n =>
    let (x, m) := t.alloc (n+1)
    ((⟨n⟩, x), m)
  | .cons (.property _) t, n =>
    let (x, m) := t.alloc (n+1)
    ((⟨n⟩, x), m)

structure Fragment (D : Type 1) (α : Shape) where
  out : α.H
  next : Nat
  decls : List D

@[expose]
def OperationPattern.decl (o : OperationPattern Γ) (env : Γ.H) (n : Nat) : MatchDecl OpCode :=
  .operation o.code (o.operands.map (·.eval env)).toArray (o.resultTypes.map (·.eval env)).toArray
    o.propPred ⟨n+1⟩ ⟨n⟩ (flatten o.resultTypes.length (fresh (n+2) o.resultTypes.length)).toArray
    (by simp only [List.size_toArray, List.length_map]; exact fresh_length _ _)

@[expose]
def MatchProg.lower (env : Γ.H) (n : Nat) : MatchProg g Γ α → Fragment (MatchDecl OpCode) α
  | .type test => ⟨⟨n⟩, n+1, [.type test ⟨n⟩]⟩
  | .value ty => ⟨⟨n⟩, n+1, [.value (ty.eval env) ⟨n⟩]⟩
  | .op o => ⟨((⟨n⟩, ⟨n+1⟩), fresh (n+2) o.resultTypes.length), n+2+o.resultTypes.length, [o.decl env n]⟩
  | .guard (s := s) xs test => ⟨(), n, [.applyNative (s.shape.handles (xs.eval env)) test]⟩
  | .inspect (s := s) source f =>
    let (x, m) := s.shape.alloc n
    ⟨x, m, [.inspectOperation (source.eval env) f (s.shape.handles x)]⟩
  | .scope args body => body.lower (args.eval env) n
  | .ret r => ⟨r.eval env, n, []⟩
  | .bind first body =>
    let x := first.lower env n
    let y := body.lower (x.out, env) x.next
    ⟨y.out, y.next, x.decls ++ y.decls⟩

@[expose]
def BuildProg.lower (env : Γ.H) (n : Nat) : BuildProg Γ α → Fragment (CreateDecl OpCode) α
  | .type ty => ⟨⟨n⟩, n+1, [.type ty ⟨n⟩]⟩
  | .prop c p => ⟨⟨n⟩, n+1, [.property c p ⟨n⟩]⟩
  | .native (s := s) (t := t) xs f =>
    let (y, m) := t.shape.alloc n
    ⟨y, m, [.applyNative (s.shape.handles (xs.eval env)) f (t.shape.handles y)]⟩
  | .op c xs ts p =>
    let ys := fresh (n+1) ts.length
    ⟨ys, n+1+ts.length, [.operation c (xs.map (·.eval env)).toArray (ts.map (·.eval env)).toArray
      (p.eval env) ⟨n⟩ (flatten ts.length ys).toArray]⟩
  | .ret r => ⟨r.eval env, n, []⟩
  | .bind first body =>
    let x := first.lower env n
    let y := body.lower (x.out, env) x.next
    ⟨y.out, y.next, x.decls ++ y.decls⟩

@[expose]
def Pattern.lower (r : Pattern Γ Δ) : Puddle.Pattern OpCode :=
  let x := r.graph.lower () 0
  let y := r.checks.lower ((⟨x.next⟩, ⟨x.next+1⟩), x.out) (x.next+2+r.root.resultTypes.length)
  let z := r.create.lower y.out y.next
  ⟨Unit, ⟨⟨x.next⟩, r.root.decl x.out x.next :: (x.decls.reverse ++ y.decls), y.next, ()⟩,
    Unit, ⟨z.decls, z.next, ()⟩, ⟨(flatten r.root.resultTypes.length z.out).toArray⟩⟩

@[expose] def PatternDef.lower (p : PatternDef) := p.rule.lower

end

def structural {I : Type} [HasOpInfo I] : MatchDecl I → Bool
  | .operation .. | .value .. | .type .. => true
  | _ => false

def deferred {I : Type} [HasOpInfo I] (d : MatchDecl I) : Bool := !structural d

def MatchPhase.isStructural : MatchPhase → Bool
  | .structural => true
  | .deferred => false

/-- Lowering erases scopes and preserves the phase of every declaration. -/
theorem MatchProg.lower_phase (q : MatchProg g Γ α) (hs : Γ.H) (n : Nat) :
    ∀ d ∈ (q.lower hs n).decls, structural d = g.isStructural := by
  induction q generalizing n with
  | scope args _ ih => exact ih (args.eval hs) n
  | bind x y i j =>
    intro d hd
    exact (List.mem_append.mp hd).elim (i hs n d) (j _ _ d)
  | _ => simp [MatchProg.lower, structural, OperationPattern.decl, MatchPhase.isStructural]

end Veir.Puddle.Scoped
