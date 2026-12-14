module

public import Veir.PatternRewriter.Puddle.ScopedBuilders
import all Veir.PatternRewriter.Puddle.Scoped
public meta import Lean.Parser.Do

/-! Directly elaborate a named Puddle pattern to a scoped graph. The root
ends matching and starts a creation block with all earlier names in scope. -/

namespace Veir.Puddle.Scoped.Program.Direct
open Author
open Lean Parser.Term

private meta def liftNames (names : NameMap Ident) (used : NameSet) (body : Term) : MacroM Term := do
  let mut body := body
  for id in used do
    if let some name := names.find? id then
      body ← `(let $name := previous $name; $body)
  return body

private meta abbrev Deferred := List (Ident × Term)

private meta partial def expand (checks : Deferred) (building : Bool) (names : NameMap Ident) :
    List DoElem → MacroM (Term × NameSet)
  | elem :: rest => do
    match elem with
    | `(doElem| let ($hidden:ident, $x:ident) ← $action:term) =>
      -- Internal binding introduced by splitMatcher. Both names share one
      -- scope extension, so no extra Match.ret or reference lift is needed.
      if building then Macro.throwErrorAt elem "expected a creation or replacement"
      let scope := (names.insert hidden.getId hidden).insert x.getId x
      let (body, used) ← expand checks false scope rest
      let used := (used.erase hidden.getId).erase x.getId
      let body ← liftNames names used body
      let t ← `(push frame $action fun frame $hidden previous =>
        let $x := Ref.fst $hidden
        $body)
      return (t, references names used action)
    | `(doElem| let $x:ident ← $action:term) =>
      let (body, used) ← expand checks building (names.insert x.getId x) rest
      let used := used.erase x.getId
      let body ← liftNames names used body
      let t ← if building then
        `(Build.letIn $action fun $x previous => $body)
      else
        `(push frame $action fun frame $x previous => $body)
      return (t, references names used action)
    | `(doElem| let $x:ident := $op:term) =>
      if building then Macro.throwErrorAt elem "expected a creation or replacement"
      if names.contains x.getId then
        Macro.throwErrorAt x "the root name must be distinct from earlier matcher bindings"
      let [last] := rest | Macro.throwErrorAt elem "the root must be followed by a rewrite block"
      let `(doElem| $rw:ident $r:ident do $seq:doSeq) := last
        | Macro.throwErrorAt last "expected rewriteRoot followed by the root name and a do block"
      unless rw.getId == `rewriteRoot && r.getId == x.getId do
        Macro.throwErrorAt last "expected a rewrite of the preceding root"
      -- Bind the root handle, then each check output. Lift only the variables
      -- actually used by the remaining checks and creation block.
      let mut scope := names.insert x.getId x
      let mut frames := []
      for (y, action) in checks do
        if scope.contains y.getId then
          Macro.throwErrorAt y "inspection bindings must have distinct names"
        frames := (scope, y, action) :: frames
        scope := scope.insert y.getId y
      let (created, vars) ← expand [] true scope (getDoElems seq).toList
      let mut body ← `(Tail.done $created)
      let mut used := vars
      for (outer, y, action) in frames do
        used := used.erase y.getId
        let lifted ← liftNames outer used body
        body ← `(Tail.push $action fun $y previous => $lifted)
        used := references outer used action
      used := used.erase x.getId
      let lifted ← liftNames names used body
      return (← `(Draft.withChecks frame $op fun $x previous => $lifted), references names used op)
    | `(doElem| $fn:ident $xs:term) =>
      unless building && rest.isEmpty && fn.getId == `replace do
        Macro.throwErrorAt elem "expected replace at the end of a rewrite block"
      return (← `(Build.ret (bundleRefs $xs)), references names {} xs)
    | _ => Macro.throwErrorAt elem "expected a Puddle binding"
  | [] => Macro.throwError "missing root or replacement"

private meta def isCheck (t : Term) : Bool :=
  let head := if t.raw.isOfKind ``Parser.Term.app then t.raw[0] else t.raw
  head.isIdent && [`matchNative, `inspectOperation].contains head.getId.eraseMacroScopes

/-- Moving an action past another binding must not capture that binding.
Only examine the input, since predicate lambdas introduce their own names. -/
private meta def checkInput (later : NameMap Ident) (action : Term) : MacroM Unit := do
  unless action.raw.isOfKind ``Parser.Term.app do return
  for arg in action.raw[1].getArgs do
    if arg.isOfKind ``Parser.Term.namedArgument then continue
    for name in references later {} arg do
      Macro.throwErrorAt arg s!"check input '{name}' is bound later in the matcher"
    break

/-- Give the graph result a public name and keep the full scope under a
fresh name until the deferred checks run. -/
private meta def splitMatcher (x : Ident) (y : Ident) (m : Term) (i : Nat) :
    MacroM (DoElem × (Ident × Term)) := do
  let hidden := mkIdent (← Macro.addMacroScope (Name.mkSimple s!"_scope{i}"))
  let start ← `(doElem| let ($hidden:ident, $x:ident) ← Matcher.start $m)
  let finish ← `(Matcher.finish $m (Ref.snd $hidden))
  return (start, y, finish)

/-- Defer checks in their original order. A check output is bound only in
subsequent checks and creation, so it cannot become a graph operand. -/
private meta def splitChecks (xs : Array DoElem) : MacroM (List DoElem × Deferred) := do
  let mut graph := []
  let mut checks := []
  let mut later : NameMap Ident := {}
  for elem in xs.reverse, i in [:xs.size] do
    match elem with
    | `(doElem| let ($x:ident, $y:ident) ← $fn:ident $m:term) =>
      unless fn.getId == `useMatcher do
        Macro.throwErrorAt fn "expected useMatcher for a pair of matcher results"
      let (start, check) ← splitMatcher x y m i
      graph := start :: graph
      later := later.insert x.getId x
      checks := check :: checks
    | `(doElem| let $x:ident ← $fn:ident $m:term) =>
      if fn.getId == `useMatcher then
        let ignored := mkIdent (← Macro.addMacroScope (Name.mkSimple s!"_ignored{i}"))
        let (start, check) ← splitMatcher x ignored m i
        graph := start :: graph
        later := later.insert x.getId x
        checks := check :: checks
      else
        later := later.insert x.getId x
        graph := elem :: graph
    | `(doElem| let $x:ident ← $action:term) =>
      if isCheck action then
        checkInput later action
        checks := (x, action) :: checks
      else
        later := later.insert x.getId x
        graph := elem :: graph
    | `(doElem| let $x:ident := $_:term) =>
      later := later.insert x.getId x
      graph := elem :: graph
    | `(doElem| let _ ← $action:term) | `(doElem| $action:term) =>
      if isCheck action then
        checkInput later action
        let ignored := mkIdent (← Macro.addMacroScope (Name.mkSimple s!"_ignored{i}"))
        checks := (ignored, action) :: checks
      else graph := elem :: graph
    | _ => graph := elem :: graph
  return (graph, checks)

public section
scoped macro "puddle% " "do " seq:doSeq : term => do
  let (graph, checks) ← splitChecks (getDoElems seq)
  let (body, _) ← expand checks false {} graph
  `(Draft.seal (let frame : Frame Graph .unit .unit := Frame.empty; $body))

end
end Veir.Puddle.Scoped.Program.Direct
