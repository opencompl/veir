module

public section

/-!
Definition of labeled transition systems
-/

namespace LTS

/--
Label of an LTS
-/
inductive label O where
  | tau
  | obs (o : O)

/--
An LTS contains states and labeled transitions between them
-/
structure LTS where
  observable : Type u
  state : Type u
  trans : label observable → state → state → Prop

end LTS

