module

public import Veir.IR.Attribute
meta import Veir.IR.Attribute

namespace Veir

public section

/--
  Stack data structure for managing registers that the allocater can hand out.
  `cls` determines the type of registers the stack handles
-/
structure RegisterStack (cls : RegisterClass) where
  /-- Indices of the registers released during allocation. -/
  free : List Int := []
  /-- The next virtual register index, used when `free` is empty. -/
  next : Nat
deriving Inhabited, DecidableEq, Repr

namespace RegisterStack

def pop {cls : RegisterClass} (s : RegisterStack cls) : RegisterType × RegisterStack cls :=
  match s.free with
  -- reuse registers in free stack
  | index :: rest => (RegisterType.mk cls (some index), {s with free := rest})
  -- if free stack is empty, get next virtual register index
  | [] => (RegisterType.mk cls (some (-((s.next : Int) + 1))), {s with next := s.next + 1})

def push {cls : RegisterClass} (s : RegisterStack cls) (index : Int) : RegisterStack cls :=
  {s with free := index :: s.free}


/- Fresh stack is empty -/
#guard (default : RegisterStack .int).free = []

/- Fresh stack starts at index 0 -/
#guard (default : RegisterStack .int).next = 0

/- First allocated registers have indices -1 and -2, stack remains empty -/
#guard Id.run do
  let (first, stack) := (default : RegisterStack .int).pop
  let (second, stack) := stack.pop
  return first.index == some (-1) && second.index == some (-2) &&
    stack.next == 2 && stack.free.isEmpty

/- Registers that are pushed on the stack are reused -/
#guard Id.run do
  let (first, stack) := (default : RegisterStack .int).pop
  let (second, stack) := stack.pop
  let stack := (stack.push (-1)).push (-2)
  let (reusedSecond, stack) := stack.pop
  let (reusedFirst, stack) := stack.pop
  let (fresh, stack) := stack.pop
  return reusedSecond == second && reusedFirst == first &&
    fresh.index == some (-3) && stack.next == 3 && stack.free.isEmpty

/- A stack hands out registers of its own class, both fresh and reused -/
#guard (default : RegisterStack .int).pop.1 == RegisterType.mk .int (some (-1))
#guard (default : RegisterStack .stack).pop.1 == RegisterType.mk .stack (some (-1))
#guard ((default : RegisterStack .stack).push (-4)).pop.1 == RegisterType.mk .stack (some (-4))


end RegisterStack

end


end Veir
