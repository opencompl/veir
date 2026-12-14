module

public import Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Basic
import all Veir.PatternRewriter.Puddle.IR.Bytecode.Path
import all Veir.PatternRewriter.Puddle.Execution.Many
import all Veir.PatternRewriter.Puddle.Execution.Basic
import all Veir.IR.Basic
import all Veir.IR.OpCode
import all Veir.PatternRewriter.Basic

/-! # Matching bytecode

A program dispatches on the root opcode and selects a rewrite using a flat
instruction stream, cached producer registers or a decision tree. The
compiler and its correctness proofs live in `Conversion.ScopedToBytecode`. -/

namespace Veir.Puddle.Bytecode
open Scoped Execution Many

abbrev Action := WfIRContext OpCode → Option (WfIRContext OpCode × Array OperationPtr × Array ValuePtr)
abbrev PC := Nat

def action (hit : Hit) : Action := fun ctx => hit.exec.rewrite ctx hit.env

structure Attempt where
  run : Context → Matches → Option Action
  checks : Array Cached

inductive Instr where
  | fail
  | test (addr : Address) (key : Many.Shape) (yes no : PC)
  | switch (addr : Address) (targets : Std.HashMap Many.Shape PC) (other : PC)
  | probe (run : Context → OperationPtr → Op → Option Action) (miss : PC)
  | block (attempt : Attempt) (miss : PC)
  deriving Inhabited

abbrev Mem := Array Instr

def flatLoop (mem : @& Array Instr) (ctx : @& Context)
    (o : @& OperationPtr) (root : @& Op) (pc : PC) : Option Action :=
  match mem[pc]! with
  | .test a k yes no =>
    let next := if Many.hasShape (Many.observe ctx root a.path) k then yes else no
    flatLoop mem ctx o root next
  | .switch a targets other =>
    let next := match Many.observe ctx root a.path with
      | some op => targets[Many.shape op]?.getD other
      | none => other
    flatLoop mem ctx o root next
  | .probe run miss =>
    match run ctx o root with
    | none => flatLoop mem ctx o root miss
    | hit => hit
  | _ => none
partial_fixpoint

def regLoop (mem : @& Array Instr) (ctx : @& Context)
    (pc : PC) (regs : Matches) : Option Action :=
  match mem[pc]! with
  | .test a k yes no =>
    match fetch ctx regs a with
    | some v => if Many.hasShape (some v.2) k then regLoop mem ctx yes (regs.push v)
      else regLoop mem ctx no regs
    | none => regLoop mem ctx no regs
  | .switch a targets other =>
    match fetch ctx regs a with
    | none => regLoop mem ctx other regs
    | some v => match targets[Many.shape v.2]? with
      | none => regLoop mem ctx other regs
      | some dest => regLoop mem ctx dest (regs.push v)
  | .block a miss =>
    match a.run ctx regs with
    | none => regLoop mem ctx miss regs
    | hit => hit
  | _ => none
partial_fixpoint

inductive Destination where
  | flat (pc : PC)
  | registers (pc : PC)
  | tree (d : Decision)

public structure Code where
  private roots : Std.HashMap OpCode Destination
  private instructions : Array Instr
  private capacity : Nat

private def Destination.run (mem : Mem) (cap : Nat) (ctx : Context) (o : OperationPtr) :
    Destination → Option Action
  | .flat pc => flatLoop mem ctx o (o.get! ctx) pc
  | .registers pc => regLoop mem ctx pc (start o (o.get! ctx) cap)
  | .tree d => (d.evalAt ctx o (o.get! ctx)).map action

private def Code.select (code : Code) (ctx : Context) (o : OperationPtr) : Option Action :=
  code.roots[(o.get! ctx).opType]?.bind (Destination.run code.instructions code.capacity ctx o)

private def applyHit (ctx : WfIRContext OpCode) (act : Action) :
    Option (WfIRContext OpCode × Option (Array OperationPtr × Array ValuePtr)) := do
  let (ctx, ops, vals) ← act ctx
  return (ctx, some (ops, vals))

public def Code.interpret (code : Code) : LocalRewritePattern OpCode := fun ctx o =>
  match code.select ctx.raw o with
  | none => some (ctx, none)
  | some hit => applyHit ctx hit

public def Code.run (code : Code) : RewritePattern OpCode := fun rw o h =>
  match code.select rw.ctx.raw o with
  | none => some rw
  | some hit => do
    let next ← RewritePattern.fromLocalRewrite (fun ctx _ => applyHit ctx hit)
      { rw with hasDoneAction := false } o h
    return if next.hasDoneAction then next else { next with hasDoneAction := rw.hasDoneAction }

@[noinline] public def Code.applyInContext (code : Code) (ctx : WfIRContext OpCode)
    (root : OperationPtr) (maxRounds : Nat := 10) : Option (WfIRContext OpCode) :=
  RewritePattern.applyInContext code.run ctx root maxRounds

/-- Number of VM instructions including the failure sentinel. Excludes hybrid tree nodes. -/
public def Code.size (c : Code) := c.instructions.size

end Veir.Puddle.Bytecode
