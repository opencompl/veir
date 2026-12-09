module

public import Veir.GlobalOpInfo
public import Veir.Interfaces.FunctionInterfaces
import Veir.IR.DenseElementsAttr
import Veir.IR.SymbolRef
import Std.Data.TreeMap.Raw.Basic


open Veir

public section

/-!
  # VeIR RISC-V dialect → LLVM MIR

  A small, intentionally non-general printer: it takes a module whose function
  bodies have been lowered to the `riscv`, `riscv_cf`, `rv64`, `riscv_stack`
  and `riscv_regalloc` dialects, whether directly after instruction selection
  or after subsequent register allocation in VeIR passes. It emits textual MIR
  with virtual registers, suitable for `llc -run-pass=none` / `-start-before=...`,
  or with physical registers once VeIR has allocated them.

  The target is riscv64 Linux with the lp64d ABI on rv64g (no C), plus the extensions
  used by instruction selection. Keep it in sync with `Tools/riscv_target.py`.

  Anything that is not fully lowered is rejected with an error rather than
  printed (see `checkFunction`): every function body must consist of `riscv`,
  `riscv_cf`, `rv64`, `riscv_stack` and `riscv_regalloc` operations on register values, inside
  an `llvm.func` or `riscv_cf.func`. Global initializer regions are exempt; they
  are LLVM operations by design. An operation the printer cannot translate is
  likewise an error.

  Four structural translations happen here:
  * VeIR block arguments become MIR `PHI`s, including for blocks with a single
    predecessor.
  * `riscv_stack.alloca` becomes a `stack` object, leaving the frame layout,
    prologue, epilogue and CFI to `llc` (see `Frame`).
  * `riscv_cf.call` expands to LLVM's call sequence, passing arguments and
    results in the standard calling convention's registers (see `emitCall`).
  * `llvm.mlir.global` becomes a global in the stub IR module, where the MIR
    parser resolves the `PseudoLLA @sym` of each `riscv.la` (see `printGlobal`).
  * `riscv_regalloc.spill` / `reload` become `SD` / `LD` on a `spill-slot`
    stack object (see `spillObject`).
-/

namespace Veir.MIRPrinter

/-- A conservative subset of names that need no quoting in LLVM IR or YAML. -/
private def isBareName (name : String) : Bool :=
  let isInitial := fun c : Char =>
    ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
  !name.isEmpty && isInitial name.front &&
    name.all (fun c => isInitial c || c.isDigit || c == '.' || c == '$' || c == '-')

/-- A double-quoted LLVM string. LLVM uses byte escapes (`\HH`), including for
    quotes, backslashes and UTF-8 bytes. -/
private def llvmQuoted (bytes : ByteArray) : String := Id.run do
  let mut result := "\""
  for byte in bytes do
    if byte >= 0x20 && byte < 0x7F && byte != 0x22 && byte != 0x5C then
      result := result.push (Char.ofNat byte.toNat)
    else
      result := result.push '\\'
      result := result.push (byte >>> 4).toHexDigit
      result := result.push (byte &&& 0x0F).toHexDigit
  return result.push '"'

/-- An LLVM global identifier, also usable as a MIR global operand. -/
private def llvmSymbol (name : String) : String :=
  if isBareName name then "@" ++ name else "@" ++ llvmQuoted name.toUTF8

/-- The LLVM IR linkage and visibility keywords, each followed by a space, of a
    symbol with linkage `linkage` and other properties `extra`. A symbol with
    local linkage gets no visibility: LLVM IR requires default visibility there. -/
private def symbolKeywords (linkage : String) (extra : DictionaryAttr) : String :=
  let isLocal := linkage == "internal" || linkage == "private"
  let visibility := match extra.entries.find? (·.1 == "visibility_".toUTF8) with
    | some (_, .integerAttr v) =>
      if isLocal then "" else if v.value == 1 then "hidden " else if v.value == 2 then "protected " else ""
    | _ => ""
  let linkage := if linkage == "external" then "" else linkage ++ " "
  linkage ++ visibility

/-- The LLVM IR `section "name"` of a symbol with properties `extra`, if it has one. -/
private def sectionName? (extra : DictionaryAttr) : Option String :=
  match extra.entries.find? (·.1 == "section".toUTF8) with
  | some (_, .stringAttr s) => some s!"section {llvmQuoted s.value}"
  | _ => none

/-- The keywords around the stub of `llvm.func` or `riscv_cf.func` `op`: those before its return type
    (linkage and visibility) and those after its parameters (section and alignment).
    Any other function op is an external, default-visibility function. -/
private def functionKeywords (ctx : IRContext OpCode) (op : OperationPtr) : String × String :=
  let extra := match op.getOpType! ctx with
    | .llvm .func => (op.getProperties! ctx Llvm.func).extra
    | .riscv_cf .func => (op.getProperties! ctx Riscv_Cf.func).extra
    | _ => DictionaryAttr.empty
  let linkage := match extra.entries.find? (·.1 == "linkage".toUTF8) with
    | some (_, .linkageAttr l) => l.value
    | _ => "external"
  let align := match extra.entries.find? (·.1 == "alignment".toUTF8) with
    | some (_, .integerAttr a) => if a.value == 0 then none else some s!"align {a.value}"
    | _ => none
  let suffix := ((sectionName? extra).toList ++ align.toList).foldl (· ++ " " ++ ·) ""
  (symbolKeywords linkage extra, suffix)

/-- A YAML scalar for the MIR function name. YAML's escapes differ from LLVM's;
    quote punctuation and escape controls so the name stays on one line. -/
private def yamlName (name : String) : String := Id.run do
  if isBareName name then return name
  let mut result := "\""
  for c in name.toList do
    if c == '\\' then result := result ++ "\\\\"
    else if c == '"' then result := result ++ "\\\""
    else if c.toNat < 0x20 || (c.toNat >= 0x7F && c.toNat <= 0x9F) then
      let byte := c.toNat.toUInt8
      result := result ++ "\\x"
      result := result.push (byte >>> 4).toHexDigit
      result := result.push (byte &&& 0x0F).toHexDigit
    else if c.toNat == 0x2028 then result := result ++ "\\u2028"
    else if c.toNat == 0x2029 then result := result ++ "\\u2029"
    else result := result.push c
  return result.push '"'

/-- Canonical symbol name, matching the decoded `sym_name` of a definition. -/
private def symbolName (ref : FlatSymbolRefAttr) : String :=
  String.fromUTF8! ref.getName?.get!

/-- The physical-register MIR name (e.g. `$x0`) named by a register type
    carrying an index, if any. -/
def physRegName? : Attribute → Option String
  | .registerType { cls := .int, index := some n } => if n >= 0 then some s!"$x{n}" else none
  | _ => none

/-- The slot `k` named by a stack slot type `!riscv.stack<jk>`, whose index is `-(k + 1)`. -/
def stackSlot? : Attribute → Option Nat
  | .registerType { cls := .stack, index := some n } => if n < 0 then some (-n - 1).toNat else none
  | _ => none

/-- Virtual-register name for an op's `i`-th result: `%v<opId>`, with a
    `_<i>` suffix for results after the first (e.g. of a multi-result call). -/
def resultVreg (opId i : Nat) : String :=
  if i == 0 then s!"%v{opId}" else s!"%v{opId}_{i}"

/-- Virtual-register name for a value: `resultVreg` for op results,
    `%arg<blockId>_<i>` for block arguments. -/
def vreg (ctx : IRContext OpCode) (v : ValuePtr) : String :=
  match v with
  | .opResult rp =>
    resultVreg (rp.getOwner! ctx).id (rp.getIndex! ctx)
  | .blockArgument bp =>
    s!"%arg{(bp.getOwner! ctx).id}_{bp.getIndex! ctx}"

/-- The integer `value` property of an op (immediate operations), if present. -/
def immValue? (ctx : IRContext OpCode) (op : OperationPtr) : Option Int :=
  let opType := op.getOpType! ctx
  let d := Properties.toAttrDict opType (op.getProperties! ctx opType)
  match d["value".toUTF8]? with
  | some (.integerAttr a) => some a.value
  | _ => none

/-- Whether an op carries the optional `volatile_` unit property. -/
def isVolatile (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  let opType := op.getOpType! ctx
  let d := Properties.toAttrDict opType (op.getProperties! ctx opType)
  match d["volatile_".toUTF8]? with
  | some (.unitAttr _) => true
  | _ => false

/-- MIR MachineMemOperand suffix for a volatile memory access. -/
def volatileMemOperandSuffix (isLoad : Bool) (bitwidth : Nat) (volatile_ : Bool) : String :=
  if volatile_ then
    let access := if isLoad then "load" else "store"
    s!" :: (volatile {access} (s{bitwidth}))"
  else
    ""

/-- The `operandSegmentSizes` property of a branch op, if present. -/
def segments? (ctx : IRContext OpCode) (op : OperationPtr) : Option (Array Int) :=
  let opType := op.getOpType! ctx
  let d := Properties.toAttrDict opType (op.getProperties! ctx opType)
  match d["operandSegmentSizes".toUTF8]? with
  | some (.denseArrayAttr a) => some a.values
  | _ => none

/-- All operands of `op` as an array. -/
def getOperands (ctx : IRContext OpCode) (op : OperationPtr) : Array ValuePtr := Id.run do
  let mut a := #[]
  for i in 0...(op.getNumOperands! ctx) do
    a := a.push (op.getOperand! ctx i)
  return a

/-- The terminator (last op) of a block, given its first op. -/
partial def lastOp (ctx : IRContext OpCode) (op : OperationPtr) : OperationPtr :=
  match op.getNextOp! ctx with
  | some n => lastOp ctx n
  | none => op

/-- Blocks of a region, in order. -/
partial def collectBlocks (ctx : IRContext OpCode) (b : Option BlockPtr)
    (acc : Array BlockPtr := #[]) : Array BlockPtr :=
  match b with
  | none => acc
  | some bp => collectBlocks ctx (bp.getNextBlock! ctx) (acc.push bp)

/-- Operations of a block, in order. -/
partial def collectOps (ctx : IRContext OpCode) (op : Option OperationPtr)
    (acc : Array OperationPtr := #[]) : Array OperationPtr :=
  match op with
  | none => acc
  | some o => collectOps ctx (o.getNextOp! ctx) (acc.push o)

/-- The `(size, alignment)` in bytes of a `riscv_stack.alloca`, if `op` is one. -/
def allocaShape? (ctx : IRContext OpCode) (op : OperationPtr) : Option (Int × Int) :=
  let opType := op.getOpType! ctx
  let d := Properties.toAttrDict opType (op.getProperties! ctx opType)
  match opType, d["size".toUTF8]?, d["alignment".toUTF8]? with
  | .riscv_stack .alloca, some (.integerAttr size), some (.integerAttr align) =>
    some (size.value, align.value)
  | _, _, _ => none

/-- Whether operand `i` of `opType` is a load/store base -- the one position
    where MIR accepts a frame index in place of a register. -/
def isFrameBaseOperand (opType : OpCode) (i : Nat) : Bool :=
  match opType with
  | .riscv .ld | .riscv .lw | .riscv .lwu | .riscv .lh
  | .riscv .lhu | .riscv .lb | .riscv .lbu => i == 0
  | .riscv .sd | .riscv .sw | .riscv .sh | .riscv .sb => i == 1
  | _ => false

/-- The register-passed argument capacity of the standard calling convention:
    arguments in a0-a7 (x10-x17). -/
def maxRegArgs : Nat := 8

/-- The alignment of a fixed stack object at `offset` from the 16-byte aligned incoming `sp`. -/
def fixedStackAlign (offset : Int) : Nat :=
  if offset % 16 == 0 then 16 else 8

/--
  The fixed stack objects that hold the variadic arguments of a function, as LLVM's
  `RISCVCallLowering::saveVarArgRegisters` creates them. If some of a0-a7 hold no fixed
  argument, the function stores them to a varargs save area just below the incoming `sp`, so
  that they precede the variadic stack arguments; with an odd number of them, a padding
  object keeps the area 16-byte aligned. Otherwise, the first variadic argument is the first
  slot past the fixed stack arguments. Fixed object `%fixed-stack.0`, at the first variadic
  argument, is listed first, so that the MIR parser gives it frame index -1, the
  `varArgsFrameIndex`.
-/
structure VarArgsArea where
  /-- The index of the first argument register that holds no fixed argument. -/
  firstReg : Nat
  /-- The `(offset, size)` of each fixed object, from the incoming `sp`. -/
  objects : Array (Int × Nat)
  /-- The size of the varargs save area, padding included. -/
  saveSize : Nat

/-- The varargs area of a variadic function with `nargs` fixed register-sized arguments. -/
def VarArgsArea.of (nargs : Nat) : VarArgsArea :=
  let firstReg := min nargs maxRegArgs
  if firstReg == maxRegArgs then
    { firstReg, objects := #[((8 * (nargs - maxRegArgs) : Nat), 8)], saveSize := 0 }
  else
    let size := 8 * (maxRegArgs - firstReg)
    let padding := if firstReg % 2 == 1 then #[(-(size : Int) - 8, 8)] else #[]
    { firstReg, objects := #[(-(size : Int), size)] ++ padding,
      saveSize := size + 8 * padding.size }

/-- The function's stack frame: one MIR `stack` object per `riscv_stack.alloca`.

    `llc` owns the layout from here: PrologEpilogInsertion assigns each object an
    offset -- interleaved with the register allocator's own spill and callee-save
    slots -- then rewrites `%stack.<fi>` into an `sp`-relative access and emits
    the prologue, the epilogue, and their CFI.  Adjusting `sp` here instead would
    take bytes it has not accounted for, and our accesses would alias its slots.

    An alloca used only as a load/store base folds into those accesses as
    `%stack.<fi>` and emits no instruction of its own, matching what LLVM's own
    selector produces.  One used anywhere else -- passed along an edge, or fed to
    address arithmetic -- needs its address in a register, so it materializes as
    `ADDI %stack.<fi>, 0` and is referenced by that virtual register. -/
structure Frame where
  /-- Frame index of each alloca, by op id. -/
  fi : Std.HashMap Nat Nat
  /-- `(size, alignment)` of each object, in frame-index order. -/
  objects : Array (Int × Int)
  /-- Op ids of the allocas that fold into their accesses' base operand. -/
  folded : List Nat
  /-- The number of spill slots. Slot `jk` is `%stack.{objects.size + k}`. -/
  spillSlots : Nat := 0
  /-- Whether all integer registers have physical assignments and all stack registers
      have spill-slot assignments (see `isPhysicalAllocated`). -/
  physical : Bool := false
  /-- The varargs area of a variadic function. -/
  varArgs : Option VarArgsArea := none

/-- The number of fixed stack objects that precede those of the incoming stack arguments:
    the varargs area's, which must come first (see `VarArgsArea`). -/
def Frame.fixedStackBase (fr : Frame) : Nat :=
  (fr.varArgs.map (·.objects.size)).getD 0

/-- The number of argument registers live into a function with `nargs` arguments: all of
    them for a variadic function, which saves those that may hold variadic arguments. -/
def numLiveIns (fr : Frame) (nargs : Nat) : Nat :=
  if fr.varArgs.isSome then maxRegArgs else min nargs maxRegArgs

/-- Assign frame indices to allocas and spill slots in `blocks`, placing spill
    slots after the alloca objects, and decide which allocas fold into their accesses. -/
def planFrame (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Frame := Id.run do
  let mut fi : Std.HashMap Nat Nat := {}
  let mut objects : Array (Int × Int) := #[]
  let mut escaped : List Nat := []
  let mut spillSlots := 0
  for b in blocks do
    for op in collectOps ctx (b.getFirstOp! ctx) do
      match allocaShape? ctx op with
      | some shape =>
        fi := fi.insert op.id objects.size
        objects := objects.push shape
      | none => pure ()
      if op.getOpType! ctx == .riscv_regalloc .spill then
        if let some k := stackSlot? ((op.getResultTypes! ctx)[0]!).val then
          spillSlots := max spillSlots (k + 1)
      let opType := op.getOpType! ctx
      for i in 0...(op.getNumOperands! ctx) do
        match op.getOperand! ctx i with
        | .opResult rp =>
          let owner := rp.getOwner! ctx
          if !isFrameBaseOperand opType i && (allocaShape? ctx owner).isSome then
            escaped := owner.id :: escaped
        | _ => pure ()
  return {
    fi := fi,
    objects := objects,
    folded := fi.toList.map (·.1) |>.filter (!escaped.contains ·),
    spillSlots := spillSlots
  }

/-- The physical register of a value, in an allocated function. -/
def physReg? (ctx : IRContext OpCode) (fr : Frame) (v : ValuePtr) : Option String :=
  if fr.physical then physRegName? (v.getType! ctx).val else none

/-- Operand text for a value: a folded alloca names its frame object directly,
    anything else names its register. -/
def operandOf (ctx : IRContext OpCode) (fr : Frame) (v : ValuePtr) : String :=
  match v with
  | .opResult rp =>
    let owner := rp.getOwner! ctx
    if fr.folded.contains owner.id then s!"%stack.{fr.fi[owner.id]!}"
    else (physReg? ctx fr v).getD (vreg ctx v)
  | _ => (physReg? ctx fr v).getD (vreg ctx v)

/-- Definition text for a value: its physical register, or a `gpr` virtual register. -/
def defOf (ctx : IRContext OpCode) (fr : Frame) (v : ValuePtr) : String :=
  (physReg? ctx fr v).getD s!"{vreg ctx v}:gpr"

/-- The frame object of the spill slot `v`. -/
def spillObject (ctx : IRContext OpCode) (fr : Frame) (v : ValuePtr) : IO String :=
  match stackSlot? (v.getType! ctx).val with
  | some k => pure s!"%stack.{fr.objects.size + k}"
  | none => throw (IO.userError "a spill slot is not allocated")

/-- Index of the block with the given id within `blocks`. -/
def bbOf (blocks : Array BlockPtr) (id : Nat) : Nat := Id.run do
  for i in 0...blocks.size do
    if (blocks[i]!).id == id then return i
  return 0

/-- Successor block ids of a block (via its terminator). -/
def succIds (ctx : IRContext OpCode) (b : BlockPtr) : List Nat :=
  match b.getFirstOp! ctx with
  | none => []
  | some f =>
    let term := lastOp ctx f
    (List.range (term.getNumSuccessors! ctx)).map (fun k => (term.getSuccessor! ctx k).id)

/-- Block ids reachable from the entry, via a worklist over successors. -/
partial def reachable (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (work : List Nat) (seen : List Nat := []) : List Nat :=
  match work with
  | [] => seen
  | id :: rest =>
    if seen.contains id then reachable ctx blocks rest seen
    else reachable ctx blocks (succIds ctx (blocks[bbOf blocks id]!) ++ rest) (id :: seen)

/-- Reg-reg mnemonic for a riscv opcode. -/
def regRegMnem : Riscv → Option String
  | .add => "ADD"   | .sub => "SUB"   | .sll => "SLL"   | .srl => "SRL"
  | .sra => "SRA"   | .slt => "SLT"   | .sltu => "SLTU" | .xor => "XOR"
  | .or => "OR"     | .and => "AND"   | .mul => "MUL"   | .mulh => "MULH"
  | .mulhu => "MULHU" | .mulhsu => "MULHSU" | .div => "DIV" | .divu => "DIVU"
  | .rem => "REM"   | .remu => "REMU"
  | .addw => "ADDW" | .subw => "SUBW" | .sllw => "SLLW" | .srlw => "SRLW"
  | .sraw => "SRAW" | .mulw => "MULW" | .divw => "DIVW" | .divuw => "DIVUW"
  | .remw => "REMW" | .remuw => "REMUW"
  -- Zbb / Zbs / Zba / Zicond
  | .andn => "ANDN" | .orn => "ORN"   | .xnor => "XNOR"
  | .min => "MIN"   | .max => "MAX"   | .minu => "MINU" | .maxu => "MAXU"
  | .rol => "ROL"   | .ror => "ROR"   | .rolw => "ROLW" | .rorw => "RORW"
  | .czeroeqz => "CZERO_EQZ" | .czeronez => "CZERO_NEZ"
  | .bclr => "BCLR" | .bext => "BEXT" | .binv => "BINV" | .bset => "BSET"
  | .pack => "PACK" | .packh => "PACKH" | .packw => "PACKW"
  | .sh1add => "SH1ADD" | .sh2add => "SH2ADD" | .sh3add => "SH3ADD"
  | .adduw => "ADD_UW"
  | .sh1adduw => "SH1ADD_UW" | .sh2adduw => "SH2ADD_UW" | .sh3adduw => "SH3ADD_UW"
  | _ => none

/-- Reg-imm mnemonic for a riscv opcode (immediate in the `value` property). -/
def regImmMnem : Riscv → Option String
  | .addi => "ADDI" | .slti => "SLTI" | .sltiu => "SLTIU" | .andi => "ANDI"
  | .ori => "ORI"   | .xori => "XORI" | .slli => "SLLI"  | .srli => "SRLI"
  | .srai => "SRAI" | .addiw => "ADDIW" | .slliw => "SLLIW" | .srliw => "SRLIW"
  | .sraiw => "SRAIW"
  | .rori => "RORI" | .roriw => "RORIW" | .slliuw => "SLLI_UW"
  | .bclri => "BCLRI" | .bexti => "BEXTI" | .binvi => "BINVI" | .bseti => "BSETI"
  | _ => none

/-- Unary (single reg operand, no immediate) mnemonic for a riscv opcode. -/
def unaryMnem : Riscv → Option String
  | .clz => "CLZ"   | .ctz => "CTZ"   | .cpop => "CPOP"
  | .clzw => "CLZW" | .ctzw => "CTZW" | .cpopw => "CPOPW"
  | .orcb => "ORC_B" | .rev8 => "REV8_RV64" | .brev8 => "BREV8"
  | .sextb => "SEXT_B" | .sexth => "SEXT_H" | .zexth => "ZEXT_H_RV64"
  | _ => none

/-- The block-argument values passed to each successor of a terminator. -/
def succArgs (ctx : IRContext OpCode) (term : OperationPtr) : Array (Array ValuePtr) := Id.run do
  let nsucc := term.getNumSuccessors! ctx
  let ops := getOperands ctx term
  let segs := segments? ctx term
  -- leading segments (one per comparison operand) are not block args
  let ncmp := match segs with | some s => s.size - nsucc | none => 0
  let mut off := match segs with
    | some s => (s.extract 0 ncmp).foldl (fun acc n => acc + n.toNat) 0
    | none => 0
  let mut res := #[]
  for k in 0...nsucc do
    let nk := match segs with | some s => (s[ncmp + k]!).toNat | none => ops.size
    res := res.push (ops.extract off (off + nk))
    off := off + nk
  return res

/-- The lowered CFG: predecessors of every block (real + synthetic), which real
    blocks have a split branch, and the trampoline blocks to emit.

    A degenerate conditional branch (both successors the same block S) that passes
    *different* arguments on its two edges is a value selection.  MIR forbids a
    block listing S twice or a PHI taking two values from the same predecessor, so
    we split the edge: route the two sides through fresh single-jump trampoline
    blocks t0/t1, each forwarding to S, so S's PHI gets one entry per trampoline.
    Equal-argument degenerate branches need no split: both branch instructions
    target S, with one successor-list entry and one PHI input per predecessor. -/
structure EdgePlan where
  /-- preds[i] = predecessors of block i as (predBlockIndex, argValues). -/
  preds : Array (Array (Nat × Array ValuePtr))
  /-- split[bi] = some (t0, t1) if real block bi's branch is edge-split. -/
  split : Array (Option (Nat × Nat))
  /-- trampolines to emit, as (trampolineIndex, targetBlockIndex), in index order. -/
  tramps : Array (Nat × Nat)

def planEdges (ctx : IRContext OpCode) (blocks : Array BlockPtr) : EdgePlan := Id.run do
  let n := blocks.size
  -- Pass 1: assign trampoline indices to degenerate branches with differing args.
  let mut split : Array (Option (Nat × Nat)) := #[]
  for _ in 0...n do
    split := split.push none
  let mut tramps : Array (Nat × Nat) := #[]
  let mut trampEdges : Array (Nat × Nat × Array ValuePtr) := #[]
  let mut nextIdx := n
  for bi in 0...n do
    match blocks[bi]!.getFirstOp! ctx with
    | none => pure ()
    | some f =>
      let term := lastOp ctx f
      if term.getNumSuccessors! ctx == 2 &&
         (term.getSuccessor! ctx 0).id == (term.getSuccessor! ctx 1).id then
        let a := succArgs ctx term
        if (a[0]!).map (vreg ctx) != (a[1]!).map (vreg ctx) then
          let s := bbOf blocks (term.getSuccessor! ctx 0).id
          let t0 := nextIdx
          let t1 := nextIdx + 1
          nextIdx := nextIdx + 2
          split := split.set! bi (some (t0, t1))
          tramps := (tramps.push (t0, s)).push (t1, s)
          trampEdges := (trampEdges.push (t0, s, a[0]!)).push (t1, s, a[1]!)
  let total := nextIdx
  -- Pass 2: predecessors for every block (real blocks + trampolines).
  let mut preds : Array (Array (Nat × Array ValuePtr)) := #[]
  for _ in 0...total do
    preds := preds.push #[]
  for bi in 0...n do
    match blocks[bi]!.getFirstOp! ctx with
    | none => pure ()
    | some f =>
      match split[bi]! with
      | some _ => pure ()  -- this block's edges flow through its trampolines
      | none =>
        let term := lastOp ctx f
        let args := succArgs ctx term
        -- Each target's PHIs need only one input from this predecessor.
        let mut seenTargets : List Nat := []
        for k in 0...term.getNumSuccessors! ctx do
          let tid := (term.getSuccessor! ctx k).id
          if !seenTargets.contains tid then
            seenTargets := tid :: seenTargets
            let ti := bbOf blocks tid
            preds := preds.set! ti (preds[ti]!.push (bi, args[k]!))
  for e in trampEdges do
    preds := preds.set! e.2.1 (preds[e.2.1]!.push (e.1, e.2.2))
  return { preds := preds, split := split, tramps := tramps }

/-- The decoded callee symbol name of a direct `riscv_cf.call`;
    `none` when indirect. -/
def callee? (ctx : IRContext OpCode) (op : OperationPtr) : Option String :=
  let opType := op.getOpType! ctx
  let d := Properties.toAttrDict opType (op.getProperties! ctx opType)
  match d["callee".toUTF8]? with
  | some (.flatSymbolRefAttr c) => some (symbolName c)
  | _ => none

/-- Register-passed argument and result capacity of the standard calling
    convention: arguments in a0-a7 (x10-x17), results in a0-a1 (x10-x11).
    Further arguments go on the stack. -/
def maxRegResults : Nat := 2

/-- The MLIR name of `op`'s operation, such as `llvm.call`. -/
def opName (ctx : IRContext OpCode) (op : OperationPtr) : String :=
  String.fromUTF8! (IsOpCode.name (op.getOpType! ctx))

/-- The error for an operation the printer has no translation for. -/
def unhandled (op : OperationPtr) (ctx : IRContext OpCode) : IO.Error :=
  IO.userError s!"'{opName ctx op}' cannot be printed as MIR"

/-- The alignment of the incoming stack argument slot `k`, at offset `8 * k`
    from the 16-byte aligned incoming `sp`. -/
def stackArgAlign (k : Nat) : Nat :=
  fixedStackAlign (8 * k)

/-- The alignment suffix of the memory operand of a load from stack argument
    slot `k`, which LLVM omits when it equals the access size. -/
def stackArgAlignSuffix (k : Nat) : String :=
  if stackArgAlign k == 8 then "" else s!", align {stackArgAlign k}"

/-- Emit a `riscv_cf.call` the way LLVM's selector does: bracket the call with
    `ADJCALLSTACKDOWN`/`ADJCALLSTACKUP` by the size of the outgoing stack
    arguments, store arguments past the eighth to 8-byte slots at `sp`, copy the
    others into a0.., call with the lp64d callee-saved mask, and copy results out
    of a0... Direct targets carry the call relocation flag needed by LLVM's
    object emitter. An indirect target goes through a `gprjalrnonx7` copy -- the
    register class `PseudoCALLIndirect` requires. -/
def emitCall (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr) : IO Unit := do
  let ops := getOperands ctx op
  let callee := callee? ctx op
  -- An indirect call's first operand is the target; the rest are arguments.
  let args := if callee.isSome then ops else ops.extract 1 ops.size
  let nres := op.getNumResults! ctx
  if nres > maxRegResults then
    throw (IO.userError s!"riscv_cf.call with {nres} results is not supported")
  let target := s!"%t{op.id}"
  if callee.isNone then
    IO.println s!"    {target}:gprjalrnonx7 = COPY {operandOf ctx fr (ops[0]!)}"
  let nregs := min args.size maxRegArgs
  let stackSize := 8 * (args.size - nregs)
  IO.println s!"    ADJCALLSTACKDOWN {stackSize}, 0, implicit-def dead $x2, implicit $x2"
  for i in nregs...args.size do
    let offset := 8 * (i - nregs)
    let into := if offset == 0 then "stack" else s!"stack + {offset}"
    IO.println s!"    SD {operandOf ctx fr (args[i]!)}, $x2, {offset} :: (store (s64) into {into})"
  for i in 0...nregs do
    IO.println s!"    $x{10 + i} = COPY {operandOf ctx fr (args[i]!)}"
  let uses := (List.range nregs).map (fun i => s!", implicit $x{10 + i}")
  let defs := (List.range nres).map (fun i => s!", implicit-def $x{10 + i}")
  let call := match callee with
    | some c => s!"PseudoCALL target-flags(riscv-call) {llvmSymbol c}"
    | none => s!"PseudoCALLIndirect {target}"
  IO.println (s!"    {call}, csr_ilp32d_lp64d, implicit-def dead $x1" ++
    String.join uses ++ ", implicit-def $x2" ++ String.join defs)
  IO.println s!"    ADJCALLSTACKUP {stackSize}, 0, implicit-def dead $x2, implicit $x2"
  for i in 0...nres do
    IO.println s!"    {defOf ctx fr (.opResult (op.getResult i))} = COPY $x{10 + i}"

/-- Emit a return: copy the returned values into a0.. and `PseudoRET`. -/
def emitReturn (ctx : IRContext OpCode) (fr : Frame) (ops : Array ValuePtr) : IO Unit := do
  if ops.size > maxRegResults then
    throw (IO.userError s!"returning {ops.size} values is not supported")
  for i in 0...ops.size do
    let src := operandOf ctx fr (ops[i]!)
    -- An allocated value may already be in its return register.
    -- Otherwise, insert COPY.
    if src != s!"$x{10 + i}" then
      IO.println s!"    $x{10 + i} = COPY {src}"
  let uses := (List.range ops.size).map (fun i => s!" implicit $x{10 + i}")
  IO.println ("    PseudoRET" ++ String.intercalate "," uses)

/-- Emit a single non-terminator operation. -/
def emitRegular (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr) : IO Unit := do
  let opType := op.getOpType! ctx
  let ops := getOperands ctx op
  let res := if op.getNumResults! ctx == 0 then "" else defOf ctx fr (.opResult (op.getResult 0))
  let v := fun (i : Nat) => operandOf ctx fr (ops[i]!)
  let imm := (immValue? ctx op).getD 0
  let volatile_ := isVolatile ctx op
  match opType with
  | .riscv rop =>
    match rop with
    | .li => IO.println s!"    {res} = PseudoLI {imm}"
    -- pseudo-instructions that expand to a specific real instruction form
    | .mv => IO.println s!"    {res} = COPY {v 0}"
    | .not => IO.println s!"    {res} = XORI {v 0}, -1"
    | .neg => IO.println s!"    {res} = SUB $x0, {v 0}"
    | .negw => IO.println s!"    {res} = SUBW $x0, {v 0}"
    | .seqz => IO.println s!"    {res} = SLTIU {v 0}, 1"
    | .snez => IO.println s!"    {res} = SLTU $x0, {v 0}"
    | .sltz => IO.println s!"    {res} = SLT {v 0}, $x0"
    | .sgtz => IO.println s!"    {res} = SLT $x0, {v 0}"
    | .sextw => IO.println s!"    {res} = ADDIW {v 0}, 0"
    | .zextw => IO.println s!"    {res} = ADD_UW {v 0}, $x0"
    | .zextb => IO.println s!"    {res} = ANDI {v 0}, 255"
    | .la =>
      let props := op.getProperties! ctx Riscv.la
      IO.println s!"    {res} = PseudoLLA {llvmSymbol (symbolName props.symbol)}"
    -- memory: loads (result ← mem[base + imm])
    | .ld  => IO.println s!"    {res} = LD {v 0}, {imm}{volatileMemOperandSuffix true 64 volatile_}"
    | .lw  => IO.println s!"    {res} = LW {v 0}, {imm}{volatileMemOperandSuffix true 32 volatile_}"
    | .lwu => IO.println s!"    {res} = LWU {v 0}, {imm}{volatileMemOperandSuffix true 32 volatile_}"
    | .lh  => IO.println s!"    {res} = LH {v 0}, {imm}{volatileMemOperandSuffix true 16 volatile_}"
    | .lhu => IO.println s!"    {res} = LHU {v 0}, {imm}{volatileMemOperandSuffix true 16 volatile_}"
    | .lb  => IO.println s!"    {res} = LB {v 0}, {imm}{volatileMemOperandSuffix true 8 volatile_}"
    | .lbu => IO.println s!"    {res} = LBU {v 0}, {imm}{volatileMemOperandSuffix true 8 volatile_}"
    -- memory: stores (mem[base + imm] ← value; operands: value, base)
    | .sd  => IO.println s!"    SD {v 0}, {v 1}, {imm}{volatileMemOperandSuffix false 64 volatile_}"
    | .sw  => IO.println s!"    SW {v 0}, {v 1}, {imm}{volatileMemOperandSuffix false 32 volatile_}"
    | .sh  => IO.println s!"    SH {v 0}, {v 1}, {imm}{volatileMemOperandSuffix false 16 volatile_}"
    | .sb  => IO.println s!"    SB {v 0}, {v 1}, {imm}{volatileMemOperandSuffix false 8 volatile_}"
    | _ =>
      match unaryMnem rop with
      | some m => IO.println s!"    {res} = {m} {v 0}"
      | none =>
        match regImmMnem rop with
        | some m => IO.println s!"    {res} = {m} {v 0}, {imm}"
        | none =>
          match regRegMnem rop with
          | some m => IO.println s!"    {res} = {m} {v 0}, {v 1}"
          | none => throw (unhandled op ctx)
  -- `rv64.get_register` references a physical register (e.g. the zero register
  -- `$x0`). Copy it into a virtual register so every use -- including PHI
  -- operands, which may not be physical registers -- is valid MIR; the register
  -- allocator coalesces the copy away, leaving a direct `$x0` use in assembly.
  | .rv64 .get_register =>
    match (op.getResultTypes! ctx)[0]?.bind (physRegName? ·.val) with
    -- In an allocated function, no need to define virtual register to copy `$x0`
    -- use it directly.
    | some name => if !fr.physical then IO.println s!"    {res} = COPY {name}"
    | none => throw (unhandled op ctx)
  -- Spills and reloads access a spill slot, as LLVM's own spiller does.
  | .riscv_regalloc .spill =>
    let obj ← spillObject ctx fr (.opResult (op.getResult 0))
    IO.println s!"    SD {v 0}, {obj}, 0 :: (store (s64) into {obj})"
  | .riscv_regalloc .reload =>
    let obj ← spillObject ctx fr (ops[0]!)
    IO.println s!"    {res} = LD {obj}, 0 :: (load (s64) from {obj})"
  -- A stack object is declared in the `stack` section, not by an instruction.
  -- When it folds, its accesses name it and nothing is emitted here; otherwise
  -- its address has to reach a register.
  | .riscv_stack .alloca =>
    if fr.folded.contains op.id then pure ()
    else IO.println s!"    {res} = ADDI %stack.{fr.fi[op.id]!}, 0"
  | .riscv_stack .vararg_area => IO.println s!"    {res} = ADDI %fixed-stack.0, 0"
  | .riscv_cf .call => emitCall ctx fr op
  | _ => throw (unhandled op ctx)

/-- Emit a terminator operation (branch / return).  `lsuccs` gives the lowered
    successor block index for each successor position (trampolines when split). -/
def emitTerminator (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr)
    (lsuccs : Array Nat) : IO Unit := do
  let opType := op.getOpType! ctx
  let ops := getOperands ctx op
  let v := fun (i : Nat) => operandOf ctx fr (ops[i]!)
  let succ := fun (k : Nat) => lsuccs[k]!
  match opType with
  | .riscv_cf .branch =>
    IO.println s!"    PseudoBR %bb.{succ 0}"
  | .riscv_cf .bnez =>
    IO.println s!"    BNE {v 0}, $x0, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .beqz =>
    IO.println s!"    BEQ {v 0}, $x0, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .beq =>
    IO.println s!"    BEQ {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .bne =>
    IO.println s!"    BNE {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .blt =>
    IO.println s!"    BLT {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .bge =>
    IO.println s!"    BGE {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .bltu =>
    IO.println s!"    BLTU {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  | .riscv_cf .bgeu =>
    IO.println s!"    BGEU {v 0}, {v 1}, %bb.{succ 0}"
    IO.println s!"    PseudoBR %bb.{succ 1}"
  -- `unimp` raises an illegal-instruction exception; it is what `llc` selects
  -- for `llvm.trap`.
  | .riscv_cf .unreachable =>
    IO.println "    UNIMP"
  | .riscv_cf .return =>
    emitReturn ctx fr ops
  | _ => throw (unhandled op ctx)

/-- Emit the op list of a block, treating the last op as the terminator. -/
partial def emitOps (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr)
    (lsuccs : Array Nat) : IO Unit := do
  match op.getNextOp! ctx with
  | some n =>
    emitRegular ctx fr op
    emitOps ctx fr n lsuccs
  | none =>
    emitTerminator ctx fr op lsuccs

/-- The lowered successor block indices for a real block, in successor order
    (the trampoline pair when the block's branch is edge-split). -/
def loweredSuccs (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (split : Array (Option (Nat × Nat))) (bi : Nat) (term : OperationPtr) : Array Nat :=
  match split[bi]! with
  | some (t0, t1) => #[t0, t1]
  | none => Id.run do
    let mut r := #[]
    for k in 0...term.getNumSuccessors! ctx do
      r := r.push (bbOf blocks (term.getSuccessor! ctx k).id)
    return r

/-- Emit one real basic block: label, successors, PHIs, then instructions. -/
def emitBlock (ctx : IRContext OpCode) (fr : Frame) (blocks : Array BlockPtr)
    (split : Array (Option (Nat × Nat)))
    (preds : Array (Array (Nat × Array ValuePtr))) (bi : Nat) : IO Unit := do
  let b := blocks[bi]!
  IO.println s!"  bb.{bi}:"
  match b.getFirstOp! ctx with
  | none => pure ()
  | some f =>
    let term := lastOp ctx f
    let lsuccs := loweredSuccs ctx blocks split bi term
    -- Successors line: distinct lowered successor indices, in order. UNIMP
    -- is not an LLVM barrier, so its empty list must be explicit to prevent
    -- the MIR parser from inferring a fallthrough edge to the next block.
    if !lsuccs.isEmpty || term.getOpType! ctx == .riscv_cf .unreachable then
      let mut sis : List Nat := []
      for si in lsuccs do
        if !sis.contains si then sis := sis ++ [si]
      let parts := sis.map (fun si => s!"%bb.{si}")
      IO.println s!"    successors: {String.intercalate ", " parts}"
    let np := b.getNumArguments! ctx
    -- The entry block's arguments are the function arguments: per the standard
    -- calling convention, the first `maxRegArgs` arrive in the integer argument
    -- registers (a0-a7 = x10-x17) and the rest in the caller's outgoing argument
    -- area, so the allocated code is actually callable from ABI-conforming code.
    if bi == 0 then
      let nlive := numLiveIns fr np
      if nlive != 0 then
        let regs := (List.range nlive).map (fun i => s!"$x{10 + i}")
        IO.println s!"    liveins: {String.intercalate ", " regs}"
      -- A variadic function first saves the argument registers that may hold
      -- variadic arguments, before anything can clobber them.
      if let some va := fr.varArgs then
        for i in va.firstReg...maxRegArgs do
          let offset := 8 * (i - va.firstReg)
          let into := if offset == 0 then "%fixed-stack.0" else s!"%fixed-stack.0 + {offset}"
          IO.println s!"    SD $x{10 + i}, %fixed-stack.0, {offset} :: (store (s64) into {into})"
      for ai in 0...np do
        let name := defOf ctx fr (.blockArgument (b.getArgument ai))
        if ai < maxRegArgs then
          -- An allocated argument may already be in its argument register.
          -- Otherwise, insert COPY.
          if name != s!"$x{10 + ai}" then
            IO.println s!"    {name} = COPY $x{10 + ai}"
        else
          let k := ai - maxRegArgs
          let obj := s!"%fixed-stack.{fr.fixedStackBase + k}"
          IO.println s!"    {name} = LD {obj}, 0 :: (load (s64) from {obj}{stackArgAlignSuffix k})"
    else
      -- Non-entry block arguments become PHIs.
      let plist := preds[bi]!
      for ai in 0...np do
        let name := defOf ctx fr (.blockArgument (b.getArgument ai))
        let parts := plist.toList.map
          (fun (pbi, vals) => s!"{operandOf ctx fr (vals[ai]!)}, %bb.{pbi}")
        IO.println s!"    {name} = PHI {String.intercalate ", " parts}"
    emitOps ctx fr f lsuccs

/-- Emit a trampoline block: an unconditional jump to its target. -/
def emitTrampoline (t : Nat) (s : Nat) : IO Unit := do
  IO.println s!"  bb.{t}:"
  IO.println s!"    successors: %bb.{s}"
  IO.println s!"    PseudoBR %bb.{s}"

/-- The blocks of a function body reachable from its entry, in order.  A real
    codegen prunes the unreachable ones, and they break MIR liveness (their
    values aren't dominated by any real path). -/
def reachableBlocks (ctx : IRContext OpCode) {op : OperationPtr} (funcOp : FunctionOp ctx op) :
    Array BlockPtr :=
  let allBlocks := collectBlocks ctx funcOp.getEntryBlock?
  let reach :=
    if allBlocks.isEmpty then []
    else reachable ctx allBlocks [(allBlocks[0]!).id]
  allBlocks.filter (fun b => reach.contains b.id)

/-- Whether `op` is a function-like op with a body (as opposed to declaring an
    external function). -/
def hasBody (ctx : IRContext OpCode) (op : OperationPtr) : Bool :=
  match FunctionOp.of? op ctx with
  | some funcOp => !funcOp.isExternal
  | none => false

/-- The `riscv_cf.call` ops in `blocks`. -/
def calls (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Array OperationPtr :=
  blocks.flatMap fun b =>
    (collectOps ctx (b.getFirstOp! ctx)).filter (·.getOpType! ctx == .riscv_cf .call)

/-- The decoded symbols named by the `riscv.la` ops in `blocks`. -/
def laSymbols (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Array String :=
  blocks.flatMap fun b =>
    (collectOps ctx (b.getFirstOp! ctx)).filterMap fun op =>
      if op.getOpType! ctx == .riscv .la then
        some (symbolName (op.getProperties! ctx Riscv.la).symbol)
      else
        none

/-- The number of arguments of the function whose reachable blocks are `blocks`:
    its entry block's arguments. -/
def numArgs (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Nat :=
  match blocks[0]? with
  | some b => b.getNumArguments! ctx
  | none => 0

/-- Whether the function whose reachable blocks are `blocks` is variadic. -/
def isVarArg (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Bool := Id.run do
  let some b := blocks[0]? | return false
  let some region := b.getParent! ctx | return false
  let some op := region.getParent! ctx | return false
  let some funcOp := FunctionOp.of? op ctx | return false
  return funcOp.getFunctionType.isVarArg

/-- Whether a value of type `t` lives in a RISC-V register, as every lowered value does. -/
def isRegType (t : Attribute) : Bool :=
  t matches .registerType _

/--
  Check that the function `op`, whose reachable blocks are `blocks`, is fully lowered:
  it is an `llvm.func` or `riscv_cf.func`, every argument and result is a register, and
  every operation is from `riscv`, `riscv_cf`, `rv64`, `riscv_stack` or `riscv_regalloc`. Block arguments
  then are registers too, since the verifier matches them to those operations' results.
  Only reachable blocks are checked, since only they are printed. A declaration has no
  blocks, so only its kind is checked: its LLVM types merely name an external symbol.
-/
def checkFunction (ctx : IRContext OpCode) {op : OperationPtr} (funcOp : FunctionOp ctx op)
    (blocks : Array BlockPtr) : Except String Unit := do
  let opType := op.getOpType! ctx
  if opType != .llvm .func && opType != .riscv_cf .func then
    throw s!"'{opName ctx op}' is not supported; functions must be llvm.func or riscv_cf.func"
  if funcOp.isExternal then return
  for t in funcOp.getArgumentTypes do
    if !isRegType t then throw s!"argument of unlowered type {t}"
  for t in funcOp.getResultTypes do
    if !isRegType t && !(t matches .llvmVoidType _) then
      throw s!"result of unlowered type {t}"
  for b in blocks do
    for o in collectOps ctx (b.getFirstOp! ctx) do
      match o.getOpType! ctx with
      | .riscv _ | .riscv_cf _ | .rv64 _ | .riscv_stack _ | .riscv_regalloc _ => pure ()
      | _ => throw s!"unlowered operation '{opName ctx o}'"

/-- Check whether every integer register of the function is physically allocated, every stack
    register is virtually allocated, as after `register-allocation-riscv64{physical}`. -/
def isPhysicalAllocated (ctx : IRContext OpCode) (blocks : Array BlockPtr) : Bool :=
  let isPhysical := fun (v : ValuePtr) =>
    match (v.getType! ctx).val with
    | .registerType { cls := .int, index } => index.any (· >= 0)
    | .registerType { cls := .stack, index } => index.any (· < 0)
    | _ => false
  blocks.all fun b =>
    (b.getArguments! ctx).all isPhysical &&
    (collectOps ctx (b.getFirstOp! ctx)).all (·.getResults! ctx |>.all isPhysical)

/-- Print the MIR document for one function. -/
def printFunction (ctx : IRContext OpCode) (name : String) (blocks : Array BlockPtr) :
    IO Unit := do
  let plan := planEdges ctx blocks
  let nargs := numArgs ctx blocks
  let frame := { planFrame ctx blocks with
    physical := isPhysicalAllocated ctx blocks
    varArgs := if isVarArg ctx blocks then some (VarArgsArea.of nargs) else none }
  -- Entry-block arguments are the function arguments; the first `maxRegArgs`
  -- live in the RISC-V integer argument registers a0-a7 (x10-x17). Declare
  -- them as MIR liveins so the register allocator keeps them there.
  IO.println "---"
  IO.println s!"name:            {yamlName name}"
  -- Without it, the MIR parser gives the function alignment 1, which a function
  -- in a section of its own then has in the object file. 4 is what `llc` itself
  -- uses without the C extension, which the stub's target features disable.
  IO.println "alignment:       4"
  IO.println "tracksRegLiveness: true"
  if numLiveIns frame nargs != 0 then
    IO.println "liveins:"
    for i in 0...numLiveIns frame nargs do
      IO.println s!"  - \{ reg: '$x{10 + i}' }"
  -- A call's `ADJCALLSTACKDOWN`/`ADJCALLSTACKUP` must be announced here: the
  -- machine verifier rejects them otherwise, and prologue/epilogue insertion
  -- relies on `hasCalls` to save and restore `ra`.
  if !(calls ctx blocks).isEmpty then
    IO.println "frameInfo:"
    IO.println "  adjustsStack:    true"
    IO.println "  hasCalls:        true"
  -- The remaining arguments are passed on the stack: argument `maxRegArgs + k`
  -- is the 8-byte slot at offset `8 * k` from the incoming `sp`, which LLVM
  -- models as the immutable `fixedStack` object `k`.
  -- A variadic function's varargs area comes first (see `VarArgsArea`).
  let varArgObjects := (frame.varArgs.map (·.objects)).getD #[]
  if nargs > maxRegArgs || !varArgObjects.isEmpty then
    IO.println "fixedStack:"
    for h : k in 0...varArgObjects.size do
      let (offset, size) := varArgObjects[k]
      IO.println s!"  - \{ id: {k}, offset: {offset}, size: {size}, alignment: {fixedStackAlign offset}, isImmutable: true }"
    for k in 0...nargs - maxRegArgs do
      IO.println s!"  - \{ id: {frame.fixedStackBase + k}, offset: {8 * k}, size: 8, alignment: {stackArgAlign k}, isImmutable: true }"
  -- One `stack` object per alloca, then one 8-byte `spill-slot` per spill slot.
  -- `llc` derives the frame's size and maximum alignment from these.
  if !frame.objects.isEmpty || frame.spillSlots != 0 then
    IO.println "stack:"
    for k in 0...frame.objects.size do
      let (size, alignment) := frame.objects[k]!
      IO.println s!"  - \{ id: {k}, size: {size}, alignment: {alignment} }"
    for k in 0...frame.spillSlots do
      IO.println s!"  - \{ id: {frame.objects.size + k}, type: spill-slot, size: 8, alignment: 8 }"
  -- Prologue and epilogue insertion makes room for the varargs save area.
  if let some va := frame.varArgs then
    IO.println "machineFunctionInfo:"
    IO.println "  varArgsFrameIndex: -1"
    IO.println s!"  varArgsSaveSize: {va.saveSize}"
  IO.println "body:             |"
  for bi in 0...blocks.size do
    if bi != 0 then IO.println ""
    emitBlock ctx frame blocks plan.split plan.preds bi
  for tr in plan.tramps do
    IO.println ""
    emitTrampoline tr.1 tr.2
  IO.println "..."

/-- The LLVM IR spelling of a first-class type, for the types we print.
    Structs with known bodies, including identified structs, are printed inline:
    the stub IR only needs their layout, and machine operands use opaque pointers. -/
partial def llvmType? : Attribute → Option String
  | .integerType t => some s!"i{t.bitwidth}"
  | .llvmPointerType _ => some "ptr"
  | .llvmArrayType t => do return s!"[{t.size} x {← llvmType? t.type}]"
  | .llvmStructType t => do
    let fields ← t.body.mapM llvmType?
    let body := "{ " ++ String.intercalate ", " fields.toList ++ " }"
    return if t.packed then "<" ++ body ++ ">" else body
  | _ => none

/-- Aggregate updates stay structured until emission. A persistent map shares unchanged
    fields between SSA values; the base supplies untouched zero/undef/poison elements. -/
private inductive InitializerValue where
  | atom (text : String)
  | bytes (value : ByteArray)
  | aggregate (base : InitializerValue) (fields : Std.TreeMap.Raw Nat InitializerValue)
  deriving Inhabited

private def initializerElementType? (type : Attribute) (index : Nat) : Option Attribute :=
  match type with
  | .llvmArrayType t => if index < t.size then some t.type else none
  | .llvmStructType t => t.body[index]?
  | _ => none

private partial def InitializerValue.element? (value : InitializerValue) (index : Nat) :
    Option InitializerValue :=
  match value with
  | .atom text =>
    if ["zeroinitializer", "undef", "poison"].contains text then some value else none
  | .bytes data => do return .atom (toString (← data[index]?).toNat)
  | .aggregate base fields => fields.get? index |>.orElse fun _ => base.element? index

private partial def InitializerValue.render? (value : InitializerValue) (type : Attribute) :
    Option String := do
  match value with
  | .atom text => return text
  | .bytes data => return "c" ++ llvmQuoted data
  | .aggregate .. =>
    let (count, left, right) ← match type with
      | .llvmArrayType t => some (t.size, "[", "]")
      | .llvmStructType t =>
        some (t.body.size, if t.packed then "<{ " else "{ ", if t.packed then " }>" else " }")
      | _ => none
    let mut elements := #[]
    for i in 0...count do
      let elemType ← initializerElementType? type i
      let elem ← value.element? i
      elements := elements.push ((← llvmType? elemType) ++ " " ++ (← elem.render? elemType))
    return left ++ String.intercalate ", " elements.toList ++ right

private structure InitializerConstant where
  type : Attribute
  value : InitializerValue

private def InitializerConstant.typed (c : InitializerConstant) : Except String String := do
  let some type := llvmType? c.type | throw s!"unsupported initializer type {c.type}"
  let some value := c.value.render? c.type | throw "cannot print initializer constant"
  return type ++ " " ++ value

/-- Rebuild nested integer arrays once, keeping their elements available for aggregate ops. -/
private partial def integerArrayInitializer? (type : Attribute) (values : Array Int)
    (index : Nat := 0) : Option (InitializerValue × Nat) := do
  match type with
  | .integerType _ => return (.atom (toString (← values[index]?)), index + 1)
  | .llvmArrayType t =>
    let mut index := index
    let mut fields := {}
    for i in 0...t.size do
      let (value, next) ← integerArrayInitializer? t.type values index
      fields := fields.insert i value
      index := next
    return (.aggregate (.atom "undef") fields, index)
  | _ => none

/-- Attribute constants use the same representation in globals and initializer regions. -/
private def attributeInitializer? (value type : Attribute) : Option InitializerValue := do
  match value, type with
  | .integerAttr a, .integerType t =>
    guard (a.type == t)
    return .atom (toString a.value)
  | .stringAttr str, .llvmArrayType { type := .integerType { bitwidth := 8, .. }, size } =>
    guard (str.value.size == size)
    return .bytes str.value
  | .denseElementsAttr attr, type =>
    let values ← attr.parseIntegerArray? type
    if values.all (· == 0) then return .atom "zeroinitializer"
    let (init, _) ← integerArrayInitializer? type values
    return init
  | _, _ => none

/-- LLVM no longer has insertvalue/extractvalue constant expressions. Resolve their
    index paths here, preserving all fields not overwritten by an insertion. -/
private def InitializerConstant.extract (c : InitializerConstant) :
    List Int → Except String InitializerConstant
  | [] => pure c
  | index :: rest => do
    if index < 0 then throw s!"negative aggregate index {index}"
    let some type := initializerElementType? c.type index.toNat
      | throw s!"aggregate index {index} out of bounds for {c.type}"
    let some value := c.value.element? index.toNat | throw "expected aggregate constant"
    extract { type, value } rest

private def InitializerConstant.insert (c replacement : InitializerConstant) :
    List Int → Except String InitializerConstant
  | [] => do
    if c.type != replacement.type then throw "insertvalue element type mismatch"
    return replacement
  | index :: rest => do
    let child ← c.extract [index]
    let updated ← child.insert replacement rest
    let (base, fields) := match c.value with
      | .aggregate base fields => (base, fields)
      | value => (value, {})
    return { c with value := .aggregate base (fields.insert index.toNat updated.value) }

/-- Emit LLVM constant expressions where they exist; only aggregate operations need
    evaluation here. LLVM's parser and data emitter handle folding, layout and relocations. -/
private def initializerOperation (ctx : IRContext OpCode) (op : OperationPtr)
    (args : Array InitializerConstant) (resultType : Attribute) (symbols : Array String) :
    Except String InitializerValue := do
  match op.getOpType! ctx, args.toList with
  | .llvm .mlir__constant, [] =>
    let attrs := Llvm.toAttrDict .mlir__constant (op.getProperties! ctx Llvm.mlir__constant)
    let some value := attributeInitializer? attrs["value".toUTF8]! resultType
      | throw s!"unsupported initializer value for type {resultType}"
    return value
  | .llvm .mlir__zero, [] => return .atom "zeroinitializer"
  | .llvm .mlir__undef, [] => return .atom "undef"
  | .llvm .mlir__poison, [] => return .atom "poison"
  | .llvm .mlir__addressof, [] =>
    let .llvmPointerType _ := resultType | throw "expected pointer type"
    let name := symbolName (op.getProperties! ctx Llvm.mlir__addressof).global_name
    if !symbols.contains name then throw s!"unknown symbol {llvmSymbol name}"
    return .atom (llvmSymbol name)
  | .llvm .getelementptr, base :: _ =>
    let props := op.getProperties! ctx Llvm.getelementptr
    let some elemType := llvmType? props.elem_type.val
      | throw s!"unsupported GEP element type {props.elem_type.val}"
    let mut operands := #[← base.typed]
    let mut next := 1
    for index in props.rawConstantIndices.values do
      if index == -2147483648 then
        let some arg := args[next]? | throw "missing GEP index operand"
        operands := operands.push (← arg.typed)
        next := next + 1
      else
        operands := operands.push s!"i32 {index}"
    if next != args.size then throw "unexpected GEP index operand"
    let flags := props.noWrapFlags.value.toNat
    if props.noWrapFlags.value < 0 || flags > 7 then throw "unsupported GEP flags"
    let nowrap := (if flags &&& 1 != 0 then " inbounds"
      else if flags &&& 2 != 0 then " nusw" else "") ++
      (if flags &&& 4 != 0 then " nuw" else "")
    return .atom s!"getelementptr{nowrap} ({elemType}, {String.intercalate ", " operands.toList})"
  | .llvm .ptrtoint, [arg] | .llvm .inttoptr, [arg] | .llvm .bitcast, [arg]
  | .llvm .trunc, [arg] =>
    if op.getOpType! ctx == .llvm .trunc then
      let flags := op.getProperties! ctx Llvm.trunc
      if flags.nsw || flags.nuw then throw "trunc constant expressions cannot carry overflow flags"
    let some type := llvmType? resultType | throw s!"unsupported cast type {resultType}"
    let name := ((opName ctx op).drop 5).toString
    return .atom s!"{name} ({← arg.typed} to {type})"
  | .llvm .add, [lhs, rhs] | .llvm .sub, [lhs, rhs] | .llvm .xor, [lhs, rhs] =>
    let flags := match op.getOpType! ctx with
      | .llvm .add => some (op.getProperties! ctx Llvm.add)
      | .llvm .sub => some (op.getProperties! ctx Llvm.sub)
      | _ => none
    let nowrap := match flags with
      | some f => (if f.nuw then " nuw" else "") ++ (if f.nsw then " nsw" else "")
      | none => ""
    let name := ((opName ctx op).drop 5).toString
    return .atom s!"{name}{nowrap} ({← lhs.typed}, {← rhs.typed})"
  | .llvm .insertvalue, [container, value] =>
    let position := (op.getProperties! ctx Llvm.insertvalue).position.values.toList
    return (← container.insert value position).value
  | .llvm .extractvalue, [container] =>
    let position := (op.getProperties! ctx Llvm.extractvalue).position.values.toList
    let result ← container.extract position
    if result.type != resultType then throw "extractvalue result type mismatch"
    return result.value
  | _, _ => throw "unsupported initializer operation or operands"

/-- Translate a single-block initializer to a constant. Symbol addresses refer to the
    module inventory, never to the referenced global's initializer. -/
private def regionInitializer (ctx : IRContext OpCode) (global : OperationPtr)
    (type : Attribute) (symbols : Array String) : Except String (Option String) := do
  let some block := (global.getRegion! ctx 0).getFirstBlock! ctx | return none
  if (block.getNextBlock! ctx).isSome || block.getNumArguments! ctx != 0 then
    throw "initializer must have one block with no arguments"
  let mut values : Std.HashMap ValuePtr InitializerConstant := {}
  for op in collectOps ctx (block.getFirstOp! ctx) do
    let opcode := op.getOpType! ctx
    if opcode == .llvm .return then
      if (op.getNextOp! ctx).isSome || op.getNumOperands! ctx != 1 then
        throw "initializer must end with llvm.return of one constant"
      let some value := values[op.getOperand! ctx 0]?
        | throw "llvm.return: expected an initializer constant"
      if value.type != type then
        throw s!"llvm.return: initializer type {value.type} does not match global type {type}"
      let some text := value.value.render? type | throw "cannot print initializer constant"
      return some text
    if op.getNumResults! ctx != 1 then
      throw s!"{opName ctx op}: expected one initializer result"
    let resultType := ((op.getResultTypes! ctx)[0]!).val
    if (llvmType? resultType).isNone then
      throw s!"{opName ctx op}: unsupported initializer type {resultType}"
    let args ← (op.getOperands! ctx).mapM fun operand =>
      match values[operand]? with
      | some value => pure value
      | none => throw s!"{opName ctx op}: expected an initializer constant operand"
    let value ← (initializerOperation ctx op args resultType symbols).mapError
      (fun e => s!"{opName ctx op}: {e}")
    values := values.insert (.opResult (op.getResult 0)) { type := resultType, value }
  throw "initializer must end with llvm.return of one constant"

/-- Print a global in the embedded IR module, leaving data emission to LLVM.
    Unsupported initializers are errors, so definitions cannot silently disappear. -/
def printGlobal (ctx : IRContext OpCode) (op : OperationPtr) (symbols : Array String) :
    IO Unit := do
  let props := op.getProperties! ctx Llvm.mlir__global
  let name := llvmSymbol (String.fromUTF8! props.sym_name.value)
  if props.isThreadLocal then
    throw (IO.userError s!"global {name}: thread-local globals are unsupported")
  if props.linkage.value == "extern_weak" then
    throw (IO.userError s!"global {name}: extern_weak globals are unsupported")
  let some type := llvmType? props.global_type.val
    | throw (IO.userError s!"global {name}: unsupported type {props.global_type.val}")
  let init? ← match props.value with
    | some value => do
      let some init := attributeInitializer? value props.global_type.val
        | throw (IO.userError s!"global {name}: unsupported initializer value for type {type}")
      let some text := init.render? props.global_type.val
        | throw (IO.userError s!"global {name}: cannot print initializer constant")
      pure (some text)
    | none =>
      match regionInitializer ctx op props.global_type.val symbols with
      | .ok init => pure init
      | .error e => throw (IO.userError s!"global {name}: {e}")
  let kind := if props.constant then "constant" else "global"
  let align := match props.alignment with
    | some a => s!", align {a.value}"
    | none => ""
  let sectionSuffix := match sectionName? props.extra with
    | some s => ", " ++ s
    | none => ""
  match init? with
  | some init =>
    IO.println s!"  {name} = {symbolKeywords props.linkage.value props.extra}{kind} {type} {init}{sectionSuffix}{align}"
  | none =>
    IO.println s!"  {name} = external {symbolKeywords "external" props.extra}{kind} {type}{sectionSuffix}{align}"

/-- Print a full MIR module for the given function-like and global ops: a stub
    IR module, then one MIR document per function with a body.  The stub defines
    those functions and globals and declares every direct callee or `riscv.la`
    target defined nowhere else, since the MIR parser resolves each `@sym`
    against the IR module. Every function is checked with `checkFunction` before
    anything is printed; a failed check or an untranslatable operation throws. -/
def printMIR (ctx : IRContext OpCode) (funcOps globalOps : Array OperationPtr) :
    IO Unit := do
  for op in funcOps do
    let some funcOp := FunctionOp.of? op ctx | continue
    if let .error e := checkFunction ctx funcOp (reachableBlocks ctx funcOp) then
      throw (IO.userError s!"function {llvmSymbol (String.fromUTF8! funcOp.getSymName.value)}: {e}")
  let funcs := funcOps.filterMap fun op => do
    let funcOp ← FunctionOp.of? op ctx
    if funcOp.isExternal then
      none
    else
      pure (String.fromUTF8! funcOp.getSymName.value, reachableBlocks ctx funcOp)
  -- Symbol properties reach the object file only through the stub IR module, so
  -- each stub carries its function's linkage, visibility, section and alignment.
  let keywords : Std.HashMap String (String × String) := funcOps.foldl (init := {}) fun m op =>
    match FunctionOp.of? op ctx with
    | some funcOp => m.insert (String.fromUTF8! funcOp.getSymName.value) (functionKeywords ctx op)
    | none => m
  let globals := globalOps.map fun op =>
    String.fromUTF8! (op.getProperties! ctx Llvm.mlir__global).sym_name.value
  let defined := funcs.map (·.1) ++ globals
  -- Keep declarations even when their only use is in an initializer. As with
  -- direct callees, these need only a stub signature: references are opaque pointers.
  let mut externs := funcOps.filterMap fun op => do
    let funcOp ← FunctionOp.of? op ctx
    if funcOp.isExternal then some (String.fromUTF8! funcOp.getSymName.value) else none
  let symbols := defined ++ externs
  for (_, blocks) in funcs do
    for c in (calls ctx blocks).filterMap (callee? ctx) ++ laSymbols ctx blocks do
      if !defined.contains c && !externs.contains c then
        externs := externs.push c
  IO.println "--- |"
  IO.println "  target triple = \"riscv64-unknown-linux-gnu\""
  for op in globalOps do
    printGlobal ctx op symbols
  for (name, blocks) in funcs do
    let params := String.intercalate ", "
      ((List.range (numArgs ctx blocks)).map (fun i => s!"i64 %a{i}") ++
        if isVarArg ctx blocks then ["..."] else [])
    let (before, after) := keywords.getD name ("", "")
    IO.println s!"  define {before}i64 {llvmSymbol name}({params}) #0{after} \{"
    IO.println "    ret i64 0"
    IO.println "  }"
  for name in externs do
    IO.println s!"  declare {(keywords.getD name ("", "")).1}void {llvmSymbol name}()"
  IO.println "  attributes #0 = { \"target-features\"=\"+m,+a,+f,+d,+zicsr,+zifencei,+zba,+zbb,+zbs,+zbc,+zbkb,+zicond,-c\" }"
  IO.println "  !llvm.module.flags = !{!0}"
  IO.println "  !0 = !{i32 1, !\"target-abi\", !\"lp64d\"}"
  IO.println "..."
  for (name, blocks) in funcs do
    try printFunction ctx name blocks
    catch e => throw (IO.userError s!"function {llvmSymbol name}: {e}")

end Veir.MIRPrinter
