module

public import Veir.GlobalOpInfo
public import Veir.Interfaces.FunctionInterfaces
import Veir.ForLean
import Veir.IR.DenseElementsAttr
import Veir.IR.SymbolRef
import Std.Data.TreeMap.Raw.Basic


open Veir

public section

/-!
  # VeIR RISC-V dialect → LLVM pre-register-allocation MIR

  A small, intentionally non-general printer: it takes a module whose function
  bodies have already been lowered to the `riscv` / `riscv_cf` dialects (the
  output of the `isel-*` pipeline) and emits textual MIR with virtual
  registers, suitable for `llc -run-pass=none` / `-start-before=...`.

  The target is riscv64 Linux with the lp64d ABI on rv64g (no C), plus the extensions
  used by instruction selection. Keep it in sync with `Tools/riscv_target.py`.

  Anything that is not fully lowered is rejected with an error rather than
  printed (see `checkFunction`): every function body must consist of `riscv`,
  `riscv_cf`, `rv64` and `riscv_stack` operations on `!riscv.reg` values, inside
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
-/

namespace Veir.MIRPrinter

/-- Snapshot a sibling chain without losing its allocation certificates. -/
def collectCertifiedOps (ctx : IRContext OpCode) (first : Option OperationPtr)
    (hfirst : first.maybe OperationPtr.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Array {op : OperationPtr // op.InBounds ctx} := Id.run do
  let mut result := #[]
  let mut current : {next : Option OperationPtr // next.maybe OperationPtr.InBounds ctx} :=
    ⟨first, hfirst⟩
  while hc : current.val.isSome do
    let op := current.val.get hc
    have hop : op.InBounds ctx := by grind
    result := result.push ⟨op, hop⟩
    current := ⟨op.getNextOp ctx hop, by grind⟩
  return result

/-- Snapshot a block chain while retaining the allocation evidence of its links. -/
def collectCertifiedBlocks (ctx : IRContext OpCode) (first : Option BlockPtr)
    (hfirst : first.maybe BlockPtr.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Array {block : BlockPtr // block.InBounds ctx} := Id.run do
  let mut result := #[]
  let mut current : {next : Option BlockPtr // next.maybe BlockPtr.InBounds ctx} :=
    ⟨first, hfirst⟩
  while hc : current.val.isSome do
    let block := current.val.get hc
    have hb : block.InBounds ctx := by grind
    result := result.push ⟨block, hb⟩
    current := ⟨block.getNextBlock ctx hb, by grind⟩
  return result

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

/-- Virtual-register name for an op's `i`-th result: `%v<opId>`, with a
    `_<i>` suffix for results after the first (e.g. of a multi-result call). -/
def resultVreg (opId i : Nat) : String :=
  if i == 0 then s!"%v{opId}" else s!"%v{opId}_{i}"

/-- Virtual-register name for a value: `resultVreg` for op results,
    `%arg<blockId>_<i>` for block arguments. -/
def vreg (_ctx : IRContext OpCode) (v : ValuePtr) : String :=
  match v with
  | .opResult rp => resultVreg rp.op.id rp.index
  | .blockArgument bp => s!"%arg{bp.block.id}_{bp.index}"

/-- The integer `value` property of an op (immediate operations), if present. -/
def immValue? (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : Option Int :=
  let opType := op.getOpType ctx
  let d := Properties.toAttrDict opType (op.getProperties ctx opType)
  match d["value".toUTF8]? with
  | some (.integerAttr a) => some a.value
  | _ => none

/-- Whether an op carries the optional `volatile_` unit property. -/
def isVolatile (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : Bool :=
  let opType := op.getOpType ctx
  let d := Properties.toAttrDict opType (op.getProperties ctx opType)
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
def segments? (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : Option (Array Int) :=
  let opType := op.getOpType ctx
  let d := Properties.toAttrDict opType (op.getProperties ctx opType)
  match d["operandSegmentSizes".toUTF8]? with
  | some (.denseArrayAttr a) => some a.values
  | _ => none

/-- All operands of `op` as an array. -/
def getOperands (ctx : IRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx := by grind) : Array ValuePtr :=
  op.getOperands ctx hop

/-- The terminator (last op) of a block, given its first op. -/
def lastOp (ctx : IRContext OpCode) (op : OperationPtr)
    (hop : op.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    {last : OperationPtr // last.InBounds ctx} :=
  letI : Inhabited {last : OperationPtr // last.InBounds ctx} := ⟨⟨op, hop⟩⟩
  Id.run do
    let mut current : {last : OperationPtr // last.InBounds ctx} := ⟨op, hop⟩
    while hn : (current.val.getNextOp ctx current.property).isSome do
      let next := (current.val.getNextOp ctx current.property).get hn
      current := ⟨next, by grind⟩
    return current

/-- Operations of a block, in order. -/
def collectOps (ctx : IRContext OpCode) (op : Option OperationPtr)
    (hop : op.maybe OperationPtr.InBounds ctx) (hctx : ctx.FieldsInBounds) : Array OperationPtr :=
  (collectCertifiedOps ctx op hop hctx).map Subtype.val

@[grind →]
theorem collectOps_inBounds {ctx : IRContext OpCode} {first : Option OperationPtr}
    {hfirst : first.maybe OperationPtr.InBounds ctx} {hctx : ctx.FieldsInBounds}
    (hmem : op ∈ collectOps ctx first hfirst hctx) : op.InBounds ctx := by
  simp only [collectOps, Array.mem_map] at hmem
  obtain ⟨certified, _, rfl⟩ := hmem
  exact certified.property


/-- The `(size, alignment)` in bytes of a `riscv_stack.alloca`, if `op` is one. -/
def allocaShape? (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : Option (Int × Int) :=
  let opType := op.getOpType ctx
  let d := Properties.toAttrDict opType (op.getProperties ctx opType)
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

/-- Assign a frame index to every alloca in `blocks` and decide which of them
    fold into their accesses. -/
def planFrame (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) (hctx : ctx.FieldsInBounds) : Frame := Id.run do
  let mut fi : Std.HashMap Nat Nat := {}
  let mut objects : Array (Int × Int) := #[]
  let mut escaped : List Nat := []
  for hmem : b in blocks do
    have hb := hblocks b hmem
    for hmemOp : op in collectOps ctx (b.getFirstOp ctx hb) (by grind) hctx do
      have hop : op.InBounds ctx := collectOps_inBounds hmemOp
      match allocaShape? ctx op with
      | some shape =>
        fi := fi.insert op.id objects.size
        objects := objects.push shape
      | none => pure ()
      let opType := op.getOpType ctx
      for hi : i in 0...(op.getNumOperands ctx hop) do
        have hindex : i < op.getNumOperands ctx hop := by grind
        let operand := op.getOperand ctx i hop hindex
        have hoperand : operand.InBounds ctx := OperationPtr.getOperand_inBounds hctx hop hindex
        match hvalue : operand with
        | .opResult rp =>
          let owner := rp.op
          if !isFrameBaseOperand opType i && (allocaShape? ctx owner).isSome then
            escaped := owner.id :: escaped
        | _ => pure ()
  return {
    fi := fi,
    objects := objects,
    folded := fi.toList.map (·.1) |>.filter (!escaped.contains ·)
  }

/-- Operand text for a value: a folded alloca names its frame object directly,
    anything else names its virtual register. -/
def operandOf (ctx : IRContext OpCode) (fr : Frame) (v : ValuePtr) : String :=
  match v with
  | .opResult rp =>
    let owner := rp.op
    if fr.folded.contains owner.id then s!"%stack.{fr.fi[owner.id]!}" else vreg ctx v
  | _ => vreg ctx v

/-- Index of the block with the given id within `blocks`. -/
def bbOf (blocks : Array BlockPtr) (id : Nat) : Nat := Id.run do
  for i in 0...blocks.size do
    if (blocks[i]!).id == id then return i
  return 0

/-- Successor block ids of a block (via its terminator). -/
def succIds (ctx : IRContext OpCode) (b : BlockPtr)
    (hb : b.InBounds ctx) (hctx : ctx.FieldsInBounds) : List Nat :=
  match hfirst : b.getFirstOp ctx hb with
  | none => []
  | some f =>
    let ⟨term, hterm⟩ := lastOp ctx f (by grind) hctx
    (term.getSuccessors ctx hterm).toList.map (·.id)

/-- Block ids reachable from the entry, via a worklist over successors. -/
partial def reachable (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (work : List Nat) (hblocks : ∀ b ∈ blocks, b.InBounds ctx)
    (hctx : ctx.FieldsInBounds) (seen : List Nat := []) : List Nat :=
  match work with
  | [] => seen
  | id :: rest =>
    if seen.contains id then reachable ctx blocks rest hblocks hctx seen
    else
      match hlookup : blocks[bbOf blocks id]? with
      | none => reachable ctx blocks rest hblocks hctx (id :: seen)
      | some b =>
        reachable ctx blocks (succIds ctx b (by grind) hctx ++ rest)
          hblocks hctx (id :: seen)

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
def succArgs (ctx : IRContext OpCode) (term : OperationPtr) (hop : term.InBounds ctx := by grind) : Array (Array ValuePtr) := Id.run do
  let nsucc := term.getNumSuccessors ctx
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

def planEdges (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) (hctx : ctx.FieldsInBounds) : EdgePlan := Id.run do
  let n := blocks.size
  -- Pass 1: assign trampoline indices to degenerate branches with differing args.
  let mut split : Array (Option (Nat × Nat)) := #[]
  for _ in 0...n do
    split := split.push none
  let mut tramps : Array (Nat × Nat) := #[]
  let mut trampEdges : Array (Nat × Nat × Array ValuePtr) := #[]
  let mut nextIdx := n
  for hbi : bi in 0...n do
    have hi : bi < blocks.size := by grind
    have hb := hblocks blocks[bi] (Array.getElem_mem hi)
    match hfirst : blocks[bi].getFirstOp ctx hb with
    | none => pure ()
    | some f =>
      let ⟨term, hterm⟩ := lastOp ctx f (by grind) hctx
      if hArity : term.getNumSuccessors ctx hterm = 2 then
        if (term.getSuccessor ctx 0).id == (term.getSuccessor ctx 1).id then
          let a := succArgs ctx term
          if (a[0]!).map (vreg ctx) != (a[1]!).map (vreg ctx) then
            let s := bbOf blocks (term.getSuccessor ctx 0).id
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
  for hbi : bi in 0...n do
    have hi : bi < blocks.size := by grind
    have hb := hblocks blocks[bi] (Array.getElem_mem hi)
    match hfirst : blocks[bi].getFirstOp ctx hb with
    | none => pure ()
    | some f =>
      match split[bi]! with
      | some _ => pure ()  -- this block's edges flow through its trampolines
      | none =>
        let ⟨term, hterm⟩ := lastOp ctx f (by grind) hctx
        let args := succArgs ctx term
        -- Each target's PHIs need only one input from this predecessor.
        let mut seenTargets : List Nat := []
        for hk : k in 0...term.getNumSuccessors ctx do
          let tid := (term.getSuccessor ctx k).id
          if !seenTargets.contains tid then
            seenTargets := tid :: seenTargets
            let ti := bbOf blocks tid
            preds := preds.set! ti (preds[ti]!.push (bi, args[k]!))
  for e in trampEdges do
    preds := preds.set! e.2.1 (preds[e.2.1]!.push (e.1, e.2.2))
  return { preds := preds, split := split, tramps := tramps }

/-- The decoded callee symbol name of a direct `riscv_cf.call`;
    `none` when indirect. -/
def callee? (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : Option String :=
  let opType := op.getOpType ctx
  let d := Properties.toAttrDict opType (op.getProperties ctx opType)
  match d["callee".toUTF8]? with
  | some (.flatSymbolRefAttr c) => some (symbolName c)
  | _ => none

/-- Register-passed argument and result capacity of the standard calling
    convention: arguments in a0-a7 (x10-x17), results in a0-a1 (x10-x11).
    Further arguments go on the stack, which we lower only for incoming
    arguments, not at call sites. -/
def maxRegArgs : Nat := 8
def maxRegResults : Nat := 2

/-- The MLIR name of `op`'s operation, such as `llvm.call`. -/
def opName (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : String :=
  String.fromUTF8! (IsOpCode.name (op.getOpType ctx))

/-- The error for an operation the printer has no translation for. -/
def unhandled (op : OperationPtr) (ctx : IRContext OpCode) (hop : op.InBounds ctx := by grind) : IO.Error :=
  IO.userError s!"'{opName ctx op}' cannot be printed as MIR"

/-- The alignment of the incoming stack argument slot `k`, at offset `8 * k`
    from the 16-byte aligned incoming `sp`. -/
def stackArgAlign (k : Nat) : Nat :=
  if k % 2 == 0 then 16 else 8

/-- The alignment suffix of the memory operand of a load from stack argument
    slot `k`, which LLVM omits when it equals the access size. -/
def stackArgAlignSuffix (k : Nat) : String :=
  if stackArgAlign k == 8 then "" else s!", align {stackArgAlign k}"

/-- Emit a `riscv_cf.call` the way LLVM's selector does: bracket the call with
    `ADJCALLSTACKDOWN`/`ADJCALLSTACKUP` (no stack arguments, so both are 0),
    copy arguments into a0.., call with the lp64d callee-saved mask, and copy
    results out of a0... Direct targets carry the call relocation flag needed
    by LLVM's object emitter. An indirect target goes through a `gprjalrnonx7`
    copy -- the register class `PseudoCALLIndirect` requires. -/
def emitCall (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr) (hop : op.InBounds ctx := by grind) : IO Unit := do
  let ops := getOperands ctx op
  let callee := callee? ctx op
  -- An indirect call's first operand is the target; the rest are arguments.
  let args := if callee.isSome then ops else ops.extract 1 ops.size
  let nres := op.getNumResults ctx
  if args.size > maxRegArgs || nres > maxRegResults then
    throw (IO.userError
      s!"riscv_cf.call with {args.size} arguments and {nres} results is not supported")
  let target := s!"%t{op.id}"
  if callee.isNone then
    IO.println s!"    {target}:gprjalrnonx7 = COPY {operandOf ctx fr (ops[0]!)}"
  IO.println "    ADJCALLSTACKDOWN 0, 0, implicit-def dead $x2, implicit $x2"
  for i in 0...args.size do
    IO.println s!"    $x{10 + i} = COPY {operandOf ctx fr (args[i]!)}"
  let uses := (List.range args.size).map (fun i => s!", implicit $x{10 + i}")
  let defs := (List.range nres).map (fun i => s!", implicit-def $x{10 + i}")
  let call := match callee with
    | some c => s!"PseudoCALL target-flags(riscv-call) {llvmSymbol c}"
    | none => s!"PseudoCALLIndirect {target}"
  IO.println (s!"    {call}, csr_ilp32d_lp64d, implicit-def dead $x1" ++
    String.join uses ++ ", implicit-def $x2" ++ String.join defs)
  IO.println "    ADJCALLSTACKUP 0, 0, implicit-def dead $x2, implicit $x2"
  for i in 0...nres do
    IO.println s!"    {resultVreg op.id i}:gpr = COPY $x{10 + i}"

/-- Emit a return: copy the returned values into a0.. and `PseudoRET`. -/
def emitReturn (ctx : IRContext OpCode) (fr : Frame) (ops : Array ValuePtr) : IO Unit := do
  if ops.size > maxRegResults then
    throw (IO.userError s!"returning {ops.size} values is not supported")
  for i in 0...ops.size do
    IO.println s!"    $x{10 + i} = COPY {operandOf ctx fr (ops[i]!)}"
  let uses := (List.range ops.size).map (fun i => s!" implicit $x{10 + i}")
  IO.println ("    PseudoRET" ++ String.intercalate "," uses)

/-- Emit a single non-terminator operation. -/
def emitRegular (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr)
    (hop : op.InBounds ctx := by grind) : IO Unit := do
  let opType := op.getOpType ctx
  let ops := getOperands ctx op
  let res := s!"%v{op.id}:gpr"
  let v := fun (i : Nat) => operandOf ctx fr (ops[i]!)
  let imm := (immValue? ctx op).getD 0
  let volatile_ := isVolatile ctx op
  match hType : opType with
  | .riscv rop =>
    match hRiscv : rop with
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
      let props := op.getProperties ctx Riscv.la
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
    match (op.getResultTypes ctx)[0]?.bind (physRegName? ·.val) with
    | some name => IO.println s!"    {res} = COPY {name}"
    | none => throw (unhandled op ctx)
  -- A stack object is declared in the `stack` section, not by an instruction.
  -- When it folds, its accesses name it and nothing is emitted here; otherwise
  -- its address has to reach a register.
  | .riscv_stack .alloca =>
    if fr.folded.contains op.id then pure ()
    else IO.println s!"    {res} = ADDI %stack.{fr.fi[op.id]!}, 0"
  | .riscv_cf .call => emitCall ctx fr op
  | _ => throw (unhandled op ctx)

/-- Emit a terminator operation (branch / return).  `lsuccs` gives the lowered
    successor block index for each successor position (trampolines when split). -/
def emitTerminator (ctx : IRContext OpCode) (fr : Frame) (op : OperationPtr)
    (lsuccs : Array Nat) (hop : op.InBounds ctx := by grind) : IO Unit := do
  let opType := op.getOpType ctx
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
    (lsuccs : Array Nat) (hctx : ctx.FieldsInBounds)
    (hop : op.InBounds ctx := by grind) : IO Unit := do
  match hnext : op.getNextOp ctx hop with
  | some n =>
    emitRegular ctx fr op hop
    emitOps ctx fr n lsuccs hctx (by grind)
  | none =>
    emitTerminator ctx fr op lsuccs

/-- The lowered successor block indices for a real block, in successor order
    (the trampoline pair when the block's branch is edge-split). -/
def loweredSuccs (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (split : Array (Option (Nat × Nat))) (bi : Nat) (term : OperationPtr) (hop : term.InBounds ctx := by grind) : Array Nat :=
  match split[bi]! with
  | some (t0, t1) => #[t0, t1]
  | none => Id.run do
    let mut r := #[]
    for hk : k in 0...term.getNumSuccessors ctx do
      r := r.push (bbOf blocks (term.getSuccessor ctx k).id)
    return r

/-- Emit one real basic block: label, successors, PHIs, then instructions. -/
def emitBlock (ctx : IRContext OpCode) (fr : Frame) (blocks : Array BlockPtr)
    (split : Array (Option (Nat × Nat)))
    (preds : Array (Array (Nat × Array ValuePtr))) (bi : Nat)
    (hbi : bi < blocks.size) (hblocks : ∀ b ∈ blocks, b.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : IO Unit := do
  let b := blocks[bi]
  have hb : b.InBounds ctx := hblocks b (Array.getElem_mem hbi)
  IO.println s!"  bb.{bi}:"
  match hfirst : b.getFirstOp ctx hb with
  | none => pure ()
  | some f =>
    let ⟨term, hterm⟩ := lastOp ctx f (by grind) hctx
    let lsuccs := loweredSuccs ctx blocks split bi term
    -- Successors line: distinct lowered successor indices, in order. UNIMP
    -- is not an LLVM barrier, so its empty list must be explicit to prevent
    -- the MIR parser from inferring a fallthrough edge to the next block.
    if !lsuccs.isEmpty || term.getOpType ctx == .riscv_cf .unreachable then
      let mut sis : List Nat := []
      for si in lsuccs do
        if !sis.contains si then sis := sis ++ [si]
      let parts := sis.map (fun si => s!"%bb.{si}")
      IO.println s!"    successors: {String.intercalate ", " parts}"
    -- Non-entry block arguments become PHIs.
    let np := b.getNumArguments ctx
    if np != 0 then
      let plist := preds[bi]!
      -- A block with no predecessors is the entry block, so its arguments are
      -- the function arguments: per the standard calling convention, the first
      -- `maxRegArgs` arrive in the integer argument registers (a0-a7 =
      -- x10-x17) and the rest in the caller's outgoing argument area, so the
      -- allocated code is actually callable from ABI-conforming code.
      if plist.size == 0 then
        let regs := (List.range (min np maxRegArgs)).map (fun i => s!"$x{10 + i}")
        IO.println s!"    liveins: {String.intercalate ", " regs}"
      for ai in 0...np do
        let name := s!"%arg{b.id}_{ai}"
        if plist.size == 0 then
          if ai < maxRegArgs then
            IO.println s!"    {name}:gpr = COPY $x{10 + ai}"
          else
            let k := ai - maxRegArgs
            IO.println s!"    {name}:gpr = LD %fixed-stack.{k}, 0 :: (load (s64) from %fixed-stack.{k}{stackArgAlignSuffix k})"
        else
          let parts := plist.toList.map
            (fun (pbi, vals) => s!"{operandOf ctx fr (vals[ai]!)}, %bb.{pbi}")
          IO.println s!"    {name}:gpr = PHI {String.intercalate ", " parts}"
    emitOps ctx fr f lsuccs hctx (by grind)

/-- Emit a trampoline block: an unconditional jump to its target. -/
def emitTrampoline (t : Nat) (s : Nat) : IO Unit := do
  IO.println s!"  bb.{t}:"
  IO.println s!"    successors: %bb.{s}"
  IO.println s!"    PseudoBR %bb.{s}"

/-- The blocks of a function body reachable from its entry, in order.  A real
    codegen prunes the unreachable ones, and they break MIR liveness (their
    values aren't dominated by any real path). -/
def reachableBlocks (ctx : IRContext OpCode) {op : OperationPtr} (funcOp : FunctionOp ctx op)
    (hctx : ctx.FieldsInBounds := by grind) :
    {blocks : Array BlockPtr // ∀ b ∈ blocks, b.InBounds ctx} :=
  let all := collectCertifiedBlocks ctx (funcOp.getEntryBlock? hctx)
    (by
      simp only [Option.maybe_def]
      intro block hentry
      exact funcOp.getEntryBlock?_inBounds hctx funcOp.inBounds hentry) hctx
  let allBlocks := all.map Subtype.val
  let reach :=
    if allBlocks.isEmpty then []
    else reachable ctx allBlocks [(allBlocks[0]!).id] (by grind) hctx
  let result := all.filter (fun b => reach.contains b.val.id)
  ⟨result.map Subtype.val, by
    intro b hb
    obtain ⟨block, _, rfl⟩ := Array.mem_map.mp hb
    exact block.property⟩

/-- Whether `op` is a function-like op with a body (as opposed to declaring an
    external function). -/
def hasBody (ctx : IRContext OpCode) (op : OperationPtr) (hop : op.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Bool :=
  match FunctionOp.of? op ctx hop with
  | some funcOp => !funcOp.isExternal
  | none => false

/-- The `riscv_cf.call` ops in `blocks`. -/
def calls (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    Array {op : OperationPtr // op.InBounds ctx} :=
  blocks.attach.flatMap fun ⟨b, hmem⟩ =>
    (collectCertifiedOps ctx (b.getFirstOp ctx (hblocks b hmem)) (by grind) hctx).filter
      (fun op => op.val.getOpType ctx op.property == .riscv_cf .call)

/-- The decoded symbols named by the `riscv.la` ops in `blocks`. -/
def laSymbols (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) (hctx : ctx.FieldsInBounds) : Array String :=
  blocks.attach.flatMap fun ⟨b, hmem⟩ =>
    (collectCertifiedOps ctx (b.getFirstOp ctx (hblocks b hmem)) (by grind) hctx).filterMap fun op =>
      if hCode : op.val.getOpType ctx op.property = .riscv .la then
        some (symbolName (op.val.getProperties ctx Riscv.la).symbol)
      else none

/-- The number of arguments of the function whose reachable blocks are `blocks`:
    its entry block's arguments. -/
def numArgs (ctx : IRContext OpCode) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) : Nat :=
  match hb : blocks[0]? with
  | some b => b.getNumArguments ctx (by grind)
  | none => 0

/-- Whether a value of type `t` lives in a RISC-V register, as every lowered value does. -/
def isRegType (t : Attribute) : Bool :=
  t matches .registerType _

/--
  Check that the function `op`, whose reachable blocks are `blocks`, is fully lowered:
  it is an `llvm.func` or `riscv_cf.func`, every argument and result is a register, and
  every operation is from `riscv`, `riscv_cf`, `rv64` or `riscv_stack`. Block arguments
  then are registers too, since the verifier matches them to those operations' results.
  Only reachable blocks are checked, since only they are printed. A declaration has no
  blocks, so only its kind is checked: its LLVM types merely name an external symbol.
-/
def checkFunction (ctx : IRContext OpCode) {op : OperationPtr} (funcOp : FunctionOp ctx op)
    (blocks : Array BlockPtr) (hctx : ctx.FieldsInBounds := by grind)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx := by grind) : Except String Unit := do
  let opType := op.getOpType ctx funcOp.inBounds
  if opType != .llvm .func && opType != .riscv_cf .func then
    throw s!"'{opName ctx op funcOp.inBounds}' is not supported; functions must be llvm.func or riscv_cf.func"
  if funcOp.isExternal then return
  for t in funcOp.getArgumentTypes do
    if !isRegType t then throw s!"argument of unlowered type {t}"
  for t in funcOp.getResultTypes do
    if !isRegType t && !(t matches .llvmVoidType _) then
      throw s!"result of unlowered type {t}"
  for hmem : b in blocks do
    have hb := hblocks b hmem
    for certified in collectCertifiedOps ctx (b.getFirstOp ctx hb) (by grind) hctx do
      let o := certified.val
      have ho := certified.property
      match o.getOpType ctx ho with
      | .riscv _ | .riscv_cf _ | .rv64 _ | .riscv_stack _ => pure ()
      | _ => throw s!"unlowered operation '{opName ctx o}'"

/-- Print the MIR document for one function. -/
def printFunction (ctx : IRContext OpCode) (name : String) (blocks : Array BlockPtr)
    (hblocks : ∀ b ∈ blocks, b.InBounds ctx) (hctx : ctx.FieldsInBounds) :
    IO Unit := do
  let plan := planEdges ctx blocks hblocks hctx
  let frame := planFrame ctx blocks hblocks hctx
  -- Entry-block arguments are the function arguments; the first `maxRegArgs`
  -- live in the RISC-V integer argument registers a0-a7 (x10-x17). Declare
  -- them as MIR liveins so the register allocator keeps them there.
  let nargs := numArgs ctx blocks hblocks
  IO.println "---"
  IO.println s!"name:            {yamlName name}"
  IO.println "tracksRegLiveness: true"
  if nargs != 0 then
    IO.println "liveins:"
    for i in 0...min nargs maxRegArgs do
      IO.println s!"  - \{ reg: '$x{10 + i}' }"
  -- A call's `ADJCALLSTACKDOWN`/`ADJCALLSTACKUP` must be announced here: the
  -- machine verifier rejects them otherwise, and prologue/epilogue insertion
  -- relies on `hasCalls` to save and restore `ra`.
  if !(calls ctx blocks hblocks hctx).isEmpty then
    IO.println "frameInfo:"
    IO.println "  adjustsStack:    true"
    IO.println "  hasCalls:        true"
  -- The remaining arguments are passed on the stack: argument `maxRegArgs + k`
  -- is the 8-byte slot at offset `8 * k` from the incoming `sp`, which LLVM
  -- models as the immutable `fixedStack` object `k`.
  if nargs > maxRegArgs then
    IO.println "fixedStack:"
    for k in 0...nargs - maxRegArgs do
      IO.println s!"  - \{ id: {k}, offset: {8 * k}, size: 8, alignment: {stackArgAlign k}, isImmutable: true }"
  -- One `stack` object per alloca.  `llc` derives the frame's size and maximum
  -- alignment from these.
  if !frame.objects.isEmpty then
    IO.println "stack:"
    for k in 0...frame.objects.size do
      let (size, alignment) := frame.objects[k]!
      IO.println s!"  - \{ id: {k}, size: {size}, alignment: {alignment} }"
  IO.println "body:             |"
  for hbi : bi in 0...blocks.size do
    if bi != 0 then IO.println ""
    emitBlock ctx frame blocks plan.split plan.preds bi (by grind) hblocks hctx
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

/-- Dimensions and leaf width of an LLVM integer array (possibly nested). -/
private partial def integerArrayShape? : Attribute → Option (List Nat × Nat)
  | .integerType t => do
    guard (t.bitwidth > 0)
    return ([], t.bitwidth)
  | .llvmArrayType t => do
    let (dims, width) ← integerArrayShape? t.type
    return (t.size :: dims, width)
  | _ => none

private def denseInteger? (text : String) : Option Int := do
  if text == "true" then return 1
  if text == "false" then return 0
  if text.startsWith "0x" then
    let digits := text.toList.drop 2
    guard (!digits.isEmpty)
    let n ← digits.foldlM (fun n c => do return n * 16 + (← Char.hexDigit? c).toNat) 0
    return Int.ofNat n
  text.toInt?

/-- Dense elements are stored as text in VeIR. Check the shape and width before
    reading integer lists, splats, or raw data. -/
private def denseIntegers? (attr : DenseElementsAttr) (type : Attribute) : Option (Array Int) := do
  let (dims, width) ← integerArrayShape? type
  guard (!dims.isEmpty)
  let shape := String.intercalate "x" (dims.map toString ++ [s!"i{width}"])
  let attrType := String.ofList (attr.type.toList.filter (!·.isWhitespace))
  guard (attrType == s!"tensor<{shape}>" || attrType == s!"vector<{shape}>")
  let count := dims.foldl (· * ·) 1
  let text := String.ofList (attr.value.toList.filter (!·.isWhitespace))
  if text.isEmpty then
    guard (count == 0)
    return #[]
  if text.startsWith "\"" then
    return (← DenseElementsAttr.parseRawIntegers? text count width).map Int.ofNat
  let values ← if text.startsWith "[" then do
      let flat := String.ofList (text.toList.filter fun c => c != '[' && c != ']')
      if flat.isEmpty then pure #[]
      else (flat.splitOn ",").toArray.mapM denseInteger?
    else do
      let value ← denseInteger? text
      pure (Array.replicate count value)
  guard (values.size == count)
  guard (values.all fun v => -(2 ^ (width - 1) : Int) ≤ v && v < (2 ^ width : Int))
  return values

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
    let values ← denseIntegers? attr type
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
    (args : Array InitializerConstant) (resultType : Attribute) (symbols : Array String)
    (hop : op.InBounds ctx := by grind) :
    Except String InitializerValue := do
  match hType : op.getOpType ctx, args.toList with
  | .llvm .mlir__constant, [] =>
    let attrs := Llvm.toAttrDict .mlir__constant (op.getProperties ctx Llvm.mlir__constant)
    let some value := attributeInitializer? attrs["value".toUTF8]! resultType
      | throw s!"unsupported initializer value for type {resultType}"
    return value
  | .llvm .mlir__zero, [] => return .atom "zeroinitializer"
  | .llvm .mlir__undef, [] => return .atom "undef"
  | .llvm .mlir__poison, [] => return .atom "poison"
  | .llvm .mlir__addressof, [] =>
    let .llvmPointerType _ := resultType | throw "expected pointer type"
    let name := symbolName (op.getProperties ctx Llvm.mlir__addressof).global_name
    if !symbols.contains name then throw s!"unknown symbol {llvmSymbol name}"
    return .atom (llvmSymbol name)
  | .llvm .getelementptr, base :: _ =>
    let props := op.getProperties ctx Llvm.getelementptr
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
    if hTrunc : op.getOpType ctx = .llvm .trunc then
      let flags := op.getProperties ctx Llvm.trunc
      if flags.nsw || flags.nuw then throw "trunc constant expressions cannot carry overflow flags"
    let some type := llvmType? resultType | throw s!"unsupported cast type {resultType}"
    let name := ((opName ctx op).drop 5).toString
    return .atom s!"{name} ({← arg.typed} to {type})"
  | .llvm .add, [lhs, rhs] | .llvm .sub, [lhs, rhs] | .llvm .xor, [lhs, rhs] =>
    let flags := match hFlag : op.getOpType ctx with
      | .llvm .add => some (op.getProperties ctx Llvm.add)
      | .llvm .sub => some (op.getProperties ctx Llvm.sub)
      | _ => none
    let nowrap := match flags with
      | some f => (if f.nuw then " nuw" else "") ++ (if f.nsw then " nsw" else "")
      | none => ""
    let name := ((opName ctx op).drop 5).toString
    return .atom s!"{name}{nowrap} ({← lhs.typed}, {← rhs.typed})"
  | .llvm .insertvalue, [container, value] =>
    let position := (op.getProperties ctx Llvm.insertvalue).position.values.toList
    return (← container.insert value position).value
  | .llvm .extractvalue, [container] =>
    let position := (op.getProperties ctx Llvm.extractvalue).position.values.toList
    let result ← container.extract position
    if result.type != resultType then throw "extractvalue result type mismatch"
    return result.value
  | _, _ => throw "unsupported initializer operation or operands"

/-- Translate a single-block initializer to a constant. Symbol addresses refer to the
    module inventory, never to the referenced global's initializer. -/
private def regionInitializer (ctx : IRContext OpCode) (global : OperationPtr)
    (type : Attribute) (symbols : Array String) (hglobal : global.InBounds ctx)
    (hctx : ctx.FieldsInBounds) : Except String (Option String) := do
  let some certifiedRegion := (global.getRegions ctx hglobal).attach[0]? | return none
  let region := certifiedRegion.val
  have hregion : region.InBounds ctx :=
    OperationPtr.getRegions_inBounds hctx hglobal certifiedRegion.property
  let some certifiedBlock := (region.getFirstBlock ctx hregion).attach | return none
  let block := certifiedBlock.val
  have hblock : block.InBounds ctx := by
    have hfirst := certifiedBlock.property
    grind [Option.mem_def]
  if (block.getNextBlock ctx).isSome || block.getNumArguments ctx != 0 then
    throw "initializer must have one block with no arguments"
  let mut values : Std.HashMap ValuePtr InitializerConstant := {}
  for certified in collectCertifiedOps ctx (block.getFirstOp ctx hblock) (by grind) hctx do
    let op := certified.val
    have hop := certified.property
    let opcode := op.getOpType ctx
    if opcode == .llvm .return then
      rlet false := (op.getNextOp ctx).isSome || op.getNumOperands ctx != 1 |
        throw "initializer must end with llvm.return of one constant"
      let some value := values[op.getOperand ctx 0]?
        | throw "llvm.return: expected an initializer constant"
      if value.type != type then
        throw s!"llvm.return: initializer type {value.type} does not match global type {type}"
      let some text := value.value.render? type | throw "cannot print initializer constant"
      return some text
    if hresults : op.getNumResults ctx hop ≠ 1 then
      throw s!"{opName ctx op}: expected one initializer result"
    let some resultTypeAttr := (op.getResultTypes ctx hop)[0]?
      | throw s!"{opName ctx op}: expected one initializer result"
    let resultType := resultTypeAttr.val
    if (llvmType? resultType).isNone then
      throw s!"{opName ctx op}: unsupported initializer type {resultType}"
    let args ← (op.getOperands ctx).mapM fun operand =>
      match values[operand]? with
      | some value => pure value
      | none => throw s!"{opName ctx op}: expected an initializer constant operand"
    let value ← (initializerOperation ctx op args resultType symbols).mapError
      (fun e => s!"{opName ctx op}: {e}")
    values := values.insert (.opResult (op.getResult 0)) { type := resultType, value }
  throw "initializer must end with llvm.return of one constant"

/-- Print a global in the embedded IR module, leaving data emission to LLVM.
    Unsupported initializers are errors, so definitions cannot silently disappear. -/
def printGlobal (ctx : IRContext OpCode) (op : OperationPtr) (symbols : Array String)
    (hop : op.InBounds ctx) (hctx : ctx.FieldsInBounds) : IO Unit := do
  rlet .llvm .mlir__global := op.getOpType ctx hop
    | throw (IO.userError "expected an llvm.mlir.global operation")
  let props := op.getProperties ctx Llvm.mlir__global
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
      match regionInitializer ctx op props.global_type.val symbols hop hctx with
      | .ok init => pure init
      | .error e => throw (IO.userError s!"global {name}: {e}")
  let kind := if props.constant then "constant" else "global"
  let align := match props.alignment with
    | some a => s!", align {a.value}"
    | none => ""
  match init? with
  | some init =>
    let linkage := if props.linkage.value == "external" then ""
      else props.linkage.value ++ " "
    IO.println s!"  {name} = {linkage}{kind} {type} {init}{align}"
  | none => IO.println s!"  {name} = external {kind} {type}{align}"

/-- Print a full MIR module for the given function-like and global ops: a stub
    IR module, then one MIR document per function with a body.  The stub defines
    those functions and globals and declares every direct callee or `riscv.la`
    target defined nowhere else, since the MIR parser resolves each `@sym`
    against the IR module. Every function is checked with `checkFunction` before
    anything is printed; a failed check or an untranslatable operation throws. -/
def printMIR (ctx : IRContext OpCode)
    (funcOps globalOps : Array {op : OperationPtr // op.InBounds ctx})
    (hctx : ctx.FieldsInBounds) : IO Unit := do
  for op in funcOps do
    let some funcOp := FunctionOp.of? op.val ctx op.property | continue
    if let .error e := checkFunction ctx funcOp (reachableBlocks ctx funcOp) then
      throw (IO.userError s!"function {llvmSymbol (String.fromUTF8! funcOp.getSymName.value)}: {e}")
  let funcs := funcOps.filterMap fun op => do
    let funcOp ← FunctionOp.of? op.val ctx op.property
    if funcOp.isExternal then
      none
    else
      pure (String.fromUTF8! funcOp.getSymName.value, reachableBlocks ctx funcOp)
  let globals ← globalOps.mapM fun op => do
    rlet .llvm .mlir__global := op.val.getOpType ctx op.property
      | throw (IO.userError "expected an llvm.mlir.global operation")
    pure (String.fromUTF8! (op.val.getProperties ctx Llvm.mlir__global).sym_name.value)
  let defined := funcs.map (·.1) ++ globals
  -- Keep declarations even when their only use is in an initializer. As with
  -- direct callees, these need only a stub signature: references are opaque pointers.
  let mut externs := funcOps.filterMap fun op => do
    let funcOp ← FunctionOp.of? op.val ctx op.property
    if funcOp.isExternal then some (String.fromUTF8! funcOp.getSymName.value) else none
  let symbols := defined ++ externs
  for (_, blocks) in funcs do
    for c in (calls ctx blocks blocks.property hctx).filterMap (fun op => callee? ctx op.val op.property) ++ laSymbols ctx blocks blocks.property hctx do
      if !defined.contains c && !externs.contains c then
        externs := externs.push c
  IO.println "--- |"
  IO.println "  target triple = \"riscv64-unknown-linux-gnu\""
  for op in globalOps do
    printGlobal ctx op.val symbols op.property hctx
  for (name, blocks) in funcs do
    let params := String.intercalate ", "
      ((List.range (numArgs ctx blocks blocks.property)).map (fun i => s!"i64 %a{i}"))
    IO.println s!"  define i64 {llvmSymbol name}({params}) #0 \{"
    IO.println "    ret i64 0"
    IO.println "  }"
  for name in externs do
    IO.println s!"  declare void {llvmSymbol name}()"
  IO.println "  attributes #0 = { \"target-features\"=\"+m,+a,+f,+d,+zicsr,+zifencei,+zba,+zbb,+zbs,+zbc,+zbkb,+zicond,-c\" }"
  IO.println "  !llvm.module.flags = !{!0}"
  IO.println "  !0 = !{i32 1, !\"target-abi\", !\"lp64d\"}"
  IO.println "..."
  for (name, blocks) in funcs do
    try printFunction ctx name blocks.val blocks.property hctx
    catch e => throw (IO.userError s!"function {llvmSymbol name}: {e}")

end Veir.MIRPrinter
