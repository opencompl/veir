module

public import Veir.IR.Attribute
import Veir.ForLean

namespace Veir

/--
  Decode a raw dense elements body, `"0x..."`, as `count` unsigned `width`-bit patterns.
  As in MLIR's `DenseElementsAttr::getFromRawBuffer`, each element takes
  `⌈width / 8⌉` little-endian bytes, and a buffer holding a single element is a splat.
  The caller checks the attribute's shape and supplies its element count and integer width.
  Returns `none` for malformed hex or a buffer whose size fits neither form.
-/
public def DenseElementsAttr.parseRawIntegers? (body : String) (count width : Nat) :
    Option (Array Nat) := do
  let digits ← (body.dropPrefix? "\"0x").bind (·.dropSuffix? "\"")
  let digits ← digits.toString.toList.toArray.mapM Char.hexDigit?
  guard (digits.size % 2 == 0)
  let bytes := (Array.range (digits.size / 2)).map fun i =>
    digits[2 * i]!.toNat * 16 + digits[2 * i + 1]!.toNat
  let stride := (width + 7) / 8
  let element (i : Nat) : Nat :=
    (List.range stride).foldr (fun j acc => acc * 256 + bytes[i * stride + j]!) 0 % 2 ^ width
  if bytes.size == stride then
    return Array.replicate count (element 0)
  guard (bytes.size == stride * count)
  return (Array.range count).map element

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

/-- Read integer lists, splats, or raw data for an LLVM array, checking its shape and width.
    The returned integers retain their signed or unsigned spelling; callers that materialize
    integer attributes should normalize them with `IntegerAttr.ofInt`. -/
public def DenseElementsAttr.parseIntegerArray? (attr : DenseElementsAttr) (type : Attribute) :
    Option (Array Int) := do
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

end Veir
