module

public import Veir.IR.Attribute


namespace Veir

public section

structure MatmulProperties where
  indexingMaps: Array AffineMap
  operandSegmentSizes : DenseArrayAttr
  /-- When omitted, MLIR uses signed conversion. -/
  cast : Option LinalgTypeFnAttr := none
deriving Inhabited, Repr, Hashable, DecidableEq

def MatmulProperties.fromAttrDict (attrDict: Std.HashMap ByteArray Attribute):
  Except String MatmulProperties := do
  let indexingMaps <- match attrDict["indexing_maps".toUTF8]? with
    | some (.arrayAttr attr) => attr.value.mapM (fun s => match s with
      | .affineMapAttr map => pure map.value
      | _ => throw "expected affine map in 'indexing_maps'"
    )
    | some _ => throw "expected 'indexing_maps' to be an array"
    | none => throw "missing 'indexing_maps' property"

  let operandSegmentSizes <- match attrDict["operandSegmentSizes".toUTF8]? with
    | some (.denseArrayAttr attr) => pure attr
    | some _ => throw "expected 'operandSegmentSizes' to be a DenseArrayAttr"
    | none => throw "expected 'operandSegmentSizes' dense array attribute"

  let cast ← match attrDict["cast".toUTF8]? with
    | some (.linalgTypeFnAttr attr) => pure (some attr)
    | some _ => throw "expected a #linalg.type_fn attribute for 'cast'"
    | none => pure none

  return { indexingMaps, operandSegmentSizes, cast }

def MatmulProperties.toAttrDict (props : MatmulProperties) : Std.HashMap ByteArray Attribute :=
  let maps := props.indexingMaps.map fun map => Attribute.affineMapAttr ⟨map⟩
  let attrs := Std.HashMap.ofList [
    ("indexing_maps".toUTF8, .arrayAttr ⟨maps⟩),
    ("operandSegmentSizes".toUTF8, .denseArrayAttr props.operandSegmentSizes)
  ]
  match props.cast with
  | some cast => attrs.insert "cast".toUTF8 (.linalgTypeFnAttr cast)
  | none => attrs

end

end Veir
