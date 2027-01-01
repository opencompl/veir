module

public import Veir.IR.Attribute


namespace Veir

public section

structure MatmulProperties where
  indexingMaps: Array AffineMap
  operandSegmentSizes : DenseArrayAttr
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

  return {indexingMaps := indexingMaps, operandSegmentSizes := operandSegmentSizes}

def MatmulProperties.toAttrDict (props : MatmulProperties) : Std.HashMap ByteArray Attribute :=
  let maps := props.indexingMaps.map fun map => Attribute.affineMapAttr ⟨map⟩
  .ofList [
    ("indexing_maps".toUTF8, .arrayAttr ⟨maps⟩),
    ("operandSegmentSizes".toUTF8, .denseArrayAttr props.operandSegmentSizes)
  ]

end

end Veir
