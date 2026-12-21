import Calculus.JSON.Basic

/-!
# The leaves and the shape classes of JSON

The scoped disjointness reads the leaf of a universe and the shape classes. JSON supplies its
leaf and its shape classes here. Two grounds are apart where they are two grounds. An array is a
list, an object is an object, and each scalar is a primitive. JSON has no set former.
-/

namespace Calculus.JSON

/-- **The leaf of JSON.** Two grounds are apart where they are two grounds. -/
instance jsonLeaf : Alg.Leaf jsonSig where
  primsApart g g' := !decide (g = g')

/-- The former class of a JSON value: its root constructor. -/
def Json.former : Json → Alg.Former
  | .arr _ => .list
  | .obj _ _ => .object
  | _ => .prim

/-- **The shape classes of JSON.** A ground moves only scalars, the array former builds a list,
    and the object former builds an object. -/
instance jsonShapes : Alg.Shapes jsonSyn where
  former := Json.former
  prim o g v h := by
    have h' : Json.member v = g.member := by
      have := (Alg.fiberCodec_isSome Json.member g.member o v).symm.trans h
      simpa using this
    cases v <;> cases g <;> first | rfl | exact nomatch h'
  set _ h := nomatch h
  list L h _ := by cases h; rfl
  map F h _ := by cases h; rfl

end Calculus.JSON
