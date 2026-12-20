import Calculus.Dynamo.Alg.Products

/-!
# Objects

The field table is a map rather than a row, and the object is taken apart through it.
`objectCodec` is not argued on its own: `objectCodecCore_eq` cashes it as an equation.
-/

namespace Calculus

section
/-! ## Objects -/

/-- A field, denoted, at the DynamoDB carriers. -/
abbrev FieldSem := Alg.FieldSem Value Member

/-- A rest policy, denoted, at the DynamoDB carriers. -/
abbrev RestSem := Alg.RestSem Value Member

/- The fields, a slot's behavior at absence and the rest codec take the carriers as parameters.
   The aliases give them their names in this namespace. `FieldSem.codec` has no alias, because an
   alias captures field notation, and field notation reaches the generic name through the
   abbreviation. -/
export Alg (absentOf rcOf)

namespace FieldSem
export Alg.FieldSem (Rel)
end FieldSem

namespace RestSem
export Alg.RestSem (Rel)
end RestSem

/-! ### The field table is a map, not a row

An object declares a *set* of field names, each with one field, so the table is a `MapOf`, exactly as
`M`'s payload is, and for the same reason. The slots, the entry codec and the payload map read no
carrier constructor, so they are the generic layer's (`Alg.objAt` and its neighbours), and the
aliases below give them their names in this namespace. -/

export Alg (objEntryT slotT entryCodec liftTable objAt objAt_eq objAt_at)

section Object
variable {sems : MapOf FieldSem} {rc? : Option Codec}

/-- The object is `carriedCodec` at the `M` prism: the generic object at that prism. -/
abbrev objectCodecCore (sems : MapOf FieldSem) (rc? : Option Codec) : Codec :=
  Alg.objectCodecCore mS sems rc?

/-- The `object`, at the `M` prism. -/
abbrev objectCodec (sems : MapOf FieldSem) (rest : RestSem) : Codec :=
  Alg.objectCodec mS sems rest

theorem objectCodecCore_eq :
    objectCodecCore sems rc? =
      carriedCodec mS
        (fun p => ∀ k, slotT sems rc? k (p.at k)) (objAt sems rc?) := rfl

/-- **The rule `(record)`: the object that declares no name and takes every key at one codec.** It is
    not a construct of its own: `Term.record` is the empty body with an open block, and its
    codec is the object codec of that body. -/
abbrev recordCodec (c : Codec) : Codec :=
  objectCodec ⟨∅, fun k => absurd k.2 (Finset.notMem_empty k.1)⟩ (.codec c)

end Object

end

end Calculus
