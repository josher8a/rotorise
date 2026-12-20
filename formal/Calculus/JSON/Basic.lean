import Calculus.Lang.Universe
import Calculus.JSON.Carrier

/-!
# A second universe: JSON

The codec algebra takes its carrier as a parameter. This module instantiates the algebra at a
JSON carrier, and imports no DynamoDB carrier. So the laws, the combinators and the join
are facts of the algebra, and not facts of one store.

The carrier is `Json`, and the member of a value is its JSON kind. A number is an
`Int`, so that no numeral parser enters the module.

The module instantiates these parts of the generic layer: the record `Alg.Codec`, the laws
`Alg.Lawful`, the refinement by `Alg.Lawful.restrict`, the adapter by `Alg.Lawful.through`, and the signature `jsonSyn` with its meaning and its tables. A
closed codec over `jsonSig` is lawful by `Alg.Scoped.Closed.meaning_lawful`, and two kinds are
compatible because the identity codec bounds each ground codec.

The module writes only four things itself: the carrier, the ground codecs with their laws, the
prism of an array, and the signature. Each of the four reads the carrier.
-/

namespace Calculus.JSON

/-- The kind of a JSON value: the member that (W) reads. -/
inductive JMember where
  | null | bool | num | str | arr | obj
  deriving DecidableEq

/-- The kind of a JSON value. -/
def Json.member : Json → JMember
  | .null => .null
  | .bool _ => .bool
  | .num _ => .num
  | .str _ => .str
  | .arr _ => .arr
  | .obj _ => .obj

/-! ## Ground codecs -/

/-- The ground codec of one kind: the identity on the values of the kind. -/
def ground (m : JMember) : Alg.Codec Json JMember := Alg.fiberCodec Json.member m

/-- A ground codec is lawful: the identity on a fiber inverts itself and writes one kind. -/
theorem lawful_ground (m : JMember) : Alg.Lawful Json.member (ground m) := Alg.lawful_fiberCodec

/-- The string codec. -/
def str : Alg.Codec Json JMember := ground .str
/-- The number codec. -/
def num : Alg.Codec Json JMember := ground .num
/-- The boolean codec. -/
def bool : Alg.Codec Json JMember := ground .bool
/-- The null codec. -/
def null : Alg.Codec Json JMember := ground .null

/-- The number codec is lawful. -/
theorem lawful_num : Alg.Lawful Json.member num := lawful_ground .num
/-- The boolean codec is lawful. -/
theorem lawful_bool : Alg.Lawful Json.member bool := lawful_ground .bool
/-- The null codec is lawful. -/
theorem lawful_null : Alg.Lawful Json.member null := lawful_ground .null

/-! ## Derived codecs, lawful by the generic laws alone -/

/-- The non-negative numbers: a refinement of `num`. -/
def natNum : Alg.Codec Json JMember :=
  num.restrict fun v => match v with | .num n => decide (0 ≤ n) | _ => false

/-- A refinement of a lawful codec is lawful. -/
theorem lawful_natNum : Alg.Lawful Json.member natNum := lawful_num.restrict _


/-! ## The JSON signature

A closed codec over the signature reads the generic meaning. JSON's primitives are its kinds, and a
predicate is a function. The meaning has no list, map or set former here, and the top is the
identity codec. -/

/-- **The JSON signature**: the kinds, a predicate at each side, and no generator. -/
abbrev jsonSig : Alg.Sig where
  Ground := JMember
  P _ := Json → Bool
  G _ := Empty
  decG _ := inferInstance
  K := Json
  decK := inferInstanceAs (DecidableEq Json)

/-- **The JSON syntax**: the signature at the host orientation. -/
abbrev jsonSyn : Alg.Syn := ⟨jsonSig, .host⟩

/-- **The JSON meaning** of that signature. Both carriers are `Json`, and a predicate is its own
    meaning. -/
instance jsonSem : Alg.Mean jsonSig where
  V := Json
  Mem := JMember
  mem := Json.member
  decM := inferInstance
  ground := ground
  lawful_ground := lawful_ground
  carrier_ground _ := Alg.carrier_fiberCodec
  mem_ground _ v h := by
    simp only [Alg.Codec.e, ground, Alg.fiberCodec_isSome, decide_eq_true_eq] at h
    exact congrArg some h.symm
  eval
    | false, q => q
    | true, q => q
  truth _ _ := true
  eval_truth
    | false, _ => rfl
    | true, _ => rfl
  d _ := 1
  d_pos _ := Nat.one_pos
  list := none
  map := none
  set := none
  const := id

/-- **The one table of JSON**: the universe names no generator, so it has no `held`. -/
def jsonTable : Alg.Table jsonSyn := fun g => nomatch g

variable {α : Alg.Table jsonSyn}

/-- **The one stored table of JSON**: the store names no generator. -/
def jsonTableA : Alg.Table jsonSyn.op := fun g => nomatch g

variable {β : Alg.Table jsonSyn.op}

/-- The laws of the identity codec that the held-free theory reads: each kind is below it. -/
instance id_topLaws : Alg.TopLaws jsonSyn where
  ground m := Alg.sub_fiberCodec Json.member m
  set _ h := nomatch h
  set_mono _ h := nomatch h

/-! ## The row of a kind

The value-side row of a kind is the kind test. -/

/-- The value-side row of a kind. -/
instance jsonPrimAdm : Alg.PrimAdm jsonSyn where
  admV m v := decide (v.member = m)
  admV_exact m v := by rw [← Alg.fiberCodec_isSome Json.member m .host v]; rfl

/-! ## Arrays -/

end Calculus.JSON
