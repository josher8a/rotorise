import Calculus.Lang.Universe
import Calculus.JSON.Carrier

/-!
# A second universe: JSON

The codec algebra takes its carrier as a parameter. This module instantiates the algebra at a
JSON carrier, and imports no DynamoDB carrier. So the laws, the combinators and the join
are facts of the algebra, and not facts of one store.

JSON is the witness target of the domain model. The host has no JSON target: no bridge row, no
vector and no module of `src/` reads JSON. JSON is the second reader of each generic level, so
the gate checks that each level holds at a second target with no new proof.

The carrier is `Json`, and the member of a value is its JSON kind. A number is an `Int`, so that
no numeral parser enters the module. The grounds are the four scalar kinds. An array and an
object are formers: a ground that moved an array would put the array in the class of a primitive
and in the class of a list at one time, and `Shapes` refuses that.

The module instantiates these parts of the generic layer: the record `Alg.Codec`, the laws
`Alg.Lawful`, the refinement by `Alg.Lawful.restrict`, and the signature `jsonSyn` with its meaning
and its tables. A closed codec over `jsonSig` is lawful by `Alg.Scoped.Closed.meaning_lawful`, and
two kinds are compatible because the identity codec bounds each ground codec.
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
  | .obj _ _ => .obj

/-- **The grounds of JSON**: the scalar kinds. -/
inductive JGround where
  | null | bool | num | str
  deriving DecidableEq

/-- The kind of the values of a ground. -/
def JGround.member : JGround → JMember
  | .null => .null
  | .bool => .bool
  | .num => .num
  | .str => .str

/-- Two grounds of one kind are one ground. -/
theorem JGround.member_inj : ∀ {g g' : JGround}, g.member = g'.member → g = g' := by
  intro g g' h; cases g <;> cases g' <;> first | rfl | exact nomatch h

/-! ## Ground codecs -/

/-- The ground codec of one kind: the identity on the values of the kind. -/
def ground (g : JGround) : Alg.Codec Json JMember := Alg.fiberCodec Json.member g.member

/-- A ground codec is lawful: the identity on a fiber inverts itself and writes one kind. -/
theorem lawful_ground (g : JGround) : Alg.Lawful Json.member (ground g) := Alg.lawful_fiberCodec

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

/-! ## The formers -/

/-- The array prism. -/
def arrA : Alg.Ctor (List Json) Json where
  into := Json.arr
  out := fun a => match a with | .arr xs => some xs | _ => none
  out_into _ := rfl
  into_out {b x} h := by cases b <;> first | (cases h; rfl) | exact nomatch h

/-- The object prism: the canonical object is a key set with a value at each key, so the prism
    is the identity of the object. -/
def objA : Alg.Ctor (MapOf Json) Json where
  into := fun p => Json.obj p.1 p.2
  out := fun a => match a with | .obj keys f => some ⟨keys, f⟩ | _ => none
  out_into _ := rfl
  into_out {b x} h := by cases b <;> first | (cases h; rfl) | exact nomatch h

/-- The list former: the array. -/
abbrev jsonList : Alg.ListA Json JMember Json.member Json.depth where
  p := arrA
  μ := .arr
  hμ _ := rfl
  d_lt _ _ hx := Nat.succ_le_succ (Json.depth_le_depthL hx)

/-- The map former: the object. -/
abbrev jsonMap : Alg.MapA Json JMember Json.member Json.depth where
  p := objA
  μ := .obj
  hμ _ := rfl
  d_lt m k := Json.depth_obj_entry (f := m.2) k

/-! ## The JSON signature

A closed codec over the signature reads the generic meaning. JSON's primitives are its scalar
kinds, and a predicate is a function. The meaning has the list former and the map former, no set
former, and the top is the identity codec. -/

/-- **The JSON signature**: the scalar kinds, a predicate at each side, and no generator. -/
abbrev jsonSig : Alg.Sig where
  Ground := JGround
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
  d := Json.depth
  d_pos := Json.depth_pos
  list := some jsonList
  map := some jsonMap
  set := none
  const := id

variable {α : Alg.Table jsonSyn}

variable {β : Alg.Table jsonSyn.op}

/-- The laws of the identity codec that the held-free theory reads: each kind is below it. -/
instance id_topLaws : Alg.TopLaws jsonSyn where
  ground g := Alg.sub_fiberCodec Json.member g.member
  set _ h := nomatch h
  set_mono _ h := nomatch h

/-! ## The row of a kind

The value-side row of a ground is the kind test. -/

/-- The value-side row of a ground. -/
instance jsonPrimAdm : Alg.PrimAdm jsonSyn where
  admV g v := decide (v.member = g.member)
  admV_exact g v := by rw [← Alg.fiberCodec_isSome Json.member g.member .host v]; rfl

end Calculus.JSON
