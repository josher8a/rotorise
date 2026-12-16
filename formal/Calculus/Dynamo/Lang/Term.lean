import Calculus.Lang.Term
import Calculus.Dynamo.AttrEq
import Calculus.Dynamo.Alg.Opaque
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The DynamoDB signature

The predicate of `refine`, the primitives, the adapter generators, the signature `dynSig` and its
meaning, and the adapter tables. The term language over the signature is `Scoped.Term`.

* Predicates carried by terms (`refine`) are `Bool`-valued so the meaning
  needs no classical choice; the doc's subsets are their coercions.
-/

namespace Calculus

/-- The predicate of the rule `(refine)`: a caller's function.

    A refinement accepts a part of what its inner term accepts, so the disjointness test reads
    through a refinement, and no declaration compares two predicates. A finite set at a ground
    kind is a union of literals, and a literal is the singleton. The emitted vectors print a
    refinement predicate as `Pred.closure q`, so the constructor stays.

    `Pred` mentions no `Term`, so it is the universe's predicate type (`Alg.Syn.Pred`), and
    `Pred.eval` below is its meaning (`Alg.Syn.eval`). -/
inductive Pred where
  | closure (q : Value → Bool)

/-- **A set of alternatives**: some alternative is the value, which is `inL` at each. The pin of a
    clause reads a set of alternatives. -/
def inLs (k : GroundKind) (ls : NEFinset k.Carrier) (v : Value) : Bool :=
  decide (∃ x ∈ ls.1, inL k x v = true)

/-- A value is in a set of alternatives exactly where one alternative holds at it. -/
theorem inLs_eq_true {k : GroundKind} {ls : NEFinset k.Carrier} {v : Value} :
    inLs k ls v = true ↔ ∃ x ∈ ls.1, inL k x v = true := by
  simp only [inLs, decide_eq_true_eq]

/-- Whether a value is of one ground base. -/
def inBase (k : GroundKind) (v : Value) : Bool := decide (v.member = k.member)

/-- **What a `Pred` means.** The universe's `Alg.Syn.eval`, beside the type. -/
def Pred.eval : Pred → Value → Bool
  | .closure q => q

/-- **The DynamoDB set obligation**: the element writes one member of `S`, `N` or `B`.

    A rule of the store universe, not of the set algebra: `lawful_setCodec` needs only a lawful
    element. `lawfulCore_setCodec` reads the obligation: a set of a `LawfulCore` element is
    `LawfulCore` where the element names one member. A set writes a wire set in the first family, `SS`, `NS` or `BS`, into which every
    element writes, and writes nothing where no family holds every element. So `set` over an
    element that names no member can still write a value (`set opaque` writes an `SS` of strings),
    and `set` over an element of a non-scalar member writes nothing. The obligation asks the static
    fact a schema states: the element names one member of `S`, `N` or `B`. The other two DynamoDB set rules, the three element types and the absent
    empty set, are the carrier's (`Value.strSet`, `numSet`, `binSet`). -/
def SetElem (c : Codec) : Prop := (c.μ.bind setMember).isSome = true

/-! ## The DynamoDB signature

The term language is `Alg.Scoped.Term` at `dynSig`, and `dynSem` is its meaning. Each field of the signature is a declaration that
this development already proves: the ground codecs, the list and map prisms, the set lift and
`opaque`. -/

/-- The primitives of DynamoDB: a ground base, or one alternative at a base. -/
inductive Ground where
  /-- The ground bases: the base is an index, as `literal`'s is. -/
  | base (k : GroundKind)
  /-- The rule `(literal)`: a ground **base**, and one inhabitant of that base's carrier.

      `(k : GroundKind)` with `v : k.Carrier` says "this alternative, at this base": the base is
      an index, so
      `g ground` is unsayable-otherwise and the member is a function rather than an index with a
      premise, and `ℓ ⊆ T` is the carrier. `.null`'s carrier is `Unit`, so `literal .null` can
      say nothing but what it means.

      **One value, and several values are a `union`.** A set of alternatives is a certified
      union of singletons: the members are pairwise separated because the values differ. -/
  | literal (k : GroundKind) (v : k.Carrier)

/-- The codec of each primitive. -/
@[simp] def groundCodec : Ground → Codec
  | .base k => baseCodec k
  | .literal k v => literalCodec k v

/-- Each primitive is lawful. -/
theorem lawful_groundCodec : ∀ g, Lawful (groundCodec g)
  | .base k => lawful_baseCodec k
  | .literal k v => lawful_literalCodec k v

/-- **A primitive writes values of its own member only**: each primitive is the identity on one
    member, or a restriction of that identity. -/
theorem groundCodec_e_mem (g : Ground) (v : Value) (h : ((groundCodec g).e v).isSome = true) :
    (groundCodec g).μ = some (Attr.member v) := by
  have base : ∀ k, ((baseCodec k).e v).isSome = true → (baseCodec k).μ = some (Attr.member v) := by
    intro k hk
    simp only [baseCodec, Alg.Codec.e, Alg.fiberCodec_isSome, decide_eq_true_eq] at hk
    exact congrArg some hk.symm
  cases g with
  | base k => exact base k h
  | literal k x =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨-, hf, -⟩ := Alg.refine2_f.mp ha
    exact base k (Option.isSome_iff_exists.mpr ⟨a, hf⟩)

/-! ### The held sets that the signature names -/

/-- `℘⁺fin(T)` — the nonempty finite subsets of `T` (the rule `(set)`). -/
def HSet (T : Value → Prop) : Value → Prop := fun v =>
  (∃ S : NEFinset String, v = .strSet S ∧ ∀ s ∈ S.1, T (.str s)) ∨
  (∃ S : NEFinset WFNumeral, v = .numSet S ∧ ∀ d ∈ S.1, T (.num d)) ∨
  (∃ S : NEFinset Bytes,  v = .binSet S ∧ ∀ b ∈ S.1, T (.bin b))

/-- The list former: the `L` summand. -/
abbrev dList : Alg.ListA Value Member Attr.member Attr.depth where
  toSummand := lS
  d_lt _ _ hx := Nat.succ_le_succ (Attr.depth_le_depthL hx)

/-- The map former: the `M` summand. -/
abbrev dMap : Alg.MapA Value Member Attr.member Attr.depth where
  toSummand := mS
  d_lt m k := Attr.depth_map_entry (f := m.2) k

/-- **Two element codecs that agree at an orientation move a set to one image.** -/
theorem setAt_agree {α : Type} {o : Alg.Orient} {c d : Codec} {inj : α → Attr} {S : NEFinset α}
    {a b : Attr} (h : Alg.Agree o c d) (ha : setAt o c inj S = some a)
    (hb : setAt o d inj S = some b) : a = b :=
  Option.some.inj <| (ha.symm.trans (setAt_congr fun x hx => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (setAt_elem ha x hx)
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (setAt_elem hb x hx)
    rw [hu, hu', h _ _ _ hu hu'])).trans hb

/-- The set former: the lift, with the store's set rule as the element's obligation. -/
abbrev dSet : Alg.SetF Value Member Attr.member Attr.depth where
  lift := setCodec
  lawful h := lawful_setCodec h
  lawfulCore h hk := lawfulCore_setCodec_keeps h hk
  agree h := agreeLe_setCodec h
  agreeS {side c d} h := by
    cases side
    · intro a t w ht hw
      cases a <;> first | exact setAt_agree h ht hw | exact nomatch ht
    · intro v a b ha hb
      cases v <;> first | exact setAt_agree h ha hb | exact nomatch ha
  elem := SetElem
  held := HSet
  member := setMember
  lift_μ _ := rfl
  mem_lift hs hc _ hv := setCodec_e_mem hs hc hv
  carrier h := carrier_setCodec h
  held_of {c T} ih v hv := by
    cases v <;> first
      | exact Or.inl ⟨_, rfl, fun x hx => ih _ (hv x hx)⟩
      | exact Or.inr (Or.inl ⟨_, rfl, fun x hx => ih _ (hv x hx)⟩)
      | exact Or.inr (Or.inr ⟨_, rfl, fun x hx => ih _ (hv x hx)⟩)
      | exact nomatch hv

/-- **The generators of the DynamoDB adapters.** `decimalText` is the text adapter that the
    library ships as `decimal`. `caller n` is the `n`th adapter that a caller supplies, and a
    vector quantifies its two functions through the table. -/
inductive DynGen where
  | decimalText
  | caller (n : Nat)
  deriving DecidableEq

/-- The predicates of DynamoDB at each absolute side: the caller side reads a data predicate, and
    the store names no predicate but the truth. -/
abbrev dynP : Bool → Type
  | false => Pred
  | true => Unit

/-- The generators of DynamoDB at each absolute side: the store names no generator, so a `held`
    at the side `true` has no representation. -/
abbrev dynG : Bool → Type
  | false => DynGen
  | true => Empty

/-- **The DynamoDB signature**: the ground primitives, the data predicates, and the generators of
    the adapters. -/
abbrev dynSig : Alg.Sig where
  Ground := Ground
  P := dynP
  G := dynG
  decG
    | false => inferInstanceAs (DecidableEq DynGen)
    | true => inferInstanceAs (DecidableEq Empty)
  K := Value
  decK := inferInstanceAs (DecidableEq Value)

/-- **The DynamoDB syntax**: the signature at the host orientation. -/
abbrev dynSyn : Alg.Syn := ⟨dynSig, .host⟩

/-- **The DynamoDB meaning** of that signature. -/
@[reducible] instance dynSem : Alg.Mean dynSig where
  V := Value
  Mem := Member
  mem := Attr.member
  decM := inferInstance
  ground := groundCodec
  lawful_ground := lawful_groundCodec
  mem_ground := groundCodec_e_mem
  carrier_ground
    | .base k => carrier_baseCodec k
    | .literal k v => carrier_literalCodec k v
  eval
    | false => Pred.eval
    | true => fun _ _ => true
  truth
    | false => .closure fun _ => true
    | true => ()
  eval_truth
    | false, _ => rfl
    | true, _ => rfl
  d := Attr.depth
  d_pos := Attr.depth_pos
  list := some dList
  map := some dMap
  set := some dSet
  const := id

/-- **The one stored table of DynamoDB**: the store names no generator. -/
def dynTableA : Alg.Table dynSyn.op := fun g => nomatch g

/-! ## The adapters of DynamoDB -/

/-- A table of the DynamoDB adapters: the two functions of each generator. -/
abbrev Table := Alg.Table dynSyn
/-- An adapter word of DynamoDB. -/
abbrev Word := Alg.Word dynSyn

end Calculus
