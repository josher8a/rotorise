import Calculus.Alg.Combinators

/-!
# The order, the equivalence and agreement, over any carriers

Three relations between two codecs: graph inclusion `Sub`, which is also the information order,
the equivalence `Codec.Equiv`, and the agreement `Agree` that makes a union of lawful options lawful.
Each relation reads only the pair, the held set and the member, so each one takes the carrier `V`
and the members `M` as parameters.
-/

namespace Calculus.Alg

variable {V M : Type} {member : V → M}

/-! ## The order -/

/-- Graph inclusion of two codecs at each orientation: a restriction of `d` to the domains of
    `c`. -/
def Sub (c d : Codec V M) : Prop :=
  ∀ (o : Orient) (x : V) (y : V), c.f o x = some y → d.f o x = some y

/-- Inclusion of graphs is reflexive. -/
theorem sub_refl (c : Codec V M) : Sub c c := fun _ _ _ h => h

/-- Inclusion of graphs is transitive. -/
theorem sub_trans {c d u : Codec V M} (h : Sub c d) (h' : Sub d u) : Sub c u :=
  fun o x y hxy => h' o x y (h o x y hxy)

/-- **A fiber codec is below the identity**: it sends a datum only to itself. -/
theorem sub_fiberCodec [DecidableEq M] (member : V → M) (m : M) :
    Sub (fiberCodec member m) idCodec := fun o x y h => by
  simp only [fiberCodec] at h
  split at h
  · exact h
  · exact nomatch h

/-- **A two-sided restriction is below the codec that it restricts.** -/
theorem sub_refine2_self (c : Codec V M) (qV : V → Bool) (qA : V → Bool) :
    Sub (refine2 c qV qA) c :=
  fun _ _ _ h => (refine2_f.mp h).2.1

/-- **A restriction is below the codec that it restricts.** -/
theorem sub_restrict_self (c : Codec V M) (q : V → Bool) : Sub (c.restrict q) c :=
  sub_refine2_self c q _

/-! ### The information order

`Sub` is the information order: the minimal requirement that any ccpo on codecs meets. The map
at each orientation grows from undefined, with `Codec.empty` at the bottom. -/

/-- The empty codec is below every codec: the bottom of the order, and what a staged definition
    starts from. -/
theorem sub_empty {u : Codec V M} : Sub Codec.empty u :=
  fun _ _ _ h => nomatch h

/-- The growing option, before unfolding: undefined everywhere. -/
def optBot : Codec V M := Codec.empty

/-! ### The meet

The meet of the information order is the intersection of the two graphs at each orientation.
The map `f` holds a graph as a partial map, so the intersection compares the two outputs at one
input, and the meet reads a decision of equality on the carrier. -/

/-- **The meet of two codecs**: at each orientation, `x ↦ y` where both codecs send `x` to `y`.
    A pair that the meet writes is a pair of each side, so the held set is the intersection of
    the two held sets, and the member is the member that a side names, the left side first. Where
    the two sides name two members, no stored datum carries both, so two lawful sides write no
    common pair, and either member is lawful. -/
def Codec.meet [DecidableEq V] (c d : Codec V M) : Codec V M where
  T v := c.T v ∧ d.T v
  μ := c.μ.or d.μ
  f o x := (c.f o x).filter fun y => decide (d.f o x = some y)

section Meet
variable [DecidableEq V] {c d : Codec V M}

/-- **The meet sends what both sides send**, at each orientation. -/
theorem Codec.meet_f {o : Orient} {x y : V} :
    (c.meet d).f o x = some y ↔ c.f o x = some y ∧ d.f o x = some y := by
  simp only [Codec.meet, Option.filter_eq_some_iff, decide_eq_true_eq]

/-- The meet is below its right side. -/
theorem sub_meet_right : Sub (c.meet d) d := fun _ _ _ h => (Codec.meet_f.mp h).2

/-- **The meet is the greatest lower bound of `Sub`**: a codec below both sides is below the
    meet. -/
theorem sub_meet {x : Codec V M} (hc : Sub x c) (hd : Sub x d) : Sub x (c.meet d) :=
  fun o a b h => Codec.meet_f.mpr ⟨hc o a b h, hd o a b h⟩

/-- **The meet of two lawful codecs is lawful.** The meet sends a pair of each side, and each
    side inverts the pair. A write of the meet is a write of each side, so the member that a
    side names is the member of the write. -/
theorem lawful_meet (hc : Lawful member c) (hd : Lawful member d) : Lawful member (c.meet d) where
  inv h :=
    let ⟨h1, h2⟩ := Codec.meet_f.mp h
    Codec.meet_f.mpr ⟨hc.inv h1, hd.inv h2⟩
  writes hμ _ _ he :=
    let ⟨h1, h2⟩ := Codec.meet_f.mp he
    (Option.or_eq_some_iff.mp (hμ : c.μ.or d.μ = some _)).elim (hc.writes · h1)
      fun h => hd.writes h.2 h2

end Meet

/-! ### The value order

`Sub` compares graphs. The value order compares held sets: a codec is below another where the
second holds each value that the first holds. The order reads `T` only, so a law of the order
needs a premise on the carrier only where the law reads a write. The model has no top: a codec
is a partial map, so the open reading of a pattern is a term that the host builds, and the model
reads the term as written. -/

/-- **The value order**: each value that `c` holds, `d` holds. -/
def VSub (c d : Codec V M) : Prop := ∀ v, c.T v → d.T v

/-- The value order is reflexive. -/
theorem vsub_refl (c : Codec V M) : VSub c c := fun _ h => h

/-- The value order is transitive. -/
theorem vsub_trans {c d x : Codec V M} (h : VSub c d) (h' : VSub d x) : VSub c x :=
  fun v hv => h' v (h v hv)

/-- **A union on the left is every option**: the union is below a codec where each option is. -/
theorem vsub_altCodec_left {os : List (Codec V M)} {μ : Option M} {d : Codec V M} :
    VSub (altCodec os μ) d ↔ ∀ o ∈ os, VSub o d :=
  ⟨fun h _ ho v hv => h v ⟨_, ho, hv⟩, fun h v ⟨o, ho, hv⟩ => h o ho v hv⟩

/-- **A union on the right is the join**: a codec that is below one option is below the union. -/
theorem vsub_altCodec_right {os : List (Codec V M)} {μ : Option M} {c o : Codec V M}
    (ho : o ∈ os) (h : VSub c o) : VSub c (altCodec os μ) :=
  fun v hv => ⟨o, ho, h v hv⟩

/-- **The graph order gives the value order**, where `c` holds only values that it writes and `d`
    holds each value that it writes. A write of `c` is a write of `d`, and `d` holds its writes. -/
theorem vsub_of_sub {c d : Codec V M} (hs : Sub c d)
    (hc : ∀ v, c.T v → (c.e v).isSome = true) (hd : Carrier d) : VSub c d :=
  fun v hv =>
    let ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hc v hv)
    hd.domE (hs Orient.host v _ ha)

section MeetValue
variable [DecidableEq V] {c d : Codec V M}

/-- **The meet is the greatest lower bound of the value order.** -/
theorem vsub_meet {x : Codec V M} : VSub x (c.meet d) ↔ VSub x c ∧ VSub x d :=
  ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩,
   fun h v hv => ⟨h.1 v hv, h.2 v hv⟩⟩

/-- **`c` is below `d` where the meet holds each value that `c` holds.** -/
theorem vsub_iff_meet : VSub c d ↔ ∀ v, c.T v → (c.meet d).T v :=
  ⟨fun h v hv => ⟨hv, h v hv⟩, fun h v hv => (h v hv).2⟩

end MeetValue

/-! ### First-match resolution under the obligation

The definition takes the first admitter and never compares attributes, so no `DecidableEq`
on the attributes is needed. The obligation says that the choice did not matter, and
order-independence is recovered as a theorem. -/

/-- First-match resolution, value side. Total on the union of the options' domains. -/
def selectF (os : List (Codec V M)) (v : V) : Option V :=
  select os (·.e) v

/-- The obligation at one input: every admitter writes the same attribute. -/
def ConfluentAt (os : List (Codec V M)) (v : V) : Prop :=
  ∀ o ∈ os, ∀ o' ∈ os, (o.e v).isSome = true → (o'.e v).isSome = true → o.e v = o'.e v

/-- A family has a first option that answers at the orientation `o`, wherever one of its options
    answers there. -/
theorem find?_attempt (o : Orient) {os : List (Codec V M)} {c : Codec V M} {x y}
    (hc : c ∈ os) (h : c.f o x = some y) :
    ∃ c', os.find? (fun d => (d.f o x).isSome) = some c' :=
  Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c, hc, by simp [h]⟩)

/-- The first option that answers at the orientation `o` answers. -/
theorem acts_of_find? (o : Orient) {os : List (Codec V M)} {c : Codec V M} {x}
    (hf : os.find? (fun d => (d.f o x).isSome) = some c) : (c.f o x).isSome = true :=
  List.find?_some (p := fun d : Codec V M => (d.f o x).isSome) hf

/-- **Pointwise agreement** of a family at the orientation `o` and the input `x`: two options that
    answer at `x` give one output. -/
def PAgreeAt (o : Orient) (os : List (Codec V M)) (x : V) : Prop :=
  ∀ c ∈ os, ∀ d ∈ os, ∀ y z, c.f o x = some y → d.f o x = some z → y = z

/-- **The first admitter answers what any admitter answers**, under agreement at the input. -/
theorem select_eq_join_at {o : Orient} {os : List (Codec V M)} {x : V} (h : PAgreeAt o os x)
    (y : V) : select os (·.f o) x = some y ↔ ∃ c ∈ os, c.f o x = some y :=
  ⟨fun hs => let ⟨c, hc, _, hy⟩ := select_admits hs; ⟨c, hc, hy⟩, fun ⟨c, hc, hy⟩ =>
    let ⟨c', hf⟩ := find?_attempt o hc hy
    let ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (acts_of_find? o hf)
    (h c hc c' (List.mem_of_find?_eq_some hf) y y' hy hy') ▸ select_eq_some.mpr ⟨c', hf, hy'⟩⟩

/-- **Agreement at an orientation**: two maps at `o` that answer at one input give one output.
    At the host, two writers of one value write one attribute. At the dual, two readers of one
    attribute read one value. -/
def Agree (o : Orient) (c d : Codec V M) : Prop :=
  ∀ (x : V) (y z : V), c.f o x = some y → d.f o x = some z → y = z

/-- Pairwise agreement of a family at one orientation. -/
def PAgree (o : Orient) (os : List (Codec V M)) : Prop := ∀ c ∈ os, ∀ d ∈ os, Agree o c d

/-- **The join** of a family: `j` sends `x` to `y` exactly where some option does. -/
def IsJoin (os : List (Codec V M)) (j : Codec V M) : Prop :=
  ∀ o x y, j.f o x = some y ↔ ∃ c ∈ os, c.f o x = some y

/-- Under agreement at `o`, the first admitter answers what any admitter answers. -/
theorem select_eq_join {o : Orient} {os : List (Codec V M)} (h : PAgree o os) (x y : V) :
    select os (·.f o) x = some y ↔ ∃ c ∈ os, c.f o x = some y :=
  select_eq_join_at (fun c hc d hd => h c hc d hd x) y

/-- **The union is the join**, at both orientations that `altCodec` reads. -/
theorem altCodec_eq_join {os : List (Codec V M)} (μ : Option M)
    (hh : PAgree .host os) (hd : PAgree .dual os) : IsJoin os (altCodec os μ) :=
  Orient.both (P := fun o => ∀ x y, (altCodec os μ).f o x = some y ↔ ∃ c ∈ os, c.f o x = some y)
    (select_eq_join hh) (select_eq_join hd)

/-- Directed continuity, stated **without constructing sups**: this file defines the order `Sub`
    and deliberately no ccpo. `oω` is an upper bound that is *least at `v`*: every answer
    it gives, some finite stage already gave. In the flat `Option` order that is the whole sup
    condition. -/
structure IsSupAt (f : Nat → Codec V M) (oω : Codec V M) (v : V) : Prop where
  /-- an upper bound of the chain -/
  ub : ∀ i, Sub (f i) oω
  /-- …and least at `v`: the limit adds no answer the chain did not have -/
  least : ∀ a, oω.e v = some a → ∃ i, (f i).e v = some a

/-! ## The laws of a union -/

/-- **A union sends what any option sends**, where the options agree at both orientations: the
    union is their join. -/
theorem altCodec_of_mem {os : List (Codec V M)} {μA : Option M} (hh : PAgree .host os)
    (hd : PAgree .dual os) {c : Codec V M} (hc : c ∈ os) :
    ∀ (o : Orient) {x : V} {y : V}, c.f o x = some y → (altCodec os μA).f o x = some y :=
  fun o x y h => (altCodec_eq_join μA hh hd o x y).2 ⟨c, hc, h⟩

/-- …and the laws: the option that sends the input inverts the output, and the union sends
    what any option sends. One proof serves each orientation. -/
theorem lawful_altCodec {os : List (Codec V M)} {μA : Option M}
    (h : ∀ o ∈ os, Lawful member o) (hh : PAgree .host os) (hd : PAgree .dual os)
    (hW : ∀ m, μA = some m → ∀ o ∈ os, ∀ t a, o.e t = some a → member a = m) :
    Lawful member (altCodec os μA) where
  inv hxy :=
    let ⟨c, hc, _, hcy⟩ := altCodec_admits hxy
    altCodec_of_mem hh hd hc _ ((h c hc).inv hcy)
  writes hμ _ _ he := let ⟨c, hc, _, hce⟩ := altCodec_admits he; hW _ hμ c hc _ _ hce

/-! ## `≡` -/

/-- `≡`. Note it is *not* equality of the pair: `e` and `p` need only agree where
    both are defined, which is what lets a rewrite shrink a domain. -/
structure Codec.Equiv (c d : Codec V M) : Prop where
  /-- The same held set. -/
  heldSet : ∀ v, c.T v ↔ d.T v
  /-- The same member. -/
  member : c.μ = d.μ
  /-- `e` agrees wherever both are defined. -/
  writes : ∀ {v a a'}, c.e v = some a → d.e v = some a' → a = a'
  /-- `p` agrees wherever both are defined. -/
  reads : ∀ {a v v'}, c.p a = some v → d.p a = some v' → v = v'

/-- There is no `Codec.Equiv.trans`, and the omission is not an oversight: `≡` compares
    `e` and `p` only *where both are defined*, so a codec that writes and reads nowhere is
    `≡` to everything and chains two codecs that disagree outright. Refuted as
    `Refutations.not_equiv_trans`, with all three codecs `Lawful` and on their `Carrier`.
    `≡` is a table of rewrites, each proved on its own; it is not a congruence to reason
    in transitively. -/
theorem Codec.Equiv.symm {c d : Codec V M} (h : Codec.Equiv c d) : Codec.Equiv d c :=
  ⟨fun v => (h.heldSet v).symm, h.member.symm,
    fun hd hc => (h.writes hc hd).symm, fun hd hc => (h.reads hc hd).symm⟩

/-! ### `held` is an identity, and composes

The first two rows of `≡`. The second is the one worth stating carefully: the writing halves
compose in the order written and the reading halves compose *reversed*, which is what
"note the reversal on the reading half" means and what the model makes literal. -/

/-- `held(held(c, f, g), f′, g′) ≡ held(c, f ∘ f′, g′ ∘ g)`. -/
theorem equiv_through_comp (c : Codec V M) (f g f' g' : V → V) :
    Codec.Equiv ((c.through f g).through f' g') (c.through (f ∘ f') (g' ∘ g)) := by
  refine ⟨fun _ => Iff.rfl, rfl, ?_, ?_⟩
  · exact fun h h' => Option.some.inj (h.symm.trans h')
  · intro a v v' h h'
    obtain ⟨w, hw, rfl⟩ := through_p.mp h
    obtain ⟨x, hx, rfl⟩ := through_p.mp hw
    obtain ⟨y, hy, rfl⟩ := through_p.mp h'
    rw [hx] at hy
    cases hy
    rfl

/-! ### `refine` — prisms meet, and a full one is no refinement -/

/-! ### `alternate reader` with its own reading -/

/-- `legacy(c, r) ≈ c` on `Can(c)`. A migration differs from the current encoding only
    *off* the canonical set — on it, `(R)` has already made `c.p` succeed, so `r` is never
    consulted. The premise is exactly `(R)`, which is why this row is about lawful codecs
    and not about `extendRead` in general. -/
theorem extendRead_eq_on_can (c : Codec V M) (r : V → Option V) (hc : Lawful member c)
    {a : V} (ha : Can c a) : (c.extendRead r).p a = c.p a := by
  obtain ⟨v, hv⟩ := ha
  have hp : c.p a = some v := hc.retract hv
  simp only [Codec.extendRead, Codec.ofEP_p, hp]

/-! ### `union` of one -/

/-- `union(c) ≡ c`. Choice of one: `o` is the first option that acts exactly when `o`
    acts, and `altCodec` then reads `o`'s own pair. -/
theorem equiv_altCodec_single (o : Codec V M) :
    Codec.Equiv (altCodec [o] o.μ) o := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨x, hx, hT⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hT
      · exact absurd hx' (by simp)
    · exact fun h => ⟨o, List.mem_cons_self, h⟩
  · intro v a a' h h'
    obtain ⟨x, hx, -, hxe⟩ := altCodec_admits h
    obtain rfl : x = o := by simpa using hx
    exact Option.some.inj (hxe.symm.trans h')
  · intro a v v' h h'
    obtain ⟨x, hx, -, hxp⟩ := altCodec_admits h
    obtain rfl : x = o := by simpa using hx
    exact Option.some.inj (hxp.symm.trans h')

/-! ### The codec wrappers preserve the member -/

theorem through_μ (c : Codec V M) (f g : V → V) : (c.through f g).μ = c.μ := rfl

theorem restrict_μ (c : Codec V M) (q : V → Bool) : (c.restrict q).μ = c.μ := rfl

theorem extendRead_μ (c : Codec V M) (r : V → Option V) :
    (c.extendRead r).μ = c.μ := rfl

/-! ### The first match at a cons -/

/-- `select` over no option answers nothing. -/
theorem select_nil_eq {X Y : Type} (run : Codec V M → X → Option Y) (x : X) :
    select [] run x = none := rfl

/-- `select` at a cons: the head answers where it acts. -/
theorem select_cons {X Y : Type} (o : Codec V M) (os : List (Codec V M))
    (run : Codec V M → X → Option Y) (x : X) :
    select (o :: os) run x = if (run o x).isSome then run o x else select os run x := by
  unfold select; cases h : (run o x).isSome <;> simp [List.find?, h]

end Calculus.Alg
