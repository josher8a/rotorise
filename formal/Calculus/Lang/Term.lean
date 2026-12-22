import Calculus.Alg.Containers
import Calculus.Alg.Recursion
import Calculus.Alg.Agree
import Calculus.Alg.Converse
import Calculus.Alg.Lifting
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The universe signature and its meaning

A universe is a signature, an orientation, and a meaning. The signature `Sig` holds the
primitives, and the predicates and the adapter generators at each absolute side: the term
language `Scoped.Term B` reads nothing else, so a term is data that code can compute with. A two-sided
row of a term stores one half at each absolute side. The syntax `Syn` is a signature and an
orientation, and the dual syntax flips the orientation. So the dual term type is the term type.

The meaning `Mean B` holds a carrier at each absolute side, the member of the side `true`, the
codec of each primitive, one former record per container, and the canonical top. The class
`Sem S` holds the meaning of the signature of a universe, and one instance serves every
orientation. The codecs of a universe are the codecs of the meaning at every orientation, and the
readings in the namespace `Syn` read the carriers, the predicates and the depths at the
orientation of the universe. `Scoped.TOp.run` builds each former from the generic combinators,
so a universe writes no denotation.

A former is an `Option`: a universe without the former denotes the term as the bottom. A
carrier can hold no `Finset` of itself, because the kernel refuses the nested occurrence, so
the set former is a codec transformer with its law, and not a prism.
-/

namespace Calculus.Alg

/-! ## The two halves of a pair

A two-sided row of a term stores one half at each absolute side: `false` and `true`. An
orientation reads the half of each side. -/

/-! ## The signature and the universe -/

/-- **The signature of a universe**: the primitives, the predicates and the adapter generators at
    each absolute side, and the constants of a fill. The term language reads this and nothing else, so a
    term is data that code can compute with. The signature names no orientation. -/
structure Sig where
  Ground : Type
  P : Bool → Type
  G : Bool → Type
  decG : (s : Bool) → DecidableEq (G s)
  /-- The constants a `fill` reads at an absent name. -/
  K : Type
  decK : DecidableEq K

instance (B : Sig) (s : Bool) : DecidableEq (B.G s) := B.decG s

instance (B : Sig) : DecidableEq B.K := B.decK

/-- **The syntax of a universe**: a signature and an orientation. The dual universe keeps the
    signature and flips the orientation, so the dual term type is the term type. -/
structure Syn where
  sig : Sig
  o : Orient

instance : CoeOut Syn Sig := ⟨Syn.sig⟩

/-- **The dual syntax**: the signature, at the dual orientation. -/
abbrev Syn.op (S : Syn) : Syn := ⟨S.sig, S.o.op⟩

/-- The primitives of a universe. -/
abbrev Syn.Ground (S : Syn) : Type := S.sig.Ground

/-- The stored-side predicates. -/
abbrev Syn.PredA (S : Syn) : Type := S.sig.P S.o.s

/-- The caller-side generators of the adapters. -/
abbrev Syn.Gen (S : Syn) : Type := S.sig.G S.o.c

/-- **An adapter word**: a word over the signed generators. The sign `true` names the converse
    of the generator, the pair with its two functions swapped. -/
abbrev Word (S : Syn) : Type := List (S.Gen × Bool)

/-! ## The formers

A former of the meaning holds one prism of the carrier, its member, and its depth law. The set
former is a codec transformer over the carrier of the meaning. -/

/-- **The set former of a universe, by its elements**: the elements determine a set (`ext`), the
    move of a set by an element map is the image of the elements (`graph`), and a family of answers
    of one member is a set (`tot`). The lift moves a set at an orientation by the element map at
    that orientation. The laws of the move and of the lift are theorems of these. -/
structure SetF (V M : Type) (mem : V → M) (depth : V → Nat) where
  /-- The elements of a set. -/
  elem : V → V → Prop
  /-- **The elements determine the set.** -/
  ext : ∀ {X Y}, (∃ x, elem x X) → (∃ y, elem y Y) → (∀ x, elem x X ↔ elem x Y) → X = Y
  d_lt : ∀ {x X}, elem x X → depth x + 1 ≤ depth X
  /-- The elements of a set hold one member. -/
  one : ∀ {x x' X}, elem x X → elem x' X → mem x = mem x'
  /-- The member of a set, from the member of its element. -/
  member : M → Option M
  mem_of : ∀ {x X}, elem x X → member (mem x) = some (mem X)
  /-- **The unit**: a datum whose member has a set member is the one element of a set. -/
  unit : ∀ {u : V} {mS : M}, member (mem u) = some mS → ∃ X, ∀ x, elem x X ↔ x = u
  /-- The move of a set by an element map. -/
  move : (V → Option V) → V → Option V
  /-- **The graph of a move is the lifting of the graph of the element map**: the result is the
      image of the elements, and no set is empty. -/
  graph : ∀ {f : V → Option V} {X Y}, move f X = some Y ↔
    (Elems.ofMem elem ext).lift (fun _ => True) (fun _ x y => f x = some y) X Y
  /-- **The domain of a move**: a set moves where each element moves to a value of the member of
      the elements of one set. -/
  tot : ∀ {f : V → Option V} {X Y}, (∃ x, elem x X) → (∃ y, elem y Y) →
    (∀ x, elem x X → ∃ w, f x = some w ∧ ∀ y, elem y Y → mem w = mem y) →
    (move f X).isSome = true
  lift : Codec V M → Codec V M
  lift_f : ∀ c o, (lift c).f o = move (c.f o)
  /-- The held set of a set, from the held set of its element. -/
  held : (V → Prop) → V → Prop
  /-- **The lift stamps the member of the set.** The judgement computes a set's member from its
      element's member, so the lift must stamp the same member, or the `⇝` index of the judgement
      says nothing about the codec. -/
  lift_μ : ∀ c, (lift c).μ = c.μ.bind member
  /-- The lift of a codec on its carrier is on its carrier. -/
  carrier : ∀ {c : Codec V M}, Carrier c → Carrier (lift c)
  /-- The lift's held set is inside `held` of any bound on the element's held set. -/
  held_of : ∀ {c : Codec V M} {T : V → Prop}, (∀ v, c.T v → T v) → ∀ v, (lift c).T v → held T v

namespace SetF

variable {V M : Type} {mem : V → M} {depth : V → Nat} (L : SetF V M mem depth)

/-- A move reads the element map at the elements only. -/
theorem move_congr {f g : V → Option V} {X : V} (h : ∀ x, L.elem x X → f x = g x) :
    L.move f X = L.move g X :=
  Option.ext fun _ => L.graph.trans (Iff.trans
    ⟨Elems.lift_mono fun _ x _ hx _ e => (h x hx).symm.trans e,
      Elems.lift_mono fun _ x _ hx _ e => (h x hx).trans e⟩ L.graph.symm)

/-- Each element of a moved set moves to an element of the result. -/
theorem move_elem {f : V → Option V} {X Y : V} (h : L.move f X = some Y) (x : V)
    (hx : L.elem x X) : ∃ y, f x = some y ∧ L.elem y Y :=
  let ⟨y, hy, e⟩ := (L.graph.1 h).2.1 () x hx; ⟨y, e, hy⟩

/-- A partial identity moves a set to itself. -/
theorem move_pid {f : V → Option V} (hf : ∀ x y, f x = some y → y = x) {X Y : V}
    (h : L.move f X = some Y) : Y = X :=
  (Elems.lift_id
    (Elems.lift_mono (fun _ x y _ _ e => (hf x y e).symm) (L.graph.1 h))).symm

/-- **The identity law**: the identity moves a set that has an element to itself. -/
theorem move_id {X : V} (h : ∃ x, L.elem x X) : L.move some X = some X :=
  L.graph.2 (Elems.lift_refl (D := .ofMem L.elem L.ext) h trivial fun _ _ _ => rfl)

/-- **No set is empty**: a value that a move moves has an element. -/
theorem nonempty {f : V → Option V} {X Y : V} (h : L.move f X = some Y) : ∃ x, L.elem x X :=
  (L.graph.1 h).1.1.1

/-- **The lax composite**: where `f` moves a set, `g` moves the result as the composite moves the
    set. -/
theorem move_comp {f g : V → Option V} {X Y : V} (h : L.move f X = some Y) :
    L.move g Y = L.move (fun x => (f x).bind g) X := by
  have hf := L.graph.1 h
  refine Option.ext fun Z =>
    L.graph.trans (Iff.trans ⟨fun hg => ?_, fun hg => ?_⟩ L.graph.symm)
  · exact Elems.lift_mono (fun _ _ _ _ _ e => Option.bind_eq_some_iff.2 e)
      (Elems.lift_comp hf hg trivial trivial)
  · exact Elems.lift_div (fun _ _ _ _ e e' => Option.some.inj (e.symm.trans e')) hf
      (Elems.lift_mono (fun _ _ _ _ _ e => Option.bind_eq_some_iff.1 e) hg) trivial trivial

/-- **The composite under the member typing**: where `f` keeps the member, the composite moves a
    set exactly where `f` and then `g` move it. -/
theorem move_comp_mem {f g : V → Option V} (hf : ∀ x y, f x = some y → mem y = mem x) (X : V) :
    L.move (fun x => (f x).bind g) X = (L.move f X).bind (L.move g) := by
  cases h : L.move f X with
  | some Y => exact (L.move_comp h).symm
  | none =>
    cases h' : L.move (fun x => (f x).bind g) X with
    | none => rfl
    | some Z =>
      have hx := L.nonempty h'
      have := L.tot (f := f) hx hx fun x hxX =>
        let ⟨_, e, _⟩ := L.move_elem h' x hxX
        let ⟨w, hw, _⟩ := Option.bind_eq_some_iff.1 e
        ⟨w, hw, fun y hy => (hf x w hw).trans (L.one hxX hy)⟩
      rw [h] at this; exact nomatch this

/-- **A move writes a value of the set member of the values that the element map writes.** -/
theorem move_member {f : V → Option V} {m mS : M} {X Y : V} (hm : L.member m = some mS)
    (hf : ∀ x y, f x = some y → mem y = m) (h : L.move f X = some Y) : mem Y = mS := by
  obtain ⟨x, hx⟩ := L.nonempty h
  obtain ⟨y, e, hy⟩ := L.move_elem h x hx
  have := L.mem_of hy
  rw [hf x y e, hm] at this; exact (Option.some.inj this).symm

/-- **The lift writes values of the set member of its element's values.** Where the element writes
    values of the member `m` only, the lift writes values of `member m` only. -/
theorem mem_lift {c : Codec V M} {m mS : M} (hm : L.member m = some mS)
    (hc : ∀ v, (c.e v).isSome = true → mem v = m) (v : V)
    (hv : ((L.lift c).e v).isSome = true) : mem v = mS := by
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hv
  have hY' : L.move (c.f .host) v = some Y := (congrFun (L.lift_f c .host) v).symm.trans hY
  obtain ⟨x, hx⟩ := L.nonempty hY'
  obtain ⟨y, e, -⟩ := L.move_elem hY' x hx
  have := L.mem_of hx
  rw [hc x (Option.isSome_iff_exists.mpr ⟨y, e⟩), hm] at this
  exact (Option.some.inj this).symm

/-- A move by a map moves the set by the partial identity on the domain of the map. -/
theorem move_dom {f : V → Option V} {X Y : V} (h : L.move f X = some Y) :
    L.move (fun x => if (f x).isSome then some x else none) X = some X := by
  have he : (fun x => ((if (f x).isSome then some x else none).bind f)) = f := by
    funext x
    cases hx : f x <;> simp [hx]
  have hpid : ∀ x y, (if (f x).isSome then some x else none) = some y → y = x := by
    intro x y hxy
    split at hxy
    · exact (Option.some.inj hxy).symm
    · cases hxy
  have hc := L.move_comp_mem (g := f) (fun x y hxy => by rw [hpid x y hxy]) X
  rw [he, h] at hc
  cases hd : L.move (fun x => if (f x).isSome then some x else none) X with
  | none => rw [hd] at hc; cases hc
  | some Z => rw [L.move_pid hpid hd]

/-- Where a map and its converse cancel on the domain of the map, the move by the map and then by
    the converse is the partial identity on the domain of the move. -/
theorem move_cancel {f g : V → Option V} (hfg : ∀ {x y}, f x = some y → g y = some x)
    {X Y : V} (h : L.move f X = some Y) : L.move g Y = some X := by
  have he : (fun x => (f x).bind g) = fun x => if (f x).isSome then some x else none := by
    funext x
    cases hx : f x with
    | none => rfl
    | some y => simp [hfg hx]
  rw [L.move_comp h, he]
  exact L.move_dom h

/-- The lift writes a value of the member of the set. -/
theorem lift_writes {c : Codec V M}
    (hw : ∀ {μ}, c.μ = some μ → ∀ {t a}, c.e t = some a → mem a = μ) :
    ∀ {μ}, (L.lift c).μ = some μ → ∀ {t a}, (L.lift c).e t = some a → mem a = μ := by
  intro μ hμ t a he
  rw [L.lift_μ] at hμ
  obtain ⟨m, hm, hmS⟩ := Option.bind_eq_some_iff.mp hμ
  exact L.move_member hmS (fun x y hxy => hw hm hxy)
    ((congrFun (L.lift_f c Orient.host) t).symm.trans he)

/-- **The lift keeps the laws.** -/
theorem lawful {c : Codec V M} (h : Lawful mem c) : Lawful mem (L.lift c) where
  inv {o X Y} hf := by
    rw [L.lift_f] at hf ⊢
    exact L.move_cancel h.inv hf
  writes := L.lift_writes h.writes

/-- **The lift moves the stage-local form one layer up**, where the element reads back its write
    and its migration keeps its member. Below the grade, the read of the element is its read cut to
    the grade, so the migration of the cut read keeps the member. -/
theorem sloc {n : Nat} {c : Codec V M} (hs : SLoc depth n c)
    (hr : ∀ {t a}, c.e t = some a → c.p a = some t) (hk : ∀ m, MigKeeps c (mem · = m)) :
    SLoc depth (n + 1) (L.lift c) := by
  intro X T hX hT h
  have h0 : L.move c.p X = some T := (congrFun (L.lift_f c Orient.dual) X).symm.trans h
  let pn : V → Option V := fun a =>
    if depth a ≤ n then (c.p a).bind fun t => if depth t ≤ n then some t else none else none
  have hpn : L.move pn X = some T := by
    refine (L.move_congr fun x hx => ?_).trans h0
    obtain ⟨y, hy, hyT⟩ := L.move_elem h0 x hx
    have hx' := L.d_lt hx
    have hy' := L.d_lt hyT
    simp only [pn, hy, Option.bind_some]
    rw [if_pos (by omega), if_pos (by omega)]
  have hpn_some : ∀ a t, pn a = some t → depth a ≤ n ∧ depth t ≤ n ∧ c.p a = some t := by
    intro a t ha
    simp only [pn] at ha
    split at ha
    · next hda =>
      obtain ⟨u, hu, hut⟩ := Option.bind_eq_some_iff.mp ha
      split at hut
      · next hdu => cases hut; exact ⟨hda, hdu, hu⟩
      · cases hut
    · cases ha
  let mn : V → Option V := fun x => (pn x).bind c.e
  have hmn : ∀ x y, mn x = some y → mem y = mem x := by
    intro x y hxy
    obtain ⟨t, ht, hty⟩ := Option.bind_eq_some_iff.mp hxy
    obtain ⟨-, -, ht'⟩ := hpn_some x t ht
    exact hk (mem x) rfl (Codec.mig_eq_some.mpr ⟨t, ht', hty⟩)
  have hpm : (fun x => (mn x).bind c.p) = pn := by
    funext a
    cases hpa : pn a with
    | none => simp only [mn, hpa, Option.bind_none]
    | some t =>
      obtain ⟨hda, hdt, hp⟩ := hpn_some a t hpa
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs a t hda hdt hp)
      simp only [mn, hpa, Option.bind_some, hw, hr hw]
  have hmX := L.move_comp_mem (g := c.p) hmn X
  rw [hpm, hpn] at hmX
  obtain ⟨Z, hZ, -⟩ := Option.bind_eq_some_iff.mp hmX.symm
  show ((L.lift c).f Orient.host T).isSome = true
  rw [L.lift_f, L.move_comp hpn]
  show (L.move mn X).isSome = true
  rw [hZ]
  rfl

/-- **The lift moves the invariant one layer up** where the migration of the element keeps its
    member. -/
theorem lawfulLe {n : Nat} {c : Codec V M} (h : LawfulLe mem depth n c)
    (hk : ∀ m, MigKeeps c (mem · = m)) : LawfulLe mem depth (n + 1) (L.lift c) where
  retract {X Y} he := by
    have he' : L.move c.e X = some Y := (congrFun (L.lift_f c Orient.host) X).symm.trans he
    show (L.lift c).f Orient.dual Y = some X
    rw [L.lift_f]
    exact L.move_cancel h.retract he'
  writes := L.lift_writes h.writes
  sloc := L.sloc h.sloc h.retract hk

/-- **The lift agrees one layer down**: a set is one layer above its elements. -/
theorem agree {d : Nat} {c₁ c₂ : Codec V M} (h : AgreeLe depth d c₁ c₂) :
    AgreeLe depth (d + 1) (L.lift c₁) (L.lift c₂) :=
  ⟨fun o X hX => by
    rw [L.lift_f, L.lift_f]
    exact L.move_congr fun x hx => h.f o x (by have := L.d_lt hx; omega)⟩

/-- **The lift keeps each half of agreement**: two sets whose element codecs agree on a half agree
    on that half. -/
theorem agreeS {side : Bool} {c d : Codec V M} (h : AgreeS side c d) :
    AgreeS side (L.lift c) (L.lift d) := by
  intro X Y Z hY hZ
  rw [L.lift_f] at hY hZ
  have hcd : L.move (c.f _) X = L.move (d.f _) X := L.move_congr fun x hx => by
    obtain ⟨y, hy, -⟩ := L.move_elem hY x hx
    obtain ⟨z, hz, -⟩ := L.move_elem hZ x hx
    rw [hy, hz, h x y z hy hz]
  exact Option.some.inj (hY.symm.trans (hcd.trans hZ))

/-- **The lift keeps a partial identity**: a set over a codec below the identity is below the
    identity. -/
theorem sub_lift {c : Codec V M} (h : Sub c idCodec) : Sub (L.lift c) idCodec := by
  intro o x y hxy
  rw [L.lift_f] at hxy
  have hp : ∀ a b, c.f o a = some b → b = a := fun a b hab =>
    (Option.some.inj (h o a b hab)).symm
  rw [L.move_pid hp hxy]
  rfl

/-- **A set over a partial identity acts where a set over a narrower element acts**, at an
    orientation. -/
theorem lift_mono (o : Orient) {c d : Codec V M} (hd : Sub d idCodec)
    (h : ∀ w, (c.f o w).isSome = true → (d.f o w).isSome = true) (x : V)
    (hx : ((L.lift c).f o x).isSome = true) : ((L.lift d).f o x).isSome = true := by
  rw [L.lift_f] at hx ⊢
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hx
  have hel : ∀ e, L.elem e x → d.f o e = some e := fun e he => by
    obtain ⟨y, hy, -⟩ := L.move_elem hY e he
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (h e (by rw [hy]; rfl))
    have hze : some e = some z := hd o e z hz
    rw [hz, hze]
  rw [L.move_congr (g := some) hel, L.move_id (L.nonempty hY)]
  rfl

/-- **Two sets over elements that share no datum share no set**, at an orientation, because no
    set is empty. -/
theorem lift_apart {o : Orient} {c d : Codec V M}
    (h : ∀ w, (c.f o w).isSome = true → (d.f o w).isSome = true → False) (x : V)
    (hc : ((L.lift c).f o x).isSome = true) (hd : ((L.lift d).f o x).isSome = true) : False := by
  rw [L.lift_f] at hc hd
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨e, he⟩ := L.nonempty hY
  obtain ⟨y, hy, -⟩ := L.move_elem hY e he
  obtain ⟨z, hz, -⟩ := L.move_elem hZ e he
  exact h e (by rw [hy]; rfl) (by rw [hz]; rfl)

/-- **Two sets over elements that share a datum share the one-element set of the datum**, where
    each element is the identity at its data and the member of the datum has a set member. -/
theorem lift_wit {o : Orient} {c c' : Codec V M}
    (hc : ∀ u, (c.f o u).isSome = true → c.f o u = some u ∧ ∃ mS, L.member (mem u) = some mS)
    (hc' : ∀ u, (c'.f o u).isSome = true → c'.f o u = some u)
    (hu : ∃ u, (c.f o u).isSome = true ∧ (c'.f o u).isSome = true) :
    ∃ v, ((L.lift c).f o v).isSome = true ∧ ((L.lift c').f o v).isSome = true := by
  obtain ⟨u, h1, h2⟩ := hu
  obtain ⟨hid, mS, hmS⟩ := hc u h1
  obtain ⟨X, hX⟩ := L.unit hmS
  have hm : ∀ f : V → Option V, f u = some u → L.move f X = some X := fun f hf => by
    rw [L.move_congr (g := some) (fun x hx => by rw [(hX x).mp hx]; exact hf),
      L.move_id ⟨u, (hX u).mpr rfl⟩]
  refine ⟨X, ?_, ?_⟩
  · rw [L.lift_f, hm _ hid]; rfl
  · rw [L.lift_f, hm _ (hc' u h2)]; rfl

end SetF

/-- **The list former of a meaning**: one summand of the carrier, and its depth law. -/
structure ListA (V Mem : Type) (mem : V → Mem) (d : V → Nat) extends Summand (List V) V Mem mem where
  d_lt : ∀ xs, ∀ x ∈ xs, d x + 1 ≤ d (p.into xs)

/-- **The keyed-map former of a meaning**: one summand onto `MapOf`, and its depth law. -/
structure MapA (V Mem : Type) (mem : V → Mem) (d : V → Nat) extends Summand (MapOf V) V Mem mem where
  d_lt : ∀ (x : MapOf V) k, d (x.get k) + 1 ≤ d (p.into x)

/-! ## The meaning -/

/-- **The meaning of a signature**: one carrier, the member of the side `true`, and the codec of
    each part of the signature from the side `false` to the side `true`. A class over the signature, so the dual universe finds the meaning of the universe,
    and a term family carries no meaning. -/
class Mean (B : Sig) where
  /-- The carrier of both sides. -/
  V : Type
  Mem : Type
  mem : V → Mem
  decM : DecidableEq Mem
  ground : B.Ground → Codec V Mem
  lawful_ground : ∀ g, Lawful mem (ground g)
  carrier_ground : ∀ g, Carrier (ground g)
  /-- A ground writes values of its own member only. -/
  mem_ground : ∀ g v, ((ground g).e v).isSome = true → (ground g).μ = some (mem v)
  eval : (s : Bool) → B.P s → V → Bool
  /-- The predicate at each side that admits every element. -/
  truth : (s : Bool) → B.P s
  eval_truth : ∀ s x, eval s (truth s) x = true
  /-- The depth of a datum, which bounds the stage of a recursive codec. -/
  d : V → Nat
  d_pos : ∀ x, 0 < d x
  list : Option (ListA V Mem mem d)
  map : Option (MapA V Mem mem d)
  set : Option (SetF V Mem mem d)
  /-- The value of a constant. -/
  const : B.K → V



/-- The codecs of a meaning: partial bijections of its carrier, with the member of the meaning. -/
abbrev Mean.C (B : Sig) [Mean B] : Type :=
  Codec (Mean.V (B := B)) (Mean.Mem (B := B))

instance Mean.instDecM {B : Sig} [Mean B] : DecidableEq (Mean.Mem (B := B)) := Mean.decM


/-- **The meaning of a universe**: the meaning of its signature. One instance serves every
    orientation, so the dual universe finds the meaning of the universe, and a lemma finds its
    universe by unification before the instance search. -/
class Sem (S : Syn) where
  mean : Mean S.sig

/-- A meaning of a signature is a meaning of the signature at every orientation. -/
instance Sem.ofMean (B : Sig) (o : Orient) [m : Mean B] : Sem ⟨B, o⟩ := ⟨m⟩

/-- The meaning of the signature of a universe. -/
instance (priority := low) Sem.toMean (S : Syn) [h : Sem S] : Mean S.sig := h.mean

/-! ## The meaning read at a universe

The codecs, the top and the member are the meaning itself, at every orientation, and a universe
reads its formers from the meaning (`Mean.list`, `Mean.map`, `Mean.set`). The predicates and the
depths are read at the orientation of the universe: the analyses read a codec at its caller
side. -/

namespace Syn

section
variable (S : Syn) [Sem S]

/-- The carrier of a universe: the one carrier of its meaning. -/
abbrev V : Type := Mean.V (B := S.sig)

/-- The member of a universe: the member of its meaning. -/
abbrev M : Type := Mean.Mem (B := S.sig)

/-- The codecs of a universe: the codecs of its meaning, at every orientation. -/
abbrev C : Type := Mean.C S.sig
end

variable {S : Syn} [Sem S]

/-- The codec of a primitive. -/
abbrev ground (g : S.Ground) : S.C := Mean.ground g

/-- **The top of a universe is the identity codec of its carrier**: it holds every datum and
    sends each datum to itself, so a codec below it is a partial identity. -/
abbrev top : S.C := idCodec

end Syn

/-! ## The tables of adapters

A table gives each generator of one absolute side its entry function and its exit function. A
universe holds the table of its caller side and the table of its stored side. The denotation
reads the tables at the absolute sides, so the dual universe reads the two tables swapped and
denotes each term by the same codec. -/

/-- **A table of adapters at an absolute side**: the entry function and the exit function of each
    generator of the side. -/
abbrev TableAt (B : Sig) [Mean B] (s : Bool) : Type :=
  B.G s → (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B))

/-- **A table of adapters of a universe**: the table at its caller side. The table of the dual
    universe is the table at the stored side. `Scoped.TOp.run` reads the table at each `held`. -/
abbrev Table (S : Syn) [Sem S] : Type := TableAt S.sig S.o.c

section Tables
variable {B : Sig} [Mean B] {s : Bool}

/-- The pair of one signed generator: the converse swaps the two functions. -/
def TableAt.letter (α : TableAt B s) (x : B.G s × Bool) :
    (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B)) :=
  if x.2 then ((α x.1).2, (α x.1).1) else α x.1

/-- **The pair of a word**: the empty word is the identity, and a word composes its letters,
    the first letter outermost on the caller side. -/
def TableAt.word (α : TableAt B s) : List (B.G s × Bool) →
    (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B))
  | [] => (id, id)
  | x :: k => ((α.letter x).1 ∘ (α.word k).1, (α.word k).2 ∘ (α.letter x).2)

/-- **The tables at each absolute side**, from the table at the caller side of an orientation
    and the table at its stored side. -/
abbrev tables (o : Orient) (α : TableAt B o.c) (β : TableAt B o.s) : (s : Bool) → TableAt B s :=
  Orient.place o α β

end Tables

/-- A union's member: `μ` when unanimous, else `⊤` (the rule `(union)`). -/
def unanimous {M : Type} [DecidableEq M] : List (Option M) → Option M
  | [] => none
  | μ :: μs => if μs.all (· == μ) then μ else none

end Calculus.Alg
