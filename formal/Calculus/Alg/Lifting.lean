import Calculus.Alg.Relations

/-!
# The lifting of a relation through a container

A datum of a container is known by its elements: `elem k u x` says that `u` stands in `x` at the
index `k`, and the elements determine the datum. A family of relations on the elements lifts to a
relation on the data. The lifting is monotone, and keeps the converse, the composite and the
identity, so a law of a former follows from the law of its elements.
-/

namespace Calculus.Alg

/-- **The elements of the data of a container**: `elem k u x` says that `u` stands in `x` at the
    index `k`. Two data with the same elements are one datum. -/
structure Elems (V W K : Type) where
  /-- The data of the container. -/
  dom : V → Prop
  elem : K → W → V → Prop
  ext : ∀ {x y : V}, dom x → dom y → (∀ k u, elem k u x ↔ elem k u y) → x = y

namespace Elems
variable {V W K : Type} {D : Elems V W K}

/-- **The elements at one index**, where no datum is empty: the data are those with an element. -/
def ofMem (elem : W → V → Prop) (ext : ∀ {x y : V}, (∃ u, elem u x) → (∃ u, elem u y) →
    (∀ u, elem u x ↔ elem u y) → x = y) : Elems V W Unit where
  dom x := ∃ u, elem u x
  elem _ := elem
  ext hx hy h := ext hx hy (h ())

/-- **The lifting of a family of relations** through the elements, on the data that `φ` admits. -/
def lift (D : Elems V W K) (φ : V → Prop) (R : K → W → W → Prop) (x y : V) : Prop :=
  ((D.dom x ∧ φ x) ∧ D.dom y ∧ φ y) ∧
    (∀ k u, D.elem k u x → ∃ w, D.elem k w y ∧ R k u w) ∧
    ∀ k w, D.elem k w y → ∃ u, D.elem k u x ∧ R k u w

variable {φ ψ χ : V → Prop} {R S : K → W → W → Prop} {x y z : V}

/-- The lifting is monotone, and reads the relation at the elements only. -/
theorem lift_mono (h : ∀ k u w, D.elem k u x → D.elem k w y → R k u w → S k u w)
    (hR : D.lift φ R x y) : D.lift φ S x y :=
  ⟨hR.1, fun k u hu => let ⟨w, hw, hr⟩ := hR.2.1 k u hu; ⟨w, hw, h k u w hu hw hr⟩,
    fun k w hw => let ⟨u, hu, hr⟩ := hR.2.2 k w hw; ⟨u, hu, h k u w hu hw hr⟩⟩

/-- The lifting commutes with the converse. -/
theorem lift_conv (h : D.lift φ R x y) : D.lift φ (fun k w u => R k u w) y x :=
  ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩

/-- The composite of two liftings is in the lifting of the composite. -/
theorem lift_comp (h : D.lift φ R x y) (h' : D.lift ψ S y z) (hx : χ x) (hz : χ z) :
    D.lift χ (fun k u w => ∃ v, R k u v ∧ S k v w) x z :=
  ⟨⟨⟨h.1.1.1, hx⟩, h'.1.2.1, hz⟩,
    fun k u hu => let ⟨v, hv, hr⟩ := h.2.1 k u hu; let ⟨w, hw, hs⟩ := h'.2.1 k v hv
      ⟨w, hw, v, hr, hs⟩,
    fun k w hw => let ⟨v, hv, hs⟩ := h'.2.2 k w hw; let ⟨u, hu, hr⟩ := h.2.2 k v hv
      ⟨u, hu, v, hr, hs⟩⟩

/-- The lifting of the identity is below the identity: the elements determine the datum. -/
theorem lift_id (h : D.lift φ (fun _ => Eq) x y) : x = y :=
  D.ext h.1.1.1 h.1.2.1 fun k _ =>
    ⟨fun hu => let ⟨_, hw, e⟩ := h.2.1 k _ hu; e ▸ hw,
      fun hw => let ⟨_, hu, e⟩ := h.2.2 k _ hw; e ▸ hu⟩

/-- A relation that holds of each element and itself lifts to the datum and itself. -/
theorem lift_refl (hF : D.dom x) (hφ : φ x) (h : ∀ k u, D.elem k u x → R k u u) : D.lift φ R x x :=
  ⟨⟨⟨hF, hφ⟩, hF, hφ⟩, fun k u hu => ⟨u, hu, h k u hu⟩, fun k u hu => ⟨u, hu, h k u hu⟩⟩

/-- **A functional relation divides out of a composite**: from the converse, the composite and the
    order. -/
theorem lift_div (hf : ∀ k u w w', R k u w → R k u w' → w = w') (h : D.lift φ R x y)
    (h' : D.lift ψ (fun k u w => ∃ v, R k u v ∧ S k v w) x z) (hy : χ y) (hz : χ z) :
    D.lift χ S y z :=
  lift_mono (fun k _ _ _ _ ⟨_, hr, _, hr', hs⟩ => hf k _ _ _ hr' hr ▸ hs)
    (lift_comp (lift_conv h) h' hy hz)

/-- The lifting reads its data and its relation up to equivalence. -/
theorem lift_iff (hφ : ∀ v, φ v ↔ ψ v) (h : ∀ k u w, R k u w ↔ S k u w) :
    D.lift φ R x y ↔ D.lift ψ S x y := by simp only [lift, hφ, h]

/-- **The elements on the presence lift**: each element of a datum is present. -/
def present (D : Elems V V K) : Elems V (Option V) K where
  dom := D.dom
  elem k w x := ∃ u, w = some u ∧ D.elem k u x
  ext hx hy h := D.ext hx hy fun k u =>
    ⟨fun hu => let ⟨_, e, h'⟩ := (h k (some u)).1 ⟨u, rfl, hu⟩; Option.some.inj e ▸ h',
      fun hu => let ⟨_, e, h'⟩ := (h k (some u)).2 ⟨u, rfl, hu⟩; Option.some.inj e ▸ h'⟩

/-- The lifting on the presence lift is the lifting, where the relation of a present element is the
    relation of the element. -/
theorem lift_present {D : Elems V V K} {R : K → V → V → Prop} {R' : K → Option V → Option V → Prop}
    (h : ∀ k u w', R' k (some u) w' ↔ ∃ w, R k u w ∧ w' = some w) :
    D.lift φ R x y ↔ D.present.lift φ R' x y := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, ?_⟩
    · rintro k _ ⟨u, rfl, hu⟩; obtain ⟨w, hw, hr⟩ := h1 k u hu
      exact ⟨_, ⟨w, rfl, hw⟩, (h k u _).2 ⟨w, hr, rfl⟩⟩
    · rintro k _ ⟨w, rfl, hw⟩; obtain ⟨u, hu, hr⟩ := h2 k w hw
      exact ⟨_, ⟨u, rfl, hu⟩, (h k u _).2 ⟨w, hr, rfl⟩⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun k u hu => ?_, fun k w hw => ?_⟩
    · obtain ⟨_, ⟨w, rfl, hw⟩, hr⟩ := h1 k _ ⟨u, rfl, hu⟩
      obtain ⟨_, hr', e⟩ := (h k u _).1 hr; cases e; exact ⟨w, hw, hr'⟩
    · obtain ⟨_, ⟨u, rfl, hu⟩, hr⟩ := h2 k _ ⟨w, rfl, hw⟩
      obtain ⟨_, hr', e⟩ := (h k u _).1 hr; cases e; exact ⟨u, hu, hr'⟩

end Elems

/-! ## A codec that is a lifting

Each law of a former is an inequation of relations: the converse, the composite, the order and the
identity build it. The lifting keeps each of these, so one proof serves each former. -/

section IsLift
variable {V M W K : Type} {D : Elems V W K} {φ ψ : V → Prop}
  {R S : Orient → K → W → W → Prop} {c d : Codec V M}

/-- **The codec is a lifting**: its graph at each orientation is the lifting of a family of
    relations on the elements. -/
def IsLift (D : Elems V W K) (φ : V → Prop) (R : Orient → K → W → W → Prop) (c : Codec V M) : Prop :=
  ∀ o x y, c.f o x = some y ↔ D.lift φ (R o) x y

/-- **The existence half**: the codec answers where the relation answers at each element. -/
def Total (D : Elems V W K) (φ : V → Prop) (R : Orient → K → W → W → Prop) (c : Codec V M) : Prop :=
  ∀ o x, D.dom x → φ x → (∀ k u, D.elem k u x → ∃ w, R o k u w) → (c.f o x).isSome = true

/-- Two liftings agree where the two relations at each index give one answer. -/
theorem IsLift.agree {o : Orient} (hc : IsLift D φ R c) (hd : IsLift D ψ S d)
    (h : ∀ k u w w', R o k u w → S o k u w' → w = w') : Agree o c d := fun x y z hy hz =>
  Elems.lift_id (φ := fun _ => True) (Elems.lift_mono (fun k _ _ _ _ ⟨_, hr, hs⟩ => h k _ _ _ hr hs)
    (Elems.lift_comp (Elems.lift_conv ((hc o x y).1 hy)) ((hd o x z).1 hz) trivial trivial))

/-- A lifting at one orientation inverts the lifting at another where each relation does. -/
theorem IsLift.back {o o' : Orient} (hc : IsLift D φ R c) (h : ∀ k u w, R o k u w → R o' k w u)
    {x y : V} (hxy : c.f o x = some y) : c.f o' y = some x :=
  (hc o' y x).2 (Elems.lift_mono (fun k _ _ _ _ => h k _ _) (Elems.lift_conv ((hc o x y).1 hxy)))

/-- A lifting of relations below the identity is below the identity. -/
theorem IsLift.sub_id (hc : IsLift D φ R c) (h : ∀ o k u w, R o k u w → u = w) : Sub c idCodec :=
  fun o x y hxy => congrArg some
    (Elems.lift_id (Elems.lift_mono (fun k u w _ _ => h o k u w) ((hc o x y).1 hxy)))

/-- **The migration of a lifting is the lifting of the composite**, where the read succeeds at a
    datum that the composite relates. -/
theorem IsLift.mig (hc : IsLift D φ R c)
    (hf : ∀ k u w w', R .dual k u w → R .dual k u w' → w = w') {a b : V}
    (hr : D.lift φ (fun k u w => ∃ v, R .dual k u v ∧ R .host k v w) a b → (c.p a).isSome) :
    c.mig a = some b ↔ D.lift φ (fun k u w => ∃ v, R .dual k u v ∧ R .host k v w) a b := by
  constructor
  · intro h
    obtain ⟨t, hp, he⟩ := Codec.mig_eq_some.mp h
    have h1 := (hc _ _ _).1 hp
    have h2 := (hc _ _ _).1 he
    exact Elems.lift_comp h1 h2 h1.1.1.2 h2.1.2.2
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hr h)
    have h1 := (hc _ _ _).1 ht
    exact Codec.mig_of ht ((hc _ _ _).2 (Elems.lift_div hf h1 h h1.1.2.2 h.1.2.2))

end IsLift

end Calculus.Alg
