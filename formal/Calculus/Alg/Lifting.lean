import Calculus.Alg.Codec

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

end Elems

end Calculus.Alg
