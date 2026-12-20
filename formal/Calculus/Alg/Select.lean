import Calculus.Alg.Agree

/-!
# Selection of options: the adjoint triple along the option map

A union is a family `o : I → Codec V M` of options. Each option has two legs: the values that it writes
and the attributes that it reads. The option map `π` sends a datum to the options over the datum. This
file states selection as the three functors along `π` on the subsets of the options and of the data.

* `preV o K` is the preimage `π*(K)` on the value leg: the values that an option of `K` writes.
* `extractF o A` is `∀_π(A)`: the options whose every written value lies in `A`. It is right adjoint to
  `preV` for every family (`extract_adj`).
* `narrowV o A` is `∃_π(A)`: the options that write some value of `A`. It is left adjoint to the
  universal preimage for every family (`narrowV_adj`). Where no two options write one value, the two
  preimages agree on the written values (`preVAll_iff`), so the three functors form one triple
  `∃_π ⊣ π* ⊣ ∀_π`.
* `preS o K` is the preimage on the stored leg: the attributes that an option of `K` reads. This is the
  guard of a selection. For a family that writes compatibly, the guard is the image of `preV o K`
  (`preS_image`): the guard reads exactly the rows that the kept options write.
* `narrowS o B` selects on the stored leg. Along the image of the family, it is `narrowV`
  (`narrowS_image`): one map `π`, read at either leg.
* A pattern that is a codec `P` gives two sets: the values that `P` writes and the attributes that `P`
  reads.
* A refinement of the options into pieces keeps `∃` and `∀` along the refinement map
  (`narrowV_refine`, `extractF_refine`).
-/

namespace Calculus.Alg

variable {V M I : Type}

/-! ## The functors along the option map -/

/-- **The preimage on the value leg**, `π*(K)`: the values that an option of `K` writes. -/
def preV (o : I → Codec V M) (K : I → Prop) (v : V) : Prop := ∃ i, K i ∧ ((o i).e v).isSome

/-- **The universal preimage on the value leg**: the values that only options of `K` write. -/
def preVAll (o : I → Codec V M) (K : I → Prop) (v : V) : Prop := ∀ i, ((o i).e v).isSome → K i

/-- **The preimage on the stored leg**, the guard: the attributes that an option of `K` reads. -/
def preS (o : I → Codec V M) (K : I → Prop) (a : V) : Prop := ∃ i, K i ∧ ((o i).p a).isSome

/-- **Extraction**, `∀_π(A)`: the options whose every written value lies in `A`. -/
def extractF (o : I → Codec V M) (A : V → Prop) (i : I) : Prop := ∀ v, ((o i).e v).isSome → A v

/-- **Narrowing on the value leg**, `∃_π(A)`: the options that write some value of `A`. -/
def narrowV (o : I → Codec V M) (A : V → Prop) (i : I) : Prop := ∃ v, ((o i).e v).isSome ∧ A v

/-- **Narrowing on the stored leg**: the options that read some attribute of `B`. -/
def narrowS (o : I → Codec V M) (B : V → Prop) (i : I) : Prop := ∃ a, ((o i).p a).isSome ∧ B a

/-- **The image of a set of values** under the family: the attributes that an option writes from it. -/
def imageF (o : I → Codec V M) (A : V → Prop) (a : V) : Prop := ∃ i v, A v ∧ (o i).e v = some a

/-! ## The adjunctions -/

/-- **Extraction is right adjoint to the preimage**, for every family: `π*(K) ⊆ A ↔ K ⊆ ∀_π(A)`. -/
theorem extract_adj (o : I → Codec V M) (K : I → Prop) (A : V → Prop) :
    (∀ v, preV o K v → A v) ↔ (∀ i, K i → extractF o A i) :=
  ⟨fun h i hi v hv => h v ⟨i, hi, hv⟩, fun h _ ⟨i, hi, hv⟩ => h i hi _ hv⟩

/-- **Narrowing is left adjoint to the universal preimage**, for every family:
    `∃_π(A) ⊆ K ↔ A ⊆ π*∀(K)`. -/
theorem narrowV_adj (o : I → Codec V M) (K : I → Prop) (A : V → Prop) :
    (∀ i, narrowV o A i → K i) ↔ (∀ v, A v → preVAll o K v) :=
  ⟨fun h v hv i hi => h i ⟨v, hi, hv⟩, fun h i ⟨v, hi, hv⟩ => h v hv i hi⟩

/-- **The two preimages agree where the option map is a function.** Where no two options write one
    value, a written value lies under one option, and the universal preimage is the preimage. So on
    the written values, `∃_π ⊣ π* ⊣ ∀_π`. -/
theorem preVAll_iff {o : I → Codec V M} {K : I → Prop}
    (hd : ∀ i j v, ((o i).e v).isSome → ((o j).e v).isSome → i = j) {v : V}
    (hv : ∃ i, ((o i).e v).isSome) : preVAll o K v ↔ preV o K v :=
  ⟨fun h => let ⟨i, hi⟩ := hv; ⟨i, h i hi, hi⟩,
    fun ⟨i, hK, hi⟩ j hj => hd i j v hi hj ▸ hK⟩

/-! ## The two legs of one map -/

variable {member : V → M}

/-- **Narrowing on the stored leg, along the image, is narrowing on the value leg.** The selection
    reads one map `π`: a set of values and its image select the same options. The direction from the
    value leg needs no agreement. The direction from the stored leg reads the agreement of the reads:
    an attribute that two options read gives one value. -/
theorem narrowS_image {o : I → Codec V M} (hl : ∀ i, Lawful member (o i))
    (ha : ∀ i j, Agree Orient.dual (o i) (o j)) (A : V → Prop) (i : I) :
    narrowS o (imageF o A) i ↔ narrowV o A i := by
  constructor
  · rintro ⟨a, hai, j, v, hA, hje⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hai
    have hwv : w = v := ha i j a w v hw ((hl j).retract hje)
    subst hwv
    exact ⟨w, by rw [(hl i).canon hw]; rfl, hA⟩
  · rintro ⟨v, hiv, hA⟩
    obtain ⟨a, hea⟩ := Option.isSome_iff_exists.mp hiv
    exact ⟨a, by rw [(hl i).retract hea]; rfl, i, v, hA, hea⟩

/-- **The guard is the image of the kept values.** For a family whose writes agree, the attributes
    that the options of `K` read are the attributes that the options write from the values of `K`. So
    the guard of a selection reads exactly the rows that the kept options write. -/
theorem preS_image {o : I → Codec V M} (hl : ∀ i, Lawful member (o i))
    (ha : ∀ i j, Agree Orient.host (o i) (o j)) (K : I → Prop) (a : V) :
    preS o K a ↔ imageF o (preV o K) a := by
  constructor
  · rintro ⟨i, hK, hp⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp
    have he := (hl i).canon hw
    exact ⟨i, w, ⟨i, hK, by rw [he]; rfl⟩, he⟩
  · rintro ⟨j, v, ⟨i, hK, hiv⟩, hje⟩
    obtain ⟨a', hia⟩ := Option.isSome_iff_exists.mp hiv
    have haa : a' = a := ha i j v a' a hia hje
    subst haa
    exact ⟨i, hK, by rw [(hl i).retract hia]; rfl⟩

/-! ## A pattern that is a codec -/

/-! ## A refinement of the options -/

/-- **Narrowing commutes with a refinement.** Pieces `q` refine the options along `ρ` where the values
    that an option writes are the values that its pieces write. Then `∃_π = ∃_ρ ∘ ∃_π'`: an option is
    kept exactly when one of its pieces is kept. -/
theorem narrowV_refine {J : Type} {o : I → Codec V M} {q : J → Codec V M} {ρ : J → I}
    (cover : ∀ i v, ((o i).e v).isSome ↔ ∃ j, ρ j = i ∧ ((q j).e v).isSome) (A : V → Prop) (i : I) :
    narrowV o A i ↔ ∃ j, ρ j = i ∧ narrowV q A j := by
  constructor
  · rintro ⟨v, hv, hA⟩
    obtain ⟨j, hj, hq⟩ := (cover i v).mp hv
    exact ⟨j, hj, v, hq, hA⟩
  · rintro ⟨j, hj, v, hq, hA⟩
    exact ⟨v, (cover i v).mpr ⟨j, hj, hq⟩, hA⟩

/-- **Extraction commutes with a refinement, through `∀`.** Under the same cover, `∀_π = ∀_ρ ∘ ∀_π'`:
    an option is kept exactly when each of its pieces is kept. A selection that keeps the pieces inside
    the pattern is `∀_π'`, at the grain of the pieces, and not `∀_π`. -/
theorem extractF_refine {J : Type} {o : I → Codec V M} {q : J → Codec V M} {ρ : J → I}
    (cover : ∀ i v, ((o i).e v).isSome ↔ ∃ j, ρ j = i ∧ ((q j).e v).isSome) (A : V → Prop) (i : I) :
    extractF o A i ↔ ∀ j, ρ j = i → extractF q A j := by
  constructor
  · intro h j hj v hq
    exact h v ((cover i v).mpr ⟨j, hj, hq⟩)
  · intro h v hv
    obtain ⟨j, hj, hq⟩ := (cover i v).mp hv
    exact h j hj v hq

end Calculus.Alg
