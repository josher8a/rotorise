-- `Finset` and `Fintype`, for the key set of a map and for the elements of a set: a map writes
-- where every entry writes, and `Fintype` decides that quantifier. No other declaration of the
-- algebra needs the two.
import Mathlib.Data.Fintype.Basic
import Calculus.Alg.Codec

/-!
# The image of a set and the keyed map, over any key type

A set codec moves the elements of a set. `setImage` is that move: the image is defined when
every element is defined and no two elements collide. Its two laws read the pair of the element
codec, so they take the carrier as a parameter.
-/

namespace Calculus.Alg

/-- **Two finite sets are equal where each holds the members of the other.** The comparison
    reaches no route to `Classical.choice` that `Finset.decidableEq` adds. -/
def decFinset {α : Type} [DecidableEq α] (s t : Finset α) : Decidable (s = t) :=
  decidable_of_iff ((∀ x ∈ s, x ∈ t) ∧ ∀ x ∈ t, x ∈ s)
    ⟨fun h => Finset.ext fun x => ⟨h.1 x, h.2 x⟩, fun h => h ▸ ⟨fun _ h => h, fun _ h => h⟩⟩

/-! ## The image of a set -/

section SetImage
variable {V M : Type} {member : V → M}

/-- **The set image.** Map a finite set through a partial function, refusing if an element
    fails. Two elements that map to one value give one element of the image.

    A write never merges two elements: the retraction makes the write injective. A read merges two stored elements where an alternate reader reads both as
    one value, and the merge is the migration. The image is `Finset.image`, whose membership
    reaches `Classical.choice` through the same `Finset` routes as `Finset.attach`. -/
def setImage {α β : Type} [DecidableEq β]
    (f : α → Option β) (S : Finset α) : Option (Finset β) :=
  if h : ∀ x ∈ S, (f x).isSome then
    some (S.attach.image fun x => (f x.1).get (h x.1 x.2))
  else none

/-- Every element of the source maps. -/
theorem setImage_some {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    {T : Finset β} (h : setImage f S = some T) : ∀ x ∈ S, (f x).isSome := by
  unfold setImage at h
  split at h
  · next hall => exact hall
  · exact nomatch h

/-- …and the image contains exactly the elements' images. -/
theorem mem_setImage {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    {T : Finset β} (h : setImage f S = some T) (y : β) :
    y ∈ T ↔ ∃ x ∈ S, f x = some y := by
  unfold setImage at h
  split at h
  · next hall =>
    injection h with h
    subst h
    constructor
    · intro hy
      obtain ⟨x, -, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x.1, x.2, by rw [← hxy]; exact (Option.some_get (hall x.1 x.2)).symm⟩
    · rintro ⟨x, hx, hfx⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, by rw [Option.get_of_mem (hall x hx) hfx]⟩
  · exact nomatch h

/-- A non-empty set has a non-empty image. -/
theorem setImage_nonempty {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    {T : Finset β} (h : setImage f S = some T) (hs : S.Nonempty) : T.Nonempty := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (setImage_some h x hx)
  exact ⟨y, (mem_setImage h y).mpr ⟨x, hx, hy⟩⟩

/-- **The constructor for `setImage`.** Given that every element maps, and a candidate image with
    the right membership, the image *is* that candidate. -/
theorem setImage_eq {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    {U : Finset β}
    (hall : ∀ x ∈ S, (f x).isSome)
    (hmem : ∀ y, y ∈ U ↔ ∃ x ∈ S, f x = some y) :
    setImage f S = some U := by
  unfold setImage
  rw [dif_pos hall]
  congr 1
  apply Finset.ext
  intro y
  rw [hmem y, Finset.mem_image]
  constructor
  · rintro ⟨x, -, hxy⟩
    exact ⟨x.1, x.2, by rw [← hxy]; exact (Option.some_get (hall x.1 x.2)).symm⟩
  · rintro ⟨x, hx, hfx⟩
    exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, by rw [Option.get_of_mem (hall x hx) hfx]⟩

/-- One failing element sinks the image. -/
theorem setImage_none_of {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    {x : α} (hx : x ∈ S) (hf : f x = none) : setImage f S = none := by
  unfold setImage
  rw [dif_neg]
  intro hall
  have := hall x hx
  rw [hf] at this
  exact absurd this (by simp)

/-- The image succeeds when every element maps. -/
theorem setImage_isSome_of {α β : Type} [DecidableEq β] {f : α → Option β} {S : Finset α}
    (hall : ∀ x ∈ S, (f x).isSome) :
    (setImage f S).isSome = true := by
  unfold setImage
  rw [dif_pos hall]
  rfl


end SetImage

/-! ## The fields of an object

A field and a rest policy each carry a codec. The presence guards and the rest codec read the
shape of a field and never its codec, so each one takes the carrier as a parameter, and the
key type too. -/

/-- A field, denoted: presence marker plus the attribute pair. A `fill` reads an absent name as
    the value `v`, and its write requires the name. -/
inductive FieldSem (V M : Type) where
  | req (c : Codec V M)
  | opt (c : Codec V M)
  | fill (c : Codec V M) (v : V)

/-- A rest policy, denoted. -/
inductive RestSem (V M : Type) where
  | refuse
  | codec (c : Codec V M)

section Fields
variable {V M : Type}

/-- The codec of a field. -/
def FieldSem.codec : FieldSem V M → Codec V M
  | .req c => c
  | .opt c => c
  | .fill c _ => c

/-- **A slot at absence, at an orientation**: a `req` slot refuses; a `fill` refuses on the
    write and reads `v`; every other slot, an undeclared name included, stays absent. -/
def absentOf (o : Orient) : Option (FieldSem V M) → Option (Option V)
  | some (.req _) => none
  | some (.fill _ v) => bif o.c then some (some v) else none
  | _ => some none

/-- The rest policy's codec, where it has one. -/
def rcOf : RestSem V M → Option (Codec V M)
  | .codec c => some c
  | _ => none

variable {R : Codec V M → Codec V M → Prop}

end Fields

end Calculus.Alg

namespace Calculus

/-! ## The keyed map

A key *set* with a function on it, which is what a stored map is, and what the field table is
one stratum up. A `List (String × α)` admits two orderings of one payload and a repeated key;
both are properties of this type instead.

The keys are strings. The store reads a name as a string, and so does the term language: the
field table is a `MapOf` of slots. Nothing about it is codec-shaped: a `Finset`, a function, and
a lookup.

**The structure keeps its name `Calculus.MapOf`, outside `Alg`.** Code extends it
(`MapOf.at`, `MapOf.ofFun`) and reaches each extension by field notation. An abbreviation
over a generic structure sends field notation to the generic namespace, where no extension is. -/

/-- A map's payload: the key set, and the values on it. A dependent pair rather than a
    list of pairs, because that is what a stored map is. -/
structure MapOf (α : Type) where
  keys : Finset String
  get  : {k // k ∈ keys} → α

/-- Two map payloads are equal when their name sets are and their values agree on them.
    The dependent pair needs this said once, where a list gets it from `List.ext`. -/
theorem MapOf.ext {α : Type} {p q : MapOf α} (hk : p.1 = q.1)
    (hf : ∀ k (h₁ : k ∈ p.1) (h₂ : k ∈ q.1), p.2 ⟨k, h₁⟩ = q.2 ⟨k, h₂⟩) : p = q := by
  obtain ⟨kp, fp⟩ := p
  obtain ⟨kq, fq⟩ := q
  cases hk
  exact congrArg (MapOf.mk kp) (funext fun k => hf k.1 k.2 k.2)

/-- The value a `MapOf` gives a name, where it gives one — the lookup a key set with a
    function on it has. Generic because the *term*'s field table needs it too. -/
def MapOf.at {α : Type} (m : MapOf α) (k : String) : Option α :=
  if h : k ∈ m.keys then some (m.get ⟨k, h⟩) else none

/-- A declared name is one the table's key set carries, and conversely. -/
theorem MapOf.at_eq_some {α : Type} {m : MapOf α} {k : String} {x : α} :
    m.at k = some x ↔ ∃ h : k ∈ m.keys, m.get ⟨k, h⟩ = x := by
  simp only [MapOf.at]
  by_cases h : k ∈ m.1
  · rw [dif_pos h]
    exact ⟨fun he => ⟨h, Option.some.inj he⟩, fun ⟨_, he⟩ => by rw [← he]⟩
  · rw [dif_neg h]
    exact Iff.intro (fun he => nomatch he) (fun ⟨h', _⟩ => absurd h' h)

/-- Every key of the table is declared, at the value the table gives it. -/
theorem MapOf.at_of_mem {α : Type} {m : MapOf α} (k : {k // k ∈ m.1}) :
    m.at k.1 = some (m.2 k) := by
  simp only [MapOf.at, dif_pos k.2]

/-- An undeclared name has no value. -/
theorem MapOf.at_none {α : Type} {m : MapOf α} {k : String} (h : k ∉ m.keys) : m.at k = none := by
  simp only [MapOf.at, dif_neg h]

/-- **A map is its lookup**: two maps with one lookup are one map. -/
theorem MapOf.ext_at {α : Type} {p q : MapOf α} (h : ∀ k, p.at k = q.at k) : p = q := by
  refine MapOf.ext (Finset.ext fun k => ?_) fun k h₁ h₂ => ?_
  · have := h k
    simp only [MapOf.at] at this
    constructor
    · intro hk; exact Decidable.byContradiction fun hn => by simp [hk, hn] at this
    · intro hk; exact Decidable.byContradiction fun hn => by simp [hk, hn] at this
  · have := h k; simp only [MapOf.at, dif_pos h₁, dif_pos h₂] at this; exact Option.some.inj this

/-- The map of a partial function on names, inside a finite bound: the names where the
    function answers, each at its answer. -/
def MapOf.ofFun {α : Type} (ks : Finset String) (g : String → Option α) : MapOf α :=
  ⟨ks.filter fun k => (g k).isSome, fun k => (g k.1).get (Finset.mem_filter.mp k.2).2⟩

/-- The lookup of `MapOf.ofFun` is the function, when the function answers nothing outside
    the bound. -/
theorem MapOf.at_ofFun {α : Type} {ks : Finset String} {g : String → Option α}
    (hg : ∀ k, k ∉ ks → g k = none) (k : String) : (MapOf.ofFun ks g).at k = g k := by
  unfold MapOf.ofFun MapOf.at
  split
  · next h => simp
  · next h =>
    simp only [Finset.mem_filter, not_and] at h
    rcases Decidable.em (k ∈ ks) with hk | hk
    · cases hgk : g k with
      | none => rfl
      | some x => rw [hgk] at h; exact absurd rfl (h hk)
    · exact (hg k hk).symm

/-- **The write of the store at one name**: the name holds the value, and every other name keeps
    its value. -/
def MapOf.put {V : Type} (m : MapOf V) (k : String) (x : V) : MapOf V :=
  MapOf.ofFun (insert k m.keys) fun j => if j = k then some x else m.at j

/-- A lookup after a write at one name. -/
theorem MapOf.put_at {V : Type} (m : MapOf V) (k : String) (x : V) (j : String) :
    (m.put k x).at j = if j = k then some x else m.at j := by
  unfold MapOf.put
  refine MapOf.at_ofFun (fun j hj => ?_) j
  have hk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
  have hm : j ∉ m.keys := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
  rw [if_neg hk, MapOf.at_none hm]

/-- **A family with an element at each name of a list is a map with these names.** -/
theorem MapOf.of_family {V : Type} {R : String → V → Prop} :
    ∀ {l : List String}, (∀ k ∈ l, ∃ w, R k w) →
      ∃ m : MapOf V, ∀ k, (∃ w, m.at k = some w ∧ R k w) ∨ (m.at k = none ∧ k ∉ l)
  | [], _ => ⟨⟨∅, fun k => absurd k.2 (Finset.notMem_empty _)⟩, fun k =>
      .inr ⟨MapOf.at_none (Finset.notMem_empty k), List.not_mem_nil⟩⟩
  | n :: l, h => by
    obtain ⟨w, hw⟩ := h n List.mem_cons_self
    obtain ⟨m, hm⟩ := of_family fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨m.put n w, fun k => ?_⟩
    rw [MapOf.put_at]
    rcases Decidable.em (k = n) with rfl | hkn
    · rw [if_pos rfl]; exact .inl ⟨w, rfl, hw⟩
    · rw [if_neg hkn]
      exact (hm k).imp id fun h => ⟨h.1, fun hk => (List.mem_cons.mp hk).elim hkn h.2⟩

/-! ### The monoid of records

Two maps join by the union of their names. At a shared name the left value stands, so the union
is associative with no premise. A product of two closed objects reads this union of their slot
tables, and the product needs disjoint names only for its meaning. -/

/-- The union of two maps: the names of both, the left value first at a shared name. -/
def MapOf.union {α : Type} (m m' : MapOf α) : MapOf α :=
  MapOf.ofFun (m.keys ∪ m'.keys) fun k => (m.at k).or (m'.at k)

/-- A map with each value sent through `g`, on the same names. -/
def MapOf.map {α β : Type} (g : α → β) (m : MapOf α) : MapOf β := ⟨m.keys, fun k => g (m.get k)⟩

end Calculus
