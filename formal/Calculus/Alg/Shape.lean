import Calculus.Alg.Recursion

/-!
# The shape of a container operation

A container operation reads a datum by its elements, and one codec reads each element. The shape
states which codec reads each index, and what each index answers at absence. An operation with a
shape is the lifting of its slots, so each law of a container operation has one proof: the
agreement, the inverse, the member, the order, the canonical read, the domain and the apartness.
-/

namespace Calculus.Alg

variable {V M K P Q : Type} {member : V → M} {depth : V → Nat}

/-- **The shape of a container operation**: the data that it admits, the position that reads each
    index, and the answer of each index at absence. -/
structure Shape (D : Elems V (Option V) K) (P : Type) where
  admits : V → Prop
  row : K → Option P
  absent : Orient → K → Option (Option V)

namespace Shape
variable {D : Elems V (Option V) K}

/-- **The slot of an index**: the codec of its position, on the presence lift. -/
def slot (s : Shape D P) (a : P → Codec V M) (o : Orient) (k : K) : Option V → Option V → Prop
  | some u, w => ∃ p v, s.row k = some p ∧ (a p).f o u = some v ∧ w = some v
  | none, w => s.absent o k = some w

/-- **An operation holds a shape**: the operation is the lifting of the slots, and each fact that a
    container supplies. A container gives each element a sort, and the operation answers in the sort
    of the elements. -/
structure Holds (member : V → M) (depth : V → Nat) (s : Shape D P) (run : (P → Codec V M) → Codec V M)
    {T : Type} (sort : V → T) : Prop where
  lift : ∀ a, IsLift D s.admits (s.slot a) (run a)
  /-- An element stands one layer below its datum. -/
  under : ∀ {k u x}, D.elem k (some u) x → depth u + 1 ≤ depth x
  /-- **The stamp**: the member of the codec is the member of each datum whose elements hold the
      members of their positions. -/
  stamp : ∀ {a m y}, (run a).μ = some m → D.dom y →
    (∀ k w, D.elem k (some w) y → ∃ p, s.row k = some p ∧ ∀ m', (a p).μ = some m' → member w = m') →
    member y = m
  /-- **The existence half**: the operation answers at `y` where each slot answers in the sort of
      the elements of one datum `x`. -/
  free : ∀ {a o x y}, D.dom x → D.dom y → s.admits y → (∀ k w, D.elem k w y → ∃ v, s.slot a o k w v ∧
    ∀ u' v', D.elem k (some u') x → v = some v' → sort v' = sort u') → ((run a).f o y).isSome = true
  /-- **The elements at one index of one datum share a sort**, on the presence lift. -/
  one : ∀ {k w w' x}, D.elem k w x → D.elem k w' x → w.map sort = w'.map sort
  /-- An index that keeps absence keeps absence at each orientation. -/
  opt : ∀ {o k}, s.absent o k = some none → ∀ o', s.absent o' k = some none
  /-- An index answers absence with a datum on the caller side only. -/
  fill : ∀ {o k v}, s.absent o k = some (some v) → o.c = true

variable {s : Shape D P} {s' : Shape D Q} {run : (P → Codec V M) → Codec V M}
  {run' : (Q → Codec V M) → Codec V M} {T T' : Type} {sort : V → T} {sort' : V → T'}
  {a a' : P → Codec V M} {b : Q → Codec V M} {n : Nat} {o o' : Orient}

/-- **A container adds one layer to the agreement below a depth.** -/
theorem Holds.agreeLe (H : s.Holds member depth run sort) (ha : ∀ p, AgreeLe depth n (a p) (a' p)) :
    AgreeLe depth (n + 1) (run a) (run a') :=
  (H.lift a).agreeLe (H.lift a') (Q := fun w => ∀ u, w = some u → depth u ≤ n)
    (fun k w x hm hx u e => by subst e; have := H.under hm; omega) fun o k w w' hq => by
      cases w with
      | none => exact Iff.rfl
      | some u => have e := fun p => (ha p).f o u (hq u rfl); simp only [slot, e]

/-- A container with no fill, over codecs below the identity, is below the identity. -/
theorem Holds.sub_id (H : s.Holds member depth run sort) (hf : ∀ o k v, s.absent o k ≠ some (some v))
    (ha : ∀ p, Sub (a p) idCodec) : Sub (run a) idCodec :=
  (H.lift a).sub_id fun o k u w hr => by
    cases u with
    | none =>
      cases w with
      | none => rfl
      | some v => exact absurd hr (hf o k v)
    | some u => obtain ⟨p, v, -, hv, rfl⟩ := hr; exact ha p o u v hv

/-- **A container inverts where each position inverts**, at an orientation with no fill. -/
theorem Holds.inv (H : s.Holds member depth run sort) (hf : ∀ k v, s.absent o k ≠ some (some v))
    (ha : ∀ p u w, (a p).f o u = some w → (a p).f o' w = some u) {x y : V}
    (hxy : (run a).f o x = some y) : (run a).f o' y = some x :=
  (H.lift a).back (fun k u w hr => by
    cases u with
    | none =>
      cases w with
      | none => exact H.opt hr o'
      | some v => exact absurd hr (hf k v)
    | some u => obtain ⟨p, v, hp, hv, rfl⟩ := hr; exact ⟨p, u, hp, ha p u v hv, rfl⟩) hxy

/-- **A container writes values of its member** where each position does. -/
theorem Holds.writes (H : s.Holds member depth run sort)
    (ha : ∀ p {μ}, (a p).μ = some μ → ∀ {t y}, (a p).e t = some y → member y = μ) {μ : M}
    (hμ : (run a).μ = some μ) {t y : V} (he : (run a).e t = some y) : member y = μ := by
  have l := (H.lift a .host t y).1 he
  refine H.stamp hμ l.1.2.1 fun k w hw => ?_
  obtain ⟨u, -, hr⟩ := l.2.2 k _ hw
  cases u with
  | none => exact nomatch H.fill hr
  | some u => obtain ⟨p, v, hp, hv, e⟩ := hr; cases e; exact ⟨p, hp, fun _ hm => ha p hm hv⟩

/-- **A container keeps the laws**, where no index fills. -/
theorem Holds.lawful (H : s.Holds member depth run sort) (hf : ∀ o k v, s.absent o k ≠ some (some v))
    (ha : ∀ p, Lawful member (a p)) : Lawful member (run a) where
  inv {o} := H.inv (hf o) fun p _ _ => (ha p).inv
  writes := H.writes fun p => (ha p).writes

/-- **A container moves the stage-local form one layer up.** -/
theorem Holds.sloc (H : s.Holds member depth run sort) (ha : ∀ p, SLoc depth n (a p))
    (hW : ∀ o k v, s.absent o k = some (some v) → depth v ≤ n →
      ∃ p, s.row k = some p ∧ ((a p).e v).isSome = true)
    (hk : ∀ p t, MigKeeps (a p) (sort · = t)) : SLoc depth (n + 1) (run a) := by
  intro x t hx ht hp
  have l := (H.lift a .dual x t).1 hp
  refine H.free l.1.1.1 l.1.2.1 l.1.2.2 fun k w hw => ?_
  obtain ⟨u, hu, hr⟩ := l.2.2 k w hw
  cases u with
  | none =>
    cases w with
    | none => exact ⟨none, H.opt hr .host, fun _ _ _ e => nomatch e⟩
    | some v =>
      have := H.under hw
      obtain ⟨p, hp, hs⟩ := hW _ k v hr (by omega)
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨some v', ⟨p, v', hp, hv', rfl⟩, fun _ _ hu' _ => nomatch H.one hu hu'⟩
  | some u =>
    obtain ⟨p, v, hp, hv, rfl⟩ := hr
    have h1 := H.under hu; have h2 := H.under hw
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (ha p u v (by omega) (by omega) hv)
    exact ⟨some v', ⟨p, v', hp, hv', rfl⟩, fun u' _ hu' e => by
      cases e; exact (hk p _ rfl (Codec.mig_of hv hv')).trans (Option.some.inj (H.one hu hu'))⟩

/-- **A container moves the invariant one layer up.** -/
theorem Holds.lawfulLe (H : s.Holds member depth run sort) (ha : ∀ p, LawfulLe member depth n (a p))
    (hW : ∀ o k v, s.absent o k = some (some v) → depth v ≤ n →
      ∃ p, s.row k = some p ∧ ((a p).e v).isSome = true)
    (hk : ∀ p t, MigKeeps (a p) (sort · = t)) : LawfulLe member depth (n + 1) (run a) where
  retract := H.inv (o := .host) (o' := .dual) (fun _ _ h => nomatch H.fill h) fun p _ _ => (ha p).retract
  writes := H.writes fun p => (ha p).writes
  sloc := H.sloc (fun p => (ha p).sloc) hW hk

/-- **Where a container answers, each of its slots answers.** -/
theorem Holds.acts (H : s.Holds member depth run sort) {x : V} (hx : ((run a).f o x).isSome = true) :
    (D.dom x ∧ s.admits x) ∧ ∀ k u, D.elem k u x → ∃ w, s.slot a o k u w := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
  have l := (H.lift a o x y).1 hy
  exact ⟨l.1.1, fun k u hu => let ⟨w, _, hw⟩ := l.2.1 k u hu; ⟨w, hw⟩⟩

/-- **Where a container answers**: where each position keeps the sort, the container answers at a
    datum exactly where the shape admits the datum and each slot answers at each element. -/
theorem Holds.answers (H : s.Holds member depth run sort) {x : V}
    (hs : ∀ p u v, (a p).f o u = some v → sort v = sort u) :
    ((run a).f o x).isSome = true ↔
      (D.dom x ∧ s.admits x) ∧ ∀ k u, D.elem k u x → ∃ w, s.slot a o k u w :=
  ⟨H.acts, fun ⟨⟨hd, hφ⟩, h⟩ => H.free hd hd hφ fun k w hw => by
    obtain ⟨v, hv⟩ := h k w hw
    refine ⟨v, hv, fun u' v' hu' e => ?_⟩
    cases w with
    | none => exact nomatch H.one hw hu'
    | some u =>
      obtain ⟨p, v₀, -, hf, e'⟩ := hv
      cases e.symm.trans e'
      exact (hs p u v' hf).trans (Option.some.inj (H.one hw hu'))⟩

/-- **A container accepts what another accepts**, one layer above their positions. -/
theorem Holds.acc (H : s.Holds member depth run sort) (H' : s'.Holds member depth run' sort')
    (hφ : ∀ x, s.admits x → s'.admits x)
    (hm : ∀ k w, s.absent o k = some w → ∃ w', s'.absent o k = some w')
    (hr : ∀ k p, s.row k = some p → ∃ q, s'.row k = some q ∧
      ∀ u, depth u ≤ n → ((a p).f o u).isSome = true → ((b q).f o u).isSome = true)
    (hs : ∀ q u v, (b q).f o u = some v → sort' v = sort' u) {x : V} (hx : depth x ≤ n + 1)
    (hA : ((run a).f o x).isSome = true) : ((run' b).f o x).isSome = true := by
  obtain ⟨⟨hd, hx'⟩, h⟩ := H.acts hA
  refine (H'.answers hs).2 ⟨⟨hd, hφ x hx'⟩, fun k u hu => ?_⟩
  obtain ⟨w, hw⟩ := h k u hu
  cases u with
  | none => exact hm k w hw
  | some u =>
    obtain ⟨p, v, hp, hv, -⟩ := hw
    obtain ⟨q, hq, hab⟩ := hr k p hp
    have := H.under hu
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (hab u (by omega) (by rw [hv]; rfl))
    exact ⟨some v', q, v', hq, hv', rfl⟩

/-- **Two containers agree** where the two slots at each index agree. -/
theorem Holds.agree (H : s.Holds member depth run sort) (H' : s'.Holds member depth run' sort')
    (hm : ∀ k w w', s.absent o k = some w → s'.absent o k = some w' → w = w')
    (hr : ∀ k p q, s.row k = some p → s'.row k = some q → Agree o (a p) (b q)) :
    Agree o (run a) (run' b) :=
  (H.lift a).agree (H'.lift b) fun k u w w' h1 h2 => by
    cases u with
    | none => exact hm k w w' h1 h2
    | some u =>
      obtain ⟨p, v, hp, hv, rfl⟩ := h1; obtain ⟨q, v', hq, hv', rfl⟩ := h2
      exact congrArg some (hr k p q hp hq u v v' hv hv')

/-- **Two containers are apart** at a datum with an index that the two slots cannot share. -/
theorem Holds.apart (H : s.Holds member depth run sort) (H' : s'.Holds member depth run' sort') {x : V}
    (hk : D.dom x → s.admits x → s'.admits x →
      ∃ k u, D.elem k u x ∧ ∀ w w', s.slot a o k u w → s'.slot b o k u w' → False) :
    (((run a).f o x).isSome && ((run' b).f o x).isSome) = false :=
  Bool.eq_false_iff.mpr fun hb => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨⟨hd, hφ⟩, A⟩ := H.acts h1
    obtain ⟨⟨-, hφ'⟩, A'⟩ := H'.acts h2
    obtain ⟨k, u, hu, hn⟩ := hk hd hφ hφ'
    obtain ⟨w, hw⟩ := A k u hu; obtain ⟨w', hw'⟩ := A' k u hu
    exact hn w w' hw hw'

end Shape

end Calculus.Alg
