import Calculus.Dynamo.Alg.Prisms
import Calculus.Alg.Containers
import Calculus.Alg.Lifting

/-!
# Products

The traversal toolkit and the products built on it. `carriedCodec`, a payload map carried by
a prism, is the shape underneath all of them. `setCodec` is argued on its own.

`traverse`, `carriedCodec`, `setImage`, and the alignment of a positional row take
the carriers as parameters, so they live in the generic layer. This file instantiates them at the
DynamoDB carriers.
-/

namespace Calculus

section
/-! ## Filter facts (the sum proofs consume these) -/


/-! ## Products -/

export Alg (setImage setImage_some mem_setImage setImage_nonempty)

/-- **The set image at `℘⁺fin`.** The same map, with non-emptiness carried rather than
    re-derived: `setImage_nonempty` is spent once, here, instead of at every call site.
    Everything else known about `setImage` transports through `neSetImage_eq_setImage`. -/
def neSetImage {α β : Type} [DecidableEq β]
    (f : α → Option β) (S : NEFinset α) : Option (NEFinset β) :=
  match h : setImage f S.1 with
  | some T => some ⟨T, setImage_nonempty h S.2⟩
  | none => none

theorem neSetImage_eq_setImage {α β : Type} [DecidableEq β] {f : α → Option β}
    {S : NEFinset α} {T : NEFinset β} :
    neSetImage f S = some T ↔ setImage f S.1 = some T.1 := by
  unfold neSetImage
  split
  · next T' hT' =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h; exact hT'
      · rw [hT'] at h; injection h with h; exact congrArg some (Subtype.ext h)
  · next hT' =>
      exact Iff.intro (fun h => nomatch h) (fun h => by rw [hT'] at h; exact nomatch h)

/-- …and `none` transports too. -/
theorem neSetImage_none {α β : Type} [DecidableEq β] {f : α → Option β} {S : NEFinset α}
    (h : setImage f S.1 = none) : neSetImage f S = none := by
  unfold neSetImage; split
  · next T' hT' => rw [h] at hT'; exact nomatch hT'
  · rfl

export Alg (setImage_eq setImage_none_of setImage_isSome_of)

/-- The member a set stores, computed from its element's (the rule `(set)`). -/
def setMember : Member → Option Member
  | .S => some .SS
  | .N => some .NS
  | .B => some .BS
  | _ => none

/-- The member that each kind's element stamps: the member of its ground kind. -/
abbrev SetKind.member (k : SetKind) : Member := k.ground.member

/-- A datum with the kind's member is one that the element prism matches. -/
theorem SetKind.out_of_member {k : SetKind} {a : Attr} (h : a.member = k.member) :
    ∃ y, k.elem.out a = some y := by
  cases k <;> cases a <;> first | exact ⟨_, rfl⟩ | exact nomatch h

/-- The wire set of a kind stamps the set member of the kind's member. -/
theorem SetKind.wire_member (k : SetKind) (T : NEFinset k.Carrier) :
    setMember k.member = some (k.wire T).member := by
  cases k <;> rfl

/-- A member with a set member is the member of a kind. -/
theorem SetKind.of_setMember {μ₀ μS : Member} (h : setMember μ₀ = some μS) :
    ∃ k : SetKind, μ₀ = k.member := by
  cases μ₀
  case S => exact ⟨.string, rfl⟩
  case N => exact ⟨.number, rfl⟩
  case B => exact ⟨.binary, rfl⟩
  all_goals exact nomatch h

/-- **A set's payloads at an orientation, into one kind**: image each element through the codec
    at `o`, into the wire set of the kind `k`. -/
def setAtK {α : Type} (o : Alg.Orient) (c : Codec) (inj : α → Attr)
    (S : NEFinset α) (k : SetKind) : Option Attr :=
  (neSetImage (fun x => (c.f o (inj x)).bind k.elem.out) S).map k.wire

/-- **A set's payloads at an orientation**: the wire set of the kind that the image selects. The
    write is the map at the host, and the read is the map at the dual. -/
def setAt {α : Type} (o : Alg.Orient) (c : Codec) (inj : α → Attr) (S : NEFinset α) :
    Option Attr :=
  match setAtK o c inj S .string with
  | some a => some a
  | none => match setAtK o c inj S .number with
    | some a => some a
    | none => setAtK o c inj S .binary

/-! No emptiness guard here: the wire sets have the type `℘⁺fin`, so there is
no empty set for a codec to refuse. -/

section SetAt
variable {α : Type} {o : Alg.Orient} {c : Codec} {inj : α → Attr} {S : NEFinset α} {a : Attr}

/-- What one kind produces: the wire set of the image. -/
theorem setAtK_eq {k : SetKind} : setAtK o c inj S k = some a ↔
    ∃ T, neSetImage (fun x => (c.f o (inj x)).bind k.elem.out) S = some T ∧ a = k.wire T := by
  simp [setAtK, eq_comm]

/-- A move is the move of one kind. -/
theorem setAt_some (h : setAt o c inj S = some a) : ∃ k, setAtK o c inj S k = some a := by
  unfold setAt at h
  split at h
  · next a' ha => cases h; exact ⟨.string, ha⟩
  · split at h
    · next a' ha => cases h; exact ⟨.number, ha⟩
    · exact ⟨.binary, h⟩

/-- **A kind that moves the set, where every other kind misses, decides the move.** -/
theorem setAt_of {k : SetKind} (h : setAtK o c inj S k = some a)
    (hm : ∀ k', k' ≠ k → setAtK o c inj S k' = none) : setAt o c inj S = some a := by
  cases k
  · simp only [setAt, h]
  · simp only [setAt, h, hm .string (by decide)]
  · simp only [setAt, h, hm .string (by decide), hm .number (by decide)]

/-- Moving a set needs every element to move. -/
theorem setAt_elem (h : setAt o c inj S = some a) : ∀ x ∈ S.1, (c.f o (inj x)).isSome = true := by
  obtain ⟨k, hk⟩ := setAt_some h
  obtain ⟨T, hT, -⟩ := setAtK_eq.mp hk
  exact fun x hx => Option.isSome_of_isSome_bind (setImage_some (neSetImage_eq_setImage.mp hT) x hx)

/-- What a move produces: the wire set of one kind, each element the image of an element of the
    set. -/
theorem setAt_mem {v : Attr} (h : setAt o c inj S = some v) :
    ∃ (k : SetKind) (T : NEFinset k.Carrier), v = k.wire T ∧
      ∀ y ∈ T.1, ∃ x ∈ S.1, c.f o (inj x) = some (k.elem.into y) := by
  obtain ⟨k, hk⟩ := setAt_some h
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk
  refine ⟨k, T, rfl, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := (mem_setImage (neSetImage_eq_setImage.mp hT) y).mp hy
  exact ⟨x, hx, k.elem.bind_out hxy⟩

end SetAt

/-- The rule `(set)`. Non-emptiness, uniqueness and homogeneity are all carried by the **types**:
    a `Finset` has no repeats and no order, `℘⁺fin` has no empty inhabitant, and the three
    constructors are the three element types the reference names. What is left for the
    codec is the element map — and that is the whole of `(set)`. -/
def setCodec (c : Codec) : Codec where
  T v := match v with
    | .ss S => ∀ s ∈ S.1, c.T (.s s)
    | .ns S => ∀ d ∈ S.1, c.T (.n d)
    | .bs S => ∀ b ∈ S.1, c.T (.b b)
    | _ => False
  μ := c.μ.bind setMember
  f o x := match x with
    | .ss S => setAt o c Attr.s S
    | .ns S => setAt o c Attr.n S
    | .bs S => setAt o c Attr.b S
    | _ => none

/-! ### A codec carried by a prism

`carriedCodec` takes the carriers as parameters. The aliases give them their names
in this namespace. -/

export Alg (carriedCodec)


/-! ### What `set` moves

    A set is a choice among three wire constructors rather than one prism, which is why it is
    not a `carriedCodec` product and why its inversion names all three families. -/

/-- What `set` moves at an orientation: the wire set of one kind, its payloads imaged through
    the element codec. -/
theorem setCodec_f_eq {c : Codec} {o : Alg.Orient} {x y : Attr} :
    (setCodec c).f o x = some y ↔
      ∃ (k : SetKind) (S : NEFinset k.Carrier), x = k.wire S ∧ setAt o c k.elem.into S = some y := by
  constructor
  · intro h
    cases x
    case ss S => exact ⟨.string, S, rfl, h⟩
    case ns S => exact ⟨.number, S, rfl, h⟩
    case bs S => exact ⟨.binary, S, rfl, h⟩
    all_goals exact nomatch h
  · rintro ⟨k, S, rfl, h⟩
    cases k <;> exact h

/-- What `set` moves at the wire set of a kind: the set through the kind's element prism. -/
theorem setCodec_wire_f {c : Codec} {o : Alg.Orient} {k : SetKind} {S : NEFinset k.Carrier} :
    (setCodec c).f o (k.wire S) = setAt o c k.elem.into S := by
  cases k <;> rfl

/-- What `set` holds at the wire set of a kind: every element is held. -/
theorem setCodec_T_wire {c : Codec} {k : SetKind} {S : NEFinset k.Carrier} :
    (setCodec c).T (k.wire S) ↔ ∀ x ∈ S.1, c.T (k.elem.into x) := by
  cases k <;> exact Iff.rfl

/-! ### The move of a set

The set codec reads one element map at each orientation, and no other map. -/

/-- The codec of one map at both orientations. -/
def moveCodec (g : Attr → Option Attr) : Codec := ⟨fun _ => True, none, fun _ => g⟩

/-- **The move of a set by an element map.** -/
def setMove (g : Attr → Option Attr) : Attr → Option Attr := (setCodec (moveCodec g)).f .host

/-- **The set codec at an orientation is the move by the element map at that orientation.** -/
theorem setCodec_f_move (c : Codec) (o : Alg.Orient) : (setCodec c).f o = setMove (c.f o) := by
  funext x
  cases x <;> rfl

/-- The elements of a wire set. -/
def setElem (x : Attr) : Attr → Prop
  | .ss S => ∃ y ∈ S.1, x = .s y
  | .ns S => ∃ y ∈ S.1, x = .n y
  | .bs S => ∃ y ∈ S.1, x = .b y
  | _ => False

/-- The elements of a wire set are its payloads, through the prism of its kind. -/
theorem setElem_wire {x : Attr} {k : SetKind} {S : NEFinset k.Carrier} :
    setElem x (k.wire S) ↔ ∃ y ∈ S.1, x = k.elem.into y := by
  cases k <;> exact Iff.rfl

/-- A datum with an element is the wire set of a kind. -/
theorem setElem_kind {x X : Attr} (h : setElem x X) :
    ∃ (k : SetKind) (S : NEFinset k.Carrier), X = k.wire S := by
  cases X
  case ss S => exact ⟨.string, S, rfl⟩
  case ns S => exact ⟨.number, S, rfl⟩
  case bs S => exact ⟨.binary, S, rfl⟩
  all_goals exact nomatch h

/-- **The member of a wire set** is the set member of the member of each element. -/
theorem setElem_member {x X : Attr} (h : setElem x X) :
    setMember (Attr.member x) = some (Attr.member X) := by
  obtain ⟨k, S, rfl⟩ := setElem_kind h
  obtain ⟨y, -, rfl⟩ := setElem_wire.mp h
  exact (congrArg setMember (k.ground.summand.hμ y)).trans (k.wire_member S)

/-- The elements of a wire set hold one member. -/
theorem setElem_one {x x' X : Attr} (h : setElem x X) (h' : setElem x' X) :
    Attr.member x = Attr.member x' := by
  obtain ⟨k, S, rfl⟩ := setElem_kind h
  obtain ⟨y, -, rfl⟩ := setElem_wire.mp h
  obtain ⟨y', -, rfl⟩ := setElem_wire.mp h'
  exact (k.ground.summand.hμ y).trans (k.ground.summand.hμ y').symm

/-- **The elements of a wire set determine the wire set**: they determine the kind and the
    payloads. -/
theorem setElem_ext {X Y : Attr} (hX : ∃ x, setElem x X) (hY : ∃ y, setElem y Y)
    (h : ∀ x, setElem x X ↔ setElem x Y) : X = Y := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  obtain ⟨k, S, rfl⟩ := setElem_kind hx
  obtain ⟨k', T, rfl⟩ := setElem_kind hy
  obtain ⟨s, -, rfl⟩ := setElem_wire.mp hx
  obtain ⟨t, -, hst⟩ := setElem_wire.mp ((h _).mp hx)
  have hk : k = k' := Decidable.byContradiction fun hn => by
    have := SetKind.elem_out_ne hn s; rw [hst, k'.elem.out_into] at this; exact nomatch this
  subst hk
  have hz : ∀ (A B : NEFinset k.Carrier) z, (∀ u, setElem u (k.wire A) → setElem u (k.wire B)) →
      z ∈ A.1 → z ∈ B.1 := fun A B z hAB hzA => by
    obtain ⟨z', hz', he⟩ := setElem_wire.mp (hAB _ (setElem_wire.mpr ⟨z, hzA, rfl⟩))
    cases k.elem.into_inj he; exact hz'
  exact congrArg _ (Subtype.ext (Finset.ext fun z =>
    ⟨hz S T z fun u => (h u).mp, hz T S z fun u => (h u).mpr⟩))

/-- **The graph of a move is the lifting of the graph of the element map.** -/
theorem setMove_lift {f : Attr → Option Attr} {X Y : Attr} :
    setMove f X = some Y ↔
      (Alg.Elems.ofMem setElem setElem_ext).lift (fun _ => True) (fun _ u w => f u = some w) X Y := by
  constructor
  · intro h
    obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp h
    obtain ⟨k', hk'⟩ := setAt_some hE
    obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
    have hs : setImage (fun x => (f (k.elem.into x)).bind k'.elem.out) S.1 = some T.1 :=
      neSetImage_eq_setImage.mp hT
    obtain ⟨s, hs₀⟩ := S.2
    obtain ⟨t, ht₀⟩ := T.2
    refine ⟨⟨⟨⟨_, setElem_wire.mpr ⟨s, hs₀, rfl⟩⟩, trivial⟩,
      ⟨_, setElem_wire.mpr ⟨t, ht₀, rfl⟩⟩, trivial⟩, fun _ u hu => ?_, fun _ w hw => ?_⟩
    · obtain ⟨s, hsS, rfl⟩ := setElem_wire.mp hu
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (setImage_some hs s hsS)
      exact ⟨_, setElem_wire.mpr ⟨t, (mem_setImage hs t).mpr ⟨s, hsS, ht⟩, rfl⟩,
        k'.elem.bind_out ht⟩
    · obtain ⟨t, ht, rfl⟩ := setElem_wire.mp hw
      obtain ⟨s, hsS, hst⟩ := (mem_setImage hs t).mp ht
      exact ⟨_, setElem_wire.mpr ⟨s, hsS, rfl⟩, k'.elem.bind_out hst⟩
  · rintro ⟨⟨⟨⟨_, hX⟩, -⟩, ⟨_, hY⟩, -⟩, h1, h2⟩
    obtain ⟨k, S, rfl⟩ := setElem_kind hX
    obtain ⟨k', T, rfl⟩ := setElem_kind hY
    have h1' : ∀ s ∈ S.1, ∃ t ∈ T.1, f (k.elem.into s) = some (k'.elem.into t) := fun s hs => by
      obtain ⟨_, hw, hf⟩ := h1 () _ (setElem_wire.mpr ⟨s, hs, rfl⟩)
      obtain ⟨t, ht, rfl⟩ := setElem_wire.mp hw
      exact ⟨t, ht, hf⟩
    refine setCodec_wire_f.trans (setAt_of (k := k') (setAtK_eq.mpr ⟨T, neSetImage_eq_setImage.mpr
      (setImage_eq (fun s hs => ?_) fun t => ⟨fun ht => ?_, ?_⟩), rfl⟩) fun k'' hk'' => ?_)
    · obtain ⟨t, -, hf⟩ := h1' s hs
      simp only [moveCodec, hf, Option.bind_some, k'.elem.out_into, Option.isSome_some]
    · obtain ⟨_, hu, hf⟩ := h2 () _ (setElem_wire.mpr ⟨t, ht, rfl⟩)
      obtain ⟨s, hs, rfl⟩ := setElem_wire.mp hu
      exact ⟨s, hs, by simp only [moveCodec, hf, Option.bind_some, k'.elem.out_into]⟩
    · rintro ⟨s, hs, hst⟩
      obtain ⟨t', ht', hf⟩ := h1' s hs
      simp only [moveCodec, hf, Option.bind_some, k'.elem.out_into] at hst
      cases hst; exact ht'
    · obtain ⟨s, hs⟩ := S.2
      obtain ⟨t, -, hf⟩ := h1' s hs
      unfold setAtK
      rw [neSetImage_none (setImage_none_of hs (by
        simp only [moveCodec, hf, Option.bind_some]; exact SetKind.elem_out_ne (Ne.symm hk'') t))]
      rfl

/-- **The set codec is a lifting**: the element codec relates the elements. -/
theorem setCodec_isLift {c : Codec} : Alg.IsLift (.ofMem setElem setElem_ext) (fun _ => True)
    (fun o _ u w => c.f o u = some w) (setCodec c) := fun o x y => by
  rw [setCodec_f_move]; exact setMove_lift

/-- **The domain of a move**: a set moves where each element moves to a value of the member of the
    elements of one wire set. -/
theorem setMove_tot {f : Attr → Option Attr} {X Y : Attr} (hX : ∃ x, setElem x X)
    (hY : ∃ y, setElem y Y)
    (h : ∀ x, setElem x X → ∃ w, f x = some w ∧ ∀ y, setElem y Y → Attr.member w = Attr.member y) :
    (setMove f X).isSome = true := by
  obtain ⟨_, hx⟩ := hX
  obtain ⟨_, hy⟩ := hY
  obtain ⟨k, S, rfl⟩ := setElem_kind hx
  obtain ⟨k', S', rfl⟩ := setElem_kind hy
  obtain ⟨s', -, rfl⟩ := setElem_wire.mp hy
  have hb : ∀ s ∈ S.1, ∃ y, f (k.elem.into s) = some (k'.elem.into y) := fun s hs => by
    obtain ⟨w, hw, hm⟩ := h _ (setElem_wire.mpr ⟨s, hs, rfl⟩)
    obtain ⟨y, hy'⟩ := SetKind.out_of_member ((hm _ hy).trans (k'.ground.summand.hμ s'))
    exact ⟨y, by rw [hw, k'.elem.into_out hy']⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (setImage_isSome_of
    (f := fun s => (f (k.elem.into s)).bind k'.elem.out) (S := S.1) fun s hs => by
      obtain ⟨y, hy⟩ := hb s hs; rw [hy, Option.bind_some, k'.elem.out_into]; rfl)
  obtain ⟨t, ht₀⟩ := setImage_nonempty hT S.2
  refine Option.isSome_iff_exists.mpr ⟨k'.wire ⟨T, t, ht₀⟩, setMove_lift.mpr
    ⟨⟨⟨⟨_, hx⟩, trivial⟩, ⟨_, setElem_wire.mpr ⟨t, ht₀, rfl⟩⟩, trivial⟩,
      fun _ u hu => ?_, fun _ w hw => ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := setElem_wire.mp hu
    obtain ⟨y, hy⟩ := hb s hs
    exact ⟨_, setElem_wire.mpr ⟨y, (mem_setImage hT y).mpr
      ⟨s, hs, by rw [hy, Option.bind_some, k'.elem.out_into]⟩, rfl⟩, hy⟩
  · obtain ⟨y, hy, rfl⟩ := setElem_wire.mp hw
    obtain ⟨s, hs, hsy⟩ := (mem_setImage hT y).mp hy
    exact ⟨_, setElem_wire.mpr ⟨s, hs, rfl⟩, k'.elem.bind_out hsy⟩

/-- **A datum whose member has a set member is the one element of a wire set.** -/
theorem setElem_unit {u : Attr} {mS : Member} (h : setMember (Attr.member u) = some mS) :
    ∃ X, ∀ x, setElem x X ↔ x = u := by
  obtain ⟨k, hk⟩ := SetKind.of_setMember h
  obtain ⟨y, hy⟩ := SetKind.out_of_member hk
  refine ⟨k.wire (NEFinset.of y ∅), fun x => setElem_wire.trans ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [(Finset.mem_insert.mp hz).resolve_right (Finset.notMem_empty z)]
    exact (k.elem.into_out hy).symm
  · rintro rfl
    exact ⟨y, Finset.mem_insert_self y ∅, k.elem.into_out hy⟩

export Alg (alignL)


/-! #### `list` — one prefix, at most one spread, one suffix

`list` is the positional product that `tuple` cannot state: a fixed **suffix** after a
spread, so `[A, B, ...C[], D]` has a term. The shape assigns a row of `n` codecs the same
way `tuple` does, and the extra content is one sentence: the last `|suf|` positions are
the suffix, and the first `n - |suf|` are exactly `tuple`'s row. So `slotsL` is `slots`
with the suffix appended, and every fact proved about `slots` carries over through that
one append. The four clauses of the codec laws then run position by position over the row, as they do
for `tuple` and for `array`.

`tuple` is the case with no suffix and `array` the case with no prefix and no suffix. Both
are defined as a `list`, so the positional theory is proved one time. -/

section ListShape
variable {pre : List Codec} {sp : Option Codec} {suf : List Codec}

end ListShape

end

end Calculus
