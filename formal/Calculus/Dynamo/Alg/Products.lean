import Calculus.Dynamo.Alg.Prisms
import Calculus.Alg.Containers

/-!
# Products

The traversal toolkit and the products built on it. `carriedCodec`, a payload map carried by
a prism, is the shape underneath all of them: `entrywise` is it at a traversal,
hence `arrayCodec` and `recordCodec`, and `tupleCodec` is it at `align` plus a traversal,
where the one fact worth proving is that alignment depends on a row's *length* alone.
`setCodec` is argued on its own.

`traverse`, `carriedCodec`, `entrywise`, `setImage`, and the alignment of a positional row take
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

export Alg (setImage_eq setImage_inv setImage_none_of setImage_isSome_of
  setImage_congr)

/-- …and the same at `℘⁺fin`. -/
theorem neSetImage_congr {α β : Type} [DecidableEq β] {f g : α → Option β} {S : NEFinset α}
    (h : ∀ x ∈ S.1, f x = g x) : neSetImage f S = neSetImage g S := by
  cases hs : setImage f S.1 with
  | none => rw [neSetImage_none hs, neSetImage_none ((setImage_congr h).symm.trans hs)]
  | some T =>
    have hT : setImage g S.1 = some T := (setImage_congr h).symm.trans hs
    rw [(neSetImage_eq_setImage (T := ⟨T, setImage_nonempty hs S.2⟩)).mpr hs,
      (neSetImage_eq_setImage (T := ⟨T, setImage_nonempty hs S.2⟩)).mpr hT]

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

/-- Two codecs that agree at the orientation on each element move one set. -/
theorem setAt_congr {d : Codec} (h : ∀ x ∈ S.1, c.f o (inj x) = d.f o (inj x)) :
    setAt o c inj S = setAt o d inj S := by
  have hk : ∀ k, setAtK o c inj S k = setAtK o d inj S k := fun k => by
    unfold setAtK
    rw [neSetImage_congr (S := S) (g := fun x => (d.f o (inj x)).bind k.elem.out)
      (fun x hx => by rw [h x hx])]
  simp only [setAt, hk]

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

`carriedCodec` and `entrywise` take the carriers as parameters. The aliases give them their names
in this namespace. -/

export Alg (carriedCodec carried_e lawful_carried carrier_carried entrywise lawful_entrywise
  carrier_entrywise)

/-! ### `array` — entrywise at `L` -/

/-! ### What `set` moves

    A set is a choice among three wire constructors rather than one prism, which is why it is
    not an `entrywise` product and why its inversion names all three families. -/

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

/-- **A set writes values of the set member of its element's values**: the member of the values
    that the element writes fixes the kind of the wire set. -/
theorem setCodec_e_mem {c : Codec} {m mS : Member} (hs : setMember m = some mS)
    (hc : ∀ v, (c.e v).isSome = true → Attr.member v = m) {v : Attr}
    (hv : ((setCodec c).e v).isSome = true) : Attr.member v = mS := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp ha
  obtain ⟨x₀, hx₀⟩ := S.2
  have hm : m = k.member := (hc _ (setAt_elem hE x₀ hx₀)).symm.trans (k.ground.summand.hμ x₀)
  subst hm
  exact (Option.some.inj (hs.symm.trans (k.wire_member S))).symm

/-- The image of a nonempty set under `some` is the set. -/
theorem neSetImage_id {α : Type} [DecidableEq α] (S : NEFinset α) :
    neSetImage (fun x => some x) S = some S := by
  refine neSetImage_eq_setImage.mpr (setImage_eq (fun _ _ => rfl) (fun y => ?_))
  simp

/-- **A codec that sends each element of a set to itself moves the set to itself**, at the
    set's own kind: every other kind misses. -/
theorem setAt_ident {o : Alg.Orient} {c : Codec} {k : SetKind} {S : NEFinset k.Carrier}
    (h : ∀ x ∈ S.1, c.f o (k.elem.into x) = some (k.elem.into x)) :
    setAt o c k.elem.into S = some (k.wire S) := by
  have hk : neSetImage (fun x => (c.f o (k.elem.into x)).bind k.elem.out) S = some S := by
    rw [neSetImage_congr (g := fun x => some x) fun x hx => by
      rw [h x hx]; exact k.elem.out_into x]
    exact neSetImage_id S
  obtain ⟨x₀, hx₀⟩ := S.2
  refine setAt_of (setAtK_eq.mpr ⟨S, hk, rfl⟩) fun k' hk' => ?_
  have hmiss : (c.f o (k.elem.into x₀)).bind k'.elem.out = none := by
    rw [h x₀ hx₀]; exact SetKind.elem_out_ne (Ne.symm hk') x₀
  unfold setAtK
  rw [neSetImage_none (setImage_none_of hx₀ hmiss)]
  rfl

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

/-- The move of a wire set is the move of its payloads into each kind. -/
theorem setMove_wire {g : Attr → Option Attr} {k : SetKind} {S : NEFinset k.Carrier} :
    setMove g (k.wire S) = setAt .host (moveCodec g) k.elem.into S := setCodec_wire_f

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

/-- **A move reads the element map at the elements only.** -/
theorem setMove_congr {f g : Attr → Option Attr} {X : Attr} (h : ∀ x, setElem x X → f x = g x) :
    setMove f X = setMove g X := by
  cases X
  case ss S => exact setAt_congr fun x hx => h _ ⟨x, hx, rfl⟩
  case ns S => exact setAt_congr fun x hx => h _ ⟨x, hx, rfl⟩
  case bs S => exact setAt_congr fun x hx => h _ ⟨x, hx, rfl⟩
  all_goals rfl

/-- **Each element of a moved set moves to an element of the result.** -/
theorem setMove_elem {f : Attr → Option Attr} {X Y : Attr} (h : setMove f X = some Y) :
    ∀ x, setElem x X → ∃ y, f x = some y ∧ setElem y Y := by
  intro x hx
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp h
  obtain ⟨k', hk'⟩ := setAt_some hE
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
  obtain ⟨y, hy, rfl⟩ := setElem_wire.mp hx
  have hs : setImage (fun x => (f (k.elem.into x)).bind k'.elem.out) S.1 = some T.1 :=
    neSetImage_eq_setImage.mp hT
  have hsome := setImage_some hs y hy
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind hsome)
  cases hz : k'.elem.out a with
  | none => simp [ha, hz] at hsome
  | some z =>
    have hzT : z ∈ T.1 := (mem_setImage hs z).mpr ⟨y, hy, by simp [ha, hz]⟩
    exact ⟨a, ha, setElem_wire.mpr ⟨z, hzT, k'.elem.into_out hz⟩⟩

/-- **A partial identity moves a set to itself.** -/
theorem setMove_pid {f : Attr → Option Attr} (h : ∀ x y, f x = some y → y = x) {X Y : Attr}
    (hf : setMove f X = some Y) : Y = X := by
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp hf
  have hid : ∀ x ∈ S.1, (moveCodec f).f .host (k.elem.into x) = some (k.elem.into x) := by
    intro x hx
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (setAt_elem hE x hx)
    rw [ha, h _ _ ha]
  exact Option.some.inj (hE.symm.trans (setAt_ident hid))

/-- Two set images with one image are two images of one set. -/
theorem neSetImage_eq_of {α β γ : Type} [DecidableEq γ] {f : α → Option γ} {g : β → Option γ}
    {S : NEFinset α} {T : NEFinset β} (h : setImage f S.1 = setImage g T.1) :
    neSetImage f S = neSetImage g T := by
  cases hs : setImage f S.1 with
  | none => rw [neSetImage_none hs, neSetImage_none (h.symm.trans hs)]
  | some U =>
    have hT : setImage g T.1 = some U := h.symm.trans hs
    rw [(neSetImage_eq_setImage (T := ⟨U, setImage_nonempty hs S.2⟩)).mpr hs,
      (neSetImage_eq_setImage (T := ⟨U, setImage_nonempty hT T.2⟩)).mpr hT]

/-- One kind of the composite move, from one kind of the first move. -/
theorem setAtK_move_comp {f g : Attr → Option Attr} {k k' : SetKind} {S : NEFinset k.Carrier}
    {T : NEFinset k'.Carrier}
    (hT : neSetImage (fun x => (f (k.elem.into x)).bind k'.elem.out) S = some T) (k'' : SetKind) :
    setAtK .host (moveCodec g) k'.elem.into T k'' =
      setAtK .host (moveCodec fun x => (f x).bind g) k.elem.into S k'' := by
  have hs : setImage (fun x => (f (k.elem.into x)).bind k'.elem.out) S.1 = some T.1 :=
    neSetImage_eq_setImage.mp hT
  unfold setAtK
  congr 1
  apply neSetImage_eq_of
  rw [Alg.setImage_bind hs]
  apply setImage_congr
  intro x hx
  have hsome := setImage_some hs x hx
  cases ha : f (k.elem.into x) with
  | none => simp [ha] at hsome
  | some a =>
    cases hy : k'.elem.out a with
    | none => simp [ha, hy] at hsome
    | some y =>
      have hay : a = k'.elem.into y := k'.elem.into_out hy
      subst hay
      show ((some (k'.elem.into y)).bind k'.elem.out).bind
          (fun z => (g (k'.elem.into z)).bind k''.elem.out) =
        ((f (k.elem.into x)).bind g).bind k''.elem.out
      rw [ha, Option.bind_some, Option.bind_some, hy, Option.bind_some]

/-- **The lax composite of the move.** -/
theorem setMove_comp {f g : Attr → Option Attr} {X Y : Attr} (hf : setMove f X = some Y) :
    setMove g Y = setMove (fun x => (f x).bind g) X := by
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp hf
  obtain ⟨k', hk'⟩ := setAt_some hE
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
  have hT' : neSetImage (fun x => (f (k.elem.into x)).bind k'.elem.out) S = some T := hT
  rw [setMove_wire, setMove_wire]
  unfold setAt
  simp only [setAtK_move_comp (g := g) hT']

/-- **The composite of the move under the member typing**: a first map that keeps the member keeps
    the kind of each set that the composite moves. -/
theorem setMove_comp_mem {f g : Attr → Option Attr}
    (hm : ∀ x y, f x = some y → Attr.member y = Attr.member x) (X : Attr) :
    setMove (fun x => (f x).bind g) X = (setMove f X).bind (setMove g) := by
  cases hf : setMove f X with
  | some Y => rw [Option.bind_some, setMove_comp hf]
  | none =>
    cases hfg : setMove (fun x => (f x).bind g) X with
    | none => rfl
    | some Z =>
      exfalso
      obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp hfg
      have hall := setAt_elem hE
      have hkind : ∀ x ∈ S.1, ∃ y, f (k.elem.into x) = some (k.elem.into y) := by
        intro x hx
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
          (Option.isSome_of_isSome_bind (hall x hx : ((f (k.elem.into x)).bind g).isSome = true))
        have hma : Attr.member a = k.member := (hm _ _ ha).trans (k.ground.summand.hμ x)
        obtain ⟨y, hy⟩ := SetKind.out_of_member hma
        exact ⟨y, ha.trans (congrArg some (k.elem.into_out hy))⟩
      have hs : (setImage (fun x => (f (k.elem.into x)).bind k.elem.out) S.1).isSome = true :=
        setImage_isSome_of fun x hx => by
          obtain ⟨y, hy⟩ := hkind x hx
          simp [hy, k.elem.out_into]
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
      have hn : neSetImage (fun x => ((moveCodec f).f .host (k.elem.into x)).bind k.elem.out) S =
          some ⟨U, setImage_nonempty hU S.2⟩ := neSetImage_eq_setImage.mpr hU
      have hset : setAt .host (moveCodec f) k.elem.into S = some (k.wire ⟨U, setImage_nonempty hU S.2⟩) := by
        refine setAt_of (setAtK_eq.mpr ⟨_, hn, rfl⟩) fun k' hk' => ?_
        obtain ⟨x₀, hx₀⟩ := S.2
        obtain ⟨y₀, hy₀⟩ := hkind x₀ hx₀
        have hmiss : ((moveCodec f).f .host (k.elem.into x₀)).bind k'.elem.out = none := by
          show (f (k.elem.into x₀)).bind k'.elem.out = none
          rw [hy₀]; exact SetKind.elem_out_ne (Ne.symm hk') y₀
        unfold setAtK
        rw [neSetImage_none (setImage_none_of hx₀ hmiss)]
        rfl
      rw [setMove_wire, hset] at hf
      cases hf

/-- **The member of a moved set**: the set member of the member of the element outputs. -/
theorem setMove_member {f : Attr → Option Attr} {m mS : Member} {X Y : Attr}
    (hmS : setMember m = some mS) (hf : ∀ x y, f x = some y → Attr.member y = m)
    (h : setMove f X = some Y) : Attr.member Y = mS := by
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp h
  obtain ⟨k', hk'⟩ := setAt_some hE
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
  obtain ⟨x₀, hx₀⟩ := S.2
  obtain ⟨y₀, hy₀, hyT⟩ := setMove_elem h _ (setElem_wire.mpr ⟨x₀, hx₀, rfl⟩)
  obtain ⟨z, -, rfl⟩ := setElem_wire.mp hyT
  have hm : m = k'.member := (hf _ _ hy₀).symm.trans (k'.ground.summand.hμ z)
  subst hm
  exact (Option.some.inj (hmS.symm.trans (k'.wire_member T))).symm

/-- The rule `(array)`: the list former with a spread and no fixed positions. -/
abbrev arrayCodec (c : Codec) : Codec := Alg.listCodec lS [] (some c) []

/-- **An array moves entry by entry**, at each orientation. -/
theorem arrayCodec_f (o : Alg.Orient) (c : Codec) (xs : List Attr) :
    (arrayCodec c).f o (.l xs) = (traverse (c.f o) xs).map Attr.l := by
  rcases o with ⟨⟨_ | _, _ | _⟩, ho⟩
  · exact absurd rfl ho
  · show (((lA.out (.l xs)).bind fun ys => (Alg.alignL [] (some c) [] ys).bind
        (traverse fun cv => cv.1.f _ cv.2)).map lA.into) = _
    simp only [lA, Option.bind_some]
    rw [Alg.alignL_spread]; simp only [Option.bind_some]
    rw [Alg.traverse_replicate_zip c (fun d x => d.f _ x)]
  · show (((lA.out (.l xs)).bind fun ys => (Alg.alignL [] (some c) [] ys).bind
        (traverse fun cv => cv.1.f _ cv.2)).map lA.into) = _
    simp only [lA, Option.bind_some]
    rw [Alg.alignL_spread]; simp only [Option.bind_some]
    rw [Alg.traverse_replicate_zip c (fun d x => d.f _ x)]
  · exact absurd rfl ho

/-- **An array holds a list whose every entry the element holds.** -/
theorem arrayCodec_T (c : Codec) (xs : List Attr) :
    (arrayCodec c).T (.l xs) ↔ ∀ x ∈ xs, c.T x := by
  constructor
  · rintro ⟨ys, hys, ps, hal, hps⟩ x hx
    simp only [lS, lA] at hys; cases hys
    rw [Alg.alignL_spread] at hal; cases hal
    exact hps (c, x) ((Alg.mem_replicate_zip _ _ _ x).mpr ⟨rfl, hx⟩)
  · intro h
    refine ⟨xs, rfl, _, Alg.alignL_spread c xs, fun p hp => ?_⟩
    obtain ⟨d, x⟩ := p
    obtain ⟨rfl, hx⟩ := (Alg.mem_replicate_zip c xs d x).mp hp
    exact h x hx

theorem lawful_arrayCodec {c : Codec} (h : Lawful c) : Lawful (arrayCodec c) :=
  Alg.lawful_listCodec (fun _ h => nomatch h) (fun _ hc => by cases hc; exact h)
    (fun _ h => nomatch h)

export Alg (align slots_all align_eq_some align_of_slots zip_canonS zip_domE zip_ranP
  tuple_retract alignL alignL_nil_suf alignL_of_split traverse_replicate_zip
  alignL_spread mem_replicate_zip)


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

/-- The rule `(list)`: the positional product over a prefix, a spread and a suffix. The generic
    `list` at the `L` prism. -/
abbrev listCodec (pre : List Codec) (spread : Option Codec) (suf : List Codec) : Codec :=
  Alg.listCodec lS pre spread suf

section ListShape
variable {pre : List Codec} {sp : Option Codec} {suf : List Codec}

end ListShape

/-- **The rule `(tuple)` is the `list` with no suffix.** -/
abbrev tupleCodec (cs : List Codec) (tail : Option Codec) : Codec := listCodec cs tail []

end

end Calculus
