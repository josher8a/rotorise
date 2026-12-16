import Calculus.Dynamo.Alg.Lawful

/-!
# Lawfulness — the open frontier

The laws that are stated and not yet discharged, and the ones whose discharge is partial.
`docs/roadmap.md` says which of these is a future state and what decides it.
-/

namespace Calculus

section
/-! ## Lawfulness — the open frontier (README roadmap) -/

/-! ### `setCodec`'s laws

On `Finset` these are the element codec's own laws, lifted by `setImage_inv`. The three set
payloads are three constructors, and non-emptiness is `Finset.Nonempty`, so no proof splits a
payload or carries a side condition. -/

/-- **(W) for `set`.** The wire member is `setMember` of the element's, and the kind that
    `setAt` takes is fixed by the element codec's own member. -/
theorem set_writes {c : Codec} (h : LawfulCore c) :
    ∀ {μ}, (setCodec c).μ = some μ → ∀ {t a}, (setCodec c).e t = some a →
      a.member = μ := by
  intro μ hμ t a he
  replace hμ : c.μ.bind setMember = some μ := hμ
  cases hc : c.μ with
  | none => rw [hc] at hμ; exact nomatch hμ
  | some μ₀ =>
    rw [hc] at hμ
    replace hμ : setMember μ₀ = some μ := hμ
    obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp he
    obtain ⟨x₀, hx₀⟩ := S.2
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp (setAt_elem hE x₀ hx₀)
    have hm₀ : a₀.member = μ₀ := h.writes hc ha₀
    obtain ⟨k', hk'⟩ := setAt_some hE
    obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
    have hs := setImage_some (neSetImage_eq_setImage.mp hT) x₀ hx₀
    rw [ha₀] at hs
    rw [← hm₀, Alg.Summand.member_of_out (s := k'.ground.summand) hs] at hμ
    exact Option.some.inj ((k'.wire_member T).symm.trans hμ)

/-- Writing a set succeeds when its elements do and the element member is ground: the member
    fixes the kind that `setAt` takes. -/
theorem setAt_isSome_of {α : Type} {c : Codec}
    {μ₀ μS : Member} (hsm : setMember μ₀ = some μS)
    {vinj : α → Value}
    {S : NEFinset α}
    (hall : ∀ x ∈ S.1, (c.e (vinj x)).isSome = true)
    (hmem : ∀ x ∈ S.1, ∀ a', c.e (vinj x) = some a' → a'.member = μ₀) :
    (setAt .host c vinj S).isSome = true := by
  obtain ⟨k, rfl⟩ := SetKind.of_setMember hsm
  obtain ⟨x₀, hx₀⟩ := S.2
  have hb : ∀ x ∈ S.1, ((c.e (vinj x)).bind k.elem.out).isSome = true := by
    intro x hx
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hall x hx)
    obtain ⟨y, hy⟩ := SetKind.out_of_member (hmem x hx a' ha')
    rw [ha']
    exact Option.isSome_iff_exists.mpr ⟨y, hy⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (setImage_isSome_of hb)
  have hK : setAtK .host c vinj S k = some (k.wire ⟨T, setImage_nonempty hT S.2⟩) :=
    setAtK_eq.mpr ⟨_, (neSetImage_eq_setImage (T := ⟨T, setImage_nonempty hT S.2⟩)).mpr hT, rfl⟩
  refine Option.isSome_iff_exists.mpr ⟨_, setAt_of hK fun k' hk' => ?_⟩
  -- every other kind misses: the image of `x₀` is a datum of the kind `k`
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb x₀ hx₀)
  have hmiss : (c.e (vinj x₀)).bind k'.elem.out = none := by
    rw [k.elem.bind_out hy]; exact SetKind.elem_out_ne (Ne.symm hk') y
  unfold setAtK
  rw [neSetImage_none (setImage_none_of hx₀ hmiss)]
  rfl

/-- **A set moves back where each element moves back**, at one orientation. The image inverts by
    `setImage_inv` through the element's move back, and the reverse move lands on the kind of the
    input, because every other kind misses. -/
theorem set_back {c : Codec} {o : Alg.Orient}
    (hb : ∀ {x y}, c.f o x = some y → c.f o.op y = some x) :
    ∀ {x y}, (setCodec c).f o x = some y → (setCodec c).f o.op y = some x := by
  -- the round trip of one kind: through `q` going out, back through `p`
  have key : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (p : Ctor α Attr) (q : Ctor β Attr)
      {S : NEFinset α} {T : NEFinset β},
      neSetImage (fun x => (c.f o (p.into x)).bind q.out) S = some T →
      neSetImage (fun y => (c.f o.op (q.into y)).bind p.out) T = some S := by
    intro α β _ _ p q S T hI
    refine neSetImage_eq_setImage.mpr (setImage_inv (fun x y hxy => ?_)
      (neSetImage_eq_setImage.mp hI))
    rw [hb (q.bind_out hxy)]; exact p.out_into x
  -- another kind `r` misses on the way back, because the input was a `p` set
  have miss : ∀ {α β γ : Type} [DecidableEq β] [DecidableEq γ] (p : Ctor α Attr)
      (q : Ctor β Attr) (r : Ctor γ Attr), (∀ x, r.out (p.into x) = none) →
      ∀ {S : NEFinset α} {T : NEFinset β},
      neSetImage (fun x => (c.f o (p.into x)).bind q.out) S = some T →
      neSetImage (fun y => (c.f o.op (q.into y)).bind r.out) T = none := by
    intro α β γ _ _ p q r hr S T hI
    obtain ⟨y, hy⟩ := T.2
    obtain ⟨x, -, hxy⟩ := (mem_setImage (neSetImage_eq_setImage.mp hI) y).mp hy
    exact neSetImage_none (setImage_none_of hy (by rw [hb (q.bind_out hxy)]; exact hr x))
  intro x y he
  obtain ⟨k, S, rfl, hE⟩ := setCodec_f_eq.mp he
  obtain ⟨k', hk'⟩ := setAt_some hE
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
  refine setCodec_f_eq.mpr ⟨k', T, rfl, setAt_of (k := k)
    (setAtK_eq.mpr ⟨S, key k.elem k'.elem hT, rfl⟩) fun r hr => ?_⟩
  unfold setAtK
  rw [miss k.elem k'.elem r.elem (SetKind.elem_out_ne (Ne.symm hr)) hT]
  rfl

/-- **The inverse law for `set`**, at each orientation, from the element's inverse law. -/
theorem set_inv {c : Codec} (h : Lawful c) {o : Alg.Orient} :
    ∀ {x y}, (setCodec c).f o x = some y → (setCodec c).f o.op y = some x :=
  set_back h.inv

/-- **`setCodec` is lawful.** The inverse law is `set_inv`, and the member law `set_writes`;
    neither needs the element codec's index. -/
theorem lawful_setCodec {c : Codec} (h : Lawful c) : Lawful (setCodec c) where
  inv := set_inv h
  writes := set_writes h.core

/-- **The retraction for `set`**, from the element's retraction alone: `set_back` at the host. -/
theorem set_retract {c : Codec} (h : LawfulCore c) :
    ∀ {x y}, (setCodec c).f .host x = some y → (setCodec c).f .dual y = some x :=
  set_back (o := .host) h.retract

/-- **Each set that `set` reads is writable**, where the element names one member of `S`, `N` or
    `B`, which is the store's set obligation `SetElem`. Two stored elements that read as one value give one element of the read set. -/
theorem set_canon {c : Codec} (h : LawfulCore c) (hs : (c.μ.bind setMember).isSome = true) :
    ∀ {a t}, (setCodec c).f .dual a = some t → ((setCodec c).f .host t).isSome = true := by
  intro a t hp
  obtain ⟨μS, hbind⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨μ₀, hμ, hμS⟩ := Option.bind_eq_some_iff.mp hbind
  obtain ⟨k, S, rfl, hD⟩ := setCodec_f_eq.mp hp
  obtain ⟨k', T, rfl, hT⟩ := setAt_mem hD
  rw [setCodec_wire_f]
  exact setAt_isSome_of hμS (vinj := k'.elem.into)
    (fun y hy => let ⟨_, _, hxy⟩ := hT y hy; h.canon hxy) (fun _ _ _ ha' => h.writes hμ ha')

/-- The element of a set kind holds the member of that kind. -/
theorem SetKind.member_into (k : SetKind) (x : k.Carrier) : (k.elem.into x).member = k.member := by
  cases k <;> rfl

/-- **Each set that `set` reads is writable**, where the migration of the element keeps the member.
    Each element of the read set comes from an attribute of the kind of the set, so each element
    writes an attribute of that kind. -/
theorem set_canon_keeps {c : Codec} (h : LawfulCore c)
    (hk : ∀ m, Alg.MigKeeps c fun a : Attr => a.member = m) :
    ∀ {a t}, (setCodec c).f .dual a = some t → ((setCodec c).f .host t).isSome = true := by
  intro a t hp
  obtain ⟨k, S, rfl, hD⟩ := setCodec_f_eq.mp hp
  obtain ⟨k', T, rfl, hT⟩ := setAt_mem hD
  rw [setCodec_wire_f]
  exact setAt_isSome_of (SetKind.wire_member k S) (vinj := k'.elem.into)
    (fun y hy => let ⟨_, _, hxy⟩ := hT y hy; h.canon hxy)
    (fun y hy a' ha' => let ⟨x, _, hxy⟩ := hT y hy;
      hk _ (SetKind.member_into k x) (Alg.Codec.mig_of hxy ha'))

/-- **`set` keeps the core laws where the migration of the element keeps the member.** A lawful
    element meets the premise, and so does an older reading whose two forms store one member. -/
theorem lawfulCore_setCodec_keeps {c : Codec} (h : LawfulCore c)
    (hk : ∀ m, Alg.MigKeeps c fun a : Attr => a.member = m) : LawfulCore (setCodec c) where
  retract := set_retract h
  canon := set_canon_keeps h hk
  writes := set_writes h

/-- An attribute that the prism of a kind matches holds the member of the kind. -/
theorem SetKind.member_of_out {k : SetKind} {a : Attr} {x : k.Carrier}
    (h : k.elem.out a = some x) : a.member = k.member := by
  rw [k.elem.into_out h]; exact SetKind.member_into k x

/-- Two kinds with one member are one kind. -/
theorem SetKind.member_inj {k k' : SetKind} (h : k.member = k'.member) : k = k' := by
  cases k <;> cases k' <;> first | rfl | exact nomatch h

/-- **The square of the set**: where the set reads the stored set, the set migrates as the image of
    the migration of its elements, into the kind of the stored set. The read needs one kind for the
    values of all elements, so the square holds where the read succeeds (`set_mixedElem_refuses`). -/
theorem mig_setCodec {c : Codec} (h : LawfulCore c)
    (hk : ∀ m, Alg.MigKeeps c fun a : Attr => a.member = m)
    {k : SetKind} {S : NEFinset k.Carrier} (hr : ((setCodec c).p (k.wire S)).isSome) :
    (setCodec c).mig (k.wire S) =
      (neSetImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S).map k.wire := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hr
  have ht' : setAt .dual c k.elem.into S = some t := by
    rw [← setCodec_wire_f]; exact ht
  obtain ⟨k', hk'⟩ := setAt_some ht'
  obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
  have hTs := neSetImage_eq_setImage.mp hT
  -- each element that the set reads writes an attribute of the kind `k`
  have hw : ∀ y ∈ T.1, ∃ x ∈ S.1, ∃ w, c.p (k.elem.into x) = some (k'.elem.into y) ∧
      c.e (k'.elem.into y) = some w ∧ c.mig (k.elem.into x) = some w ∧ w.member = k.member :=
    fun y hy => by
      obtain ⟨x, hx, hxy⟩ := (mem_setImage hTs y).mp hy
      have hp := k'.elem.bind_out hxy
      obtain ⟨w, hwe⟩ := Option.isSome_iff_exists.mp (h.canon hp)
      have hm := Alg.Codec.mig_of hp hwe
      exact ⟨x, hx, w, hp, hwe, hm, hk _ (SetKind.member_into k x) hm⟩
  -- the write picks the kind `k`: each other kind misses
  have hmiss : ∀ k'', k'' ≠ k → setAtK .host c k'.elem.into T k'' = none := fun k'' hne => by
    obtain ⟨y, hy⟩ := T.2
    obtain ⟨_, _, w, _, hwe, _, hwm⟩ := hw y hy
    have hn : (c.e (k'.elem.into y)).bind k''.elem.out = none := by
      rw [hwe, Option.bind_some]
      rcases (k''.elem.out w).eq_none_or_eq_some with hz | ⟨z, hz⟩
      · exact hz
      · exact absurd (SetKind.member_inj ((SetKind.member_of_out hz).symm.trans hwm)) hne
    unfold setAtK
    rw [neSetImage_none (setImage_none_of hy hn)]; rfl
  -- the two images compose element by element
  have hcomp : setImage (fun y => (c.e (k'.elem.into y)).bind k.elem.out) T.1 =
      setImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S.1 := by
    rw [Alg.setImage_bind hTs]
    refine setImage_congr fun x hx => ?_
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (setImage_some hTs x hx)
    have hp : Alg.Codec.p c (k.elem.into x) = some (k'.elem.into y) := k'.elem.bind_out hy
    rw [hy, Option.bind_some, Alg.Codec.mig, hp, Option.bind_some]
  rw [Alg.Codec.mig, ht, Option.bind_some]
  refine (setCodec_wire_f (c := c) (o := .host) (S := T)).trans ?_
  rcases (neSetImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S).eq_none_or_eq_some
    with hU | ⟨U, hU⟩
  · rw [hU]
    rcases (setAt .host c k'.elem.into T).eq_none_or_eq_some with hA | ⟨a, hA⟩
    · exact hA
    · obtain ⟨k₂, hk₂⟩ := setAt_some hA
      have hk₂k : k₂ = k := Decidable.byContradiction fun hne => by
        rw [hmiss k₂ hne] at hk₂; exact nomatch hk₂
      subst hk₂k
      obtain ⟨V', hV, -⟩ := setAtK_eq.mp hk₂
      have := (neSetImage_eq_setImage.mp hV).symm.trans hcomp
      rw [neSetImage_eq_setImage.mpr this.symm] at hU
      exact nomatch hU
  · rw [hU, Option.map_some]
    refine setAt_of (k := k) (setAtK_eq.mpr ⟨U, ?_, rfl⟩) hmiss
    exact neSetImage_eq_setImage.mpr (hcomp.trans (neSetImage_eq_setImage.mp hU))

/-- **The set reads where each element reads**, where the element reads values of one member of a
    set kind: each read value falls in one kind, so the read picks that kind. -/
theorem set_read_of_member {c : Codec} {mv μS : Member} (hsm : setMember mv = some μS)
    (hv : ∀ {a v}, c.p a = some v → v.member = mv) {k : SetKind} {S : NEFinset k.Carrier}
    (hall : ∀ x ∈ S.1, (c.p (k.elem.into x)).isSome) :
    ((setCodec c).p (k.wire S)).isSome := by
  obtain ⟨kv, rfl⟩ := SetKind.of_setMember hsm
  have hb : ∀ x ∈ S.1, ((c.p (k.elem.into x)).bind kv.elem.out).isSome = true := by
    intro x hx
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hall x hx)
    obtain ⟨y, hy⟩ := SetKind.out_of_member (hv hv')
    rw [hv']; exact Option.isSome_iff_exists.mpr ⟨y, hy⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (setImage_isSome_of hb)
  have hK : setAtK .dual c k.elem.into S kv = some (kv.wire ⟨T, setImage_nonempty hT S.2⟩) :=
    setAtK_eq.mpr ⟨_, (neSetImage_eq_setImage (T := ⟨T, setImage_nonempty hT S.2⟩)).mpr hT, rfl⟩
  have hmiss : ∀ k', k' ≠ kv → setAtK .dual c k.elem.into S k' = none := fun k' hne => by
    obtain ⟨x₀, hx₀⟩ := S.2
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hall x₀ hx₀)
    have hn : (c.p (k.elem.into x₀)).bind k'.elem.out = none := by
      rw [hv', Option.bind_some]
      rcases (k'.elem.out v).eq_none_or_eq_some with hz | ⟨z, hz⟩
      · exact hz
      · exact absurd (SetKind.member_inj ((SetKind.member_of_out hz).symm.trans (hv hv'))) hne
    unfold setAtK
    rw [neSetImage_none (setImage_none_of hx₀ hn)]; rfl
  have e : (setCodec c).f .dual (k.wire S) = some _ :=
    (setCodec_wire_f (c := c) (o := .dual) (S := S)).trans (setAt_of hK hmiss)
  exact Option.isSome_iff_exists.mpr ⟨_, e⟩

/-- **The square of the set, as an equation of partial maps**: where the element reads values of
    one member of `S`, `N` or `B`, the set migrates as the image of the migration of its elements,
    and refuses where an element refuses. This is the set obligation at the read: `SetElem` asks
    the same of the write. -/
theorem mig_setCodec_natural {c : Codec} (h : LawfulCore c)
    (hk : ∀ m, Alg.MigKeeps c fun a : Attr => a.member = m)
    {mv μS : Member} (hsm : setMember mv = some μS) (hv : ∀ {a v}, c.p a = some v → v.member = mv)
    {k : SetKind} (S : NEFinset k.Carrier) :
    (setCodec c).mig (k.wire S) =
      (neSetImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S).map k.wire := by
  rcases ((setCodec c).p (k.wire S)).eq_none_or_eq_some with hr | ⟨t, hr⟩
  · rw [Alg.Codec.mig, hr, Option.bind_none]
    rcases (neSetImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S).eq_none_or_eq_some
      with hU | ⟨U, hU⟩
    · rw [hU]; rfl
    · have hall : ∀ x ∈ S.1, (c.p (k.elem.into x)).isSome := fun x hx => by
        have hs := setImage_some (neSetImage_eq_setImage.mp hU) x hx
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind hs)
        obtain ⟨t', hp, -⟩ := Alg.Codec.mig_eq_some.mp hw
        rw [hp]; rfl
      have := set_read_of_member hsm hv hall
      rw [hr] at this; exact nomatch this
  · exact mig_setCodec h hk (by rw [hr]; rfl)

/-- **`set` keeps the retraction.** A set of a `LawfulCore` element is `LawfulCore`, under the
    store's set obligation. An alternate reader is such an element: a set of a `legacy` reads a set
    that holds both forms, and the write stores the current form. -/
theorem lawfulCore_setCodec {c : Codec} (h : LawfulCore c) (hs : (c.μ.bind setMember).isSome = true) :
    LawfulCore (setCodec c) where
  retract := set_retract h
  canon := set_canon h hs
  writes := set_writes h


/-! ### The keyed product

The slots, the entry steps, the rest policy and the two clauses of the codec record read no carrier
constructor, so they are the generic layer's. The two laws below are the generic ones at the `M`
prism. -/

/-- The keyed product — the doc's current-schema `object`. -/
theorem lawful_objectCodec {sems : MapOf FieldSem} {rest : RestSem} (hnf : Alg.noFill sems = true)
    (hf : ∀ k, Lawful (sems.2 k).codec)
    (hrest : ∀ c, rest = .codec c → Lawful c) :
    Lawful (objectCodec sems rest) :=
  Alg.lawful_objectCodec hnf hf hrest

end

end Calculus
