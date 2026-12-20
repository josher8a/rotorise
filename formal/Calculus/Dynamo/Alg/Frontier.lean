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

On `Finset` these are the element codec's own laws. The three set
payloads are three constructors, and non-emptiness is `Finset.Nonempty`, so no proof splits a
payload or carries a side condition. -/

/-- The element of a set kind holds the member of that kind. -/
theorem SetKind.member_into (k : SetKind) (x : k.Carrier) : (k.elem.into x).member = k.member := by
  cases k <;> rfl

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


/-! ### The keyed product

The slots, the entry steps, the rest policy and the two clauses of the codec record read no carrier
constructor, so they are the generic layer's. The two laws below are the generic ones at the `M`
prism. -/

end

end Calculus
