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
theorem mig_setCodec {c : Codec}
    (hk : ∀ m, Alg.MigKeeps c fun a : Attr => a.member = m)
    {k : SetKind} {S : NEFinset k.Carrier} (hr : ((setCodec c).p (k.wire S)).isSome) :
    (setCodec c).mig (k.wire S) =
      (neSetImage (fun x => (c.mig (k.elem.into x)).bind k.elem.out) S).map k.wire := by
  have hl : ∀ x y, setMove c.mig x = some y ↔ (Alg.Elems.ofMem setElem setElem_ext).lift (fun _ => True)
      (fun _ u w => c.mig u = some w) x y := fun _ _ => setMove_lift
  refine Option.ext fun b => (setCodec_isLift.mig (fun _ _ _ _ h h' => Option.some.inj (h.symm.trans h')) fun _ => hr).trans
    (((Alg.Elems.lift_iff (fun _ => Iff.rfl) fun _ _ _ => Alg.Codec.mig_eq_some.symm).trans (hl _ _).symm).trans ?_)
  -- the move picks the kind `k`, because the migration keeps the member
  rw [Option.map_eq_some_iff, setMove, setCodec_wire_f]
  have hkind : ∀ {k' a}, setAtK .host (moveCodec c.mig) k.elem.into S k' = some a → k' = k := fun {k' a} ha => by
    obtain ⟨T, hT, -⟩ := setAtK_eq.mp ha
    obtain ⟨s, hs⟩ := S.2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (setImage_some (neSetImage_eq_setImage.mp hT) s hs)
    exact SetKind.member_inj ((SetKind.member_into k' y).symm.trans
      (hk _ (SetKind.member_into k s) (k'.elem.bind_out hy)))
  constructor
  · intro h
    obtain ⟨k', hk'⟩ := setAt_some h
    cases hkind hk'
    obtain ⟨T, hT, rfl⟩ := setAtK_eq.mp hk'
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    refine setAt_of (setAtK_eq.mpr ⟨T, hT, rfl⟩) fun k' hne => ?_
    rcases (setAtK .host (moveCodec c.mig) k.elem.into S k').eq_none_or_eq_some with h | ⟨_, h⟩
    · exact h
    · exact absurd (hkind h) hne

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
theorem mig_setCodec_natural {c : Codec}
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
  · exact mig_setCodec hk (by rw [hr]; rfl)


/-! ### The keyed product

The slots, the entry steps, the rest policy and the two clauses of the codec record read no carrier
constructor, so they are the generic layer's. The two laws below are the generic ones at the `M`
prism. -/

end

end Calculus
