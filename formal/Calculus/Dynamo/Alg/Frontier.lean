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
