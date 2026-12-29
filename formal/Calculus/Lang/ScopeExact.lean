import Calculus.Lang.ScopeFuel

/-!
# The decision is exact over the fragment

`Scoped.disjoint_sound` proves that the answer `true` is correct. This module proves the converse
over the fragment of free constructors: where `disjoint` answers `false`, the two meanings share a
datum (`disjoint_exact`). The universe supplies the dual of its laws (`WLaws`): two primitives that
the leaf does not keep apart share a datum. The meaning says which primitives a set holds (`setOk`),
and two nodes whose positions share data share a datum (`run_shares`).

`decO_complete` is the core: over the fragment, the walk whose empty fuel answers `true` answers
`false` only where the two terms share a datum. The proof is an induction on the fuel and then on
the left term, with one case for the formers and the primitives. In `run_shares`, a list builds the
datum at one common length from the row, an object builds a map from the names that one side requires,
and a set builds a one element set from the datum of the elements. `decO_fuel_imp_decG` closes the gap to `disjoint`: the
fuel of `disjoint` is enough for the walk that reads an empty fuel as `true`.
-/

namespace Calculus.Alg.Scoped

section Frag
variable {S : Syn} [Sem S] [Leaf S.sig]

/-- **Whether a set holds the data of a primitive**: the member of the primitive has a set member. -/
def setOk (g : S.sig.Ground) : Bool :=
  match Mean.set (B := S.sig) with
  | some L => ((Mean.ground (B := S.sig) g).μ.bind L.member).isSome
  | none => false

/-- A set element of the fragment: a union of primitives that a set holds. -/
def elemFrag {N : Nat} : Graph S.sig N → Bool
  | .node (.prim g) _ => setOk g
  | .node (.union m) a => (List.finRange m).all fun p => elemFrag (a p)
  | _ => false

/-- **The fragment**: the free constructors of the datum algebra. It has no predicate, no caller
    code, no top, and only the formers that the universe has. -/
def Frag {N : Nat} : Graph S.sig N → Bool
  | .leaf _ => true
  | .node (.prim _) _ | .node .never _ => true
  | .node (.union m) a => (List.finRange m).all fun p => Frag (a p)
  | .node (.list x s y) a => (Mean.list (B := S.sig)).isSome &&
      (TOp.pos (B := S.sig) (.list x s y)).attach.all fun p => Frag (a p.1)
  | .node (.obj fs md s) a => (Mean.map (B := S.sig)).isSome &&
      !(TOp.adapts (B := S.sig) (.obj fs md s)) &&
      (TOp.pos (B := S.sig) (.obj fs md s)).attach.all fun p => Frag (a p.1)
  | .node .set a => (Mean.set (B := S.sig)).isSome && elemFrag (a ())
  | _ => false

variable (S) (o : Orient)

/-- **The witness law**, the dual of `Laws`: the primitive law. -/
structure WLaws : Prop where
  /-- Two primitives that the leaf does not keep apart share a datum. -/
  prim : ∀ g g' : S.sig.Ground, Leaf.primsApart g g' = false →
    ∃ v, ((Mean.ground (B := S.sig) g).f o v).isSome = true ∧
      ((Mean.ground (B := S.sig) g').f o v).isSome = true

end Frag

section Wit
variable {S : Syn} [Sem S] [Leaf S.sig] {τ : (s : Bool) → TableAt S.sig s} {o : Orient}

/-- **Two terms share a datum**: one datum is accepted by the meanings of both. -/
def Wit {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) (o : Orient) (x : Graph S.sig NL)
    (y : Graph S.sig NR) : Prop :=
  Share o (mng τ dL x) (mng τ dR y)

omit [Leaf S.sig] in
/-- A union accepts what one option accepts. -/
theorem union_of {N : Nat} (d : GSys τ N) {m : Nat} {a : Fin m → Graph S.sig N} (p : Fin m)
    {v : Mean.V (B := S.sig)} (h : ((mng τ d (a p)).f o v).isSome = true) :
    ((mng τ d (.node (.union m) a)).f o v).isSome = true :=
  (select_isSome_attempt _ _ _).mpr ⟨_, List.mem_ofFn.mpr ⟨p, rfl⟩, h⟩

omit [Leaf S.sig] in
/-- **The rows that read the right operand alone are complete**: where `rightC` answers `false`,
    an entry answers by its restart, and a former by its family. -/
theorem rightC_wit {NR : Nat} (dR : GSys τ NR) (P : Mean.V (B := S.sig) → Prop)
    (restart fam : Graph S.sig NR → Bool)
    (hr : ∀ j, restart (dR.sys j) = false →
      ∃ v, P v ∧ ((mng τ dR (.leaf j)).f o v).isSome = true)
    (hf : ∀ op b, (TOp.cls op).isSome = true → Frag (.node op b) = true → fam (.node op b) = false →
      ∃ v, P v ∧ ((mng τ dR (.node op b)).f o v).isSome = true) :
    ∀ y, Frag y = true → rightC dR.sys restart fam y = false →
      ∃ v, P v ∧ ((mng τ dR y).f o v).isSome = true := by
  intro y
  induction y with
  | leaf j =>
    intro _ h
    simp only [rightC, Bool.or_eq_false_iff] at h
    exact hr j h.2
  | node op a ih =>
    intro hF h
    cases op with
    | never => exact nomatch h
    | refine _ _ => exact nomatch hF
    | union m =>
      simp only [rightC, Bool.or_eq_false_iff] at h
      simp only [Frag] at hF
      obtain ⟨p, -, hp⟩ := all_false h.2
      obtain ⟨v, h1, h2⟩ := ih p (List.all_eq_true.mp hF p (List.mem_finRange p)) hp
      exact ⟨v, h1, union_of dR p h2⟩
    | prim _ | set | list _ _ _ | obj _ _ _ => exact hf _ _ rfl hF h
    | opaq => exact nomatch hF
    | held _ _ _ => exact nomatch hF
    | legacy => exact nomatch hF


omit [Leaf S.sig] in
/-- A set element of the fragment is in the fragment. -/
theorem frag_of_elemFrag {N : Nat} (t : Graph S.sig N) :
    elemFrag t = true → Frag t = true := by
  induction t with
  | leaf _ => intro h; exact nomatch h
  | node op a ih =>
    intro h
    cases op with
    | prim _ => rfl
    | union m =>
      simp only [elemFrag] at h
      simp only [Frag]
      exact List.all_eq_true.mpr fun p hp => ih p (List.all_eq_true.mp h p hp)
    | _ => simp [elemFrag] at h

omit [Leaf S.sig] in
/-- **A set element of the fragment keeps the member**, and the member of each datum has a set member. -/
theorem elemFrag_keeps {N : Nat} (d : GSys τ N) {L : SetF (Mean.V (B := S.sig)) (Mean.Mem (B := S.sig)) Mean.mem Mean.d}
    (hL : Mean.set (B := S.sig) = some L) (t : Graph S.sig N) : elemFrag t = true →
      ∀ u v, (mng τ d t).f o u = some v → Mean.mem v = Mean.mem u ∧ ∃ m, L.member (Mean.mem u) = some m := by
  induction t with
  | leaf _ => intro h; exact nomatch h
  | node op a ih =>
    intro h u v hv
    cases op with
    | prim g =>
      obtain ⟨h1, h2⟩ := ground_mem g hv
      simp only [elemFrag, setOk, hL, h1, Option.bind_some] at h
      exact ⟨h2, Option.isSome_iff_exists.mp h⟩
    | union m =>
      simp only [elemFrag] at h
      obtain ⟨c, hc, hr⟩ := select_eq_some.mp
        (show select (List.ofFn fun p => mng τ d (a p)) (·.f o) u = some v from hv)
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some hc)
      exact ih p (List.all_eq_true.mp h p (List.mem_finRange p)) u v hr
    | _ => simp [elemFrag] at h

/-- A walk whose answer `false` has a datum. -/
def Complete {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) (o : Orient)
    (prev : Tbl NL NR → Graph S.sig NL → Graph S.sig NR → Bool) : Prop :=
  ∀ A x y, Frag x = true → Frag y = true → prev A x y = false → Wit dL dR o x y


omit [Leaf S.sig] in
/-- A term and its entry share the data of the entry. -/
theorem wit_leaf_left {NL NR : Nat} {dL : GSys τ NL} {dR : GSys τ NR} {j : Fin NL}
    {y : Graph S.sig NR} (h : Wit dL dR o (dL.sys j) y) : Wit dL dR o (.leaf j) y := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, by rw [mng_leaf]; exact h1, h2⟩

omit [Leaf S.sig] in
/-- The same at the right operand. -/
theorem wit_leaf_right {NL NR : Nat} {dL : GSys τ NL} {dR : GSys τ NR} {x : Graph S.sig NL}
    {j : Fin NR} (h : Wit dL dR o x (dR.sys j)) : Wit dL dR o x (.leaf j) := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h1, by rw [mng_leaf]; exact h2⟩

omit [Leaf S.sig] in
/-- A list node of the fragment has a list former and a fragment term at each position. -/
theorem frag_list {N n m : Nat} {s : Fin 2} {a : (TOp.list n s m (B := S.sig)).Pos → Graph S.sig N}
    (h : Frag (.node (.list n s m) a) = true) :
    (Mean.list (B := S.sig)).isSome = true ∧ ∀ q, Frag (a q) = true := by
  simp only [Frag, Bool.and_eq_true] at h
  exact ⟨h.1, fun q => List.all_eq_true.mp h.2 ⟨q, TOp.pos_complete _ q⟩ (List.mem_attach _ _)⟩

omit [Leaf S.sig] in
/-- An object node of the fragment has a map former, no fill and a fragment term at each
    position. -/
theorem frag_obj {N : Nat} {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {w : Fin 2}
    {a : (TOp.obj fs md w (B := S.sig)).Pos → Graph S.sig N}
    (h : Frag (.node (.obj fs md w) a) = true) :
    (Mean.map (B := S.sig)).isSome = true ∧ (∀ x, md x = .req ∨ md x = .opt) ∧
      (∀ q, Frag (a q) = true) := by
  simp only [Frag, Bool.and_eq_true] at h
  refine ⟨h.1.1, fun x => ?_, fun q => List.all_eq_true.mp h.2 ⟨q, TOp.pos_complete _ q⟩ (List.mem_attach _ _)⟩
  have h2 := h.1.2
  simp only [TOp.adapts, Bool.not_eq_true', List.any_eq_false] at h2
  have := h2 x (keyPos_complete fs x)
  cases hm : md x with
  | req => exact Or.inl rfl
  | opt => exact Or.inr rfl
  | fill _ => rw [hm] at this; exact absurd rfl this

/-- **The test of a pair below a guard is complete.** -/
theorem pairX_wit {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR)
    (hL : ∀ i, Frag (dL.sys i) = true) (hR : ∀ j, Frag (dR.sys j) = true)
    (prev : Tbl NL NR → Graph S.sig NL → Graph S.sig NR → Bool)
    (hp : Complete dL dR o prev) (A : Tbl NL NR) (t : Graph S.sig NL) (u : Graph S.sig NR)
    (hu : Frag u = true) (ht : Frag t = true)
    (ih : ∀ y, Frag y = true → rowG dL.sys dR.sys prev A t y = false → Wit dL dR o t y)
    (h : pairX (sL := dL.sys) (sR := dR.sys) prev A t (rowG dL.sys dR.sys prev A t) u = false) :
    Wit dL dR o t u := by
  cases t with
  | leaf i =>
    cases u with
    | leaf j =>
      simp only [pairX, Bool.or_eq_false_iff] at h
      exact wit_leaf_left (wit_leaf_right (hp _ _ _ (hL i) (hR j) h.2))
    | node op b => exact ih _ hu h
  | node op a => exact ih _ hu h


variable (o) in
/-- **The premise of the converse** at a former or a primitive: the universe has the former, a set
    reads elements that keep their member and have a set, and an object has no fill. -/
def TOp.Exact : (op : TOp S.sig) → (op.Pos → Mean.C S.sig) → Prop
  | .prim _, _ => True
  | .set, a => ∃ L, Mean.set (B := S.sig) = some L ∧ ∀ u v, (a ()).f o u = some v →
      Mean.mem v = Mean.mem u ∧ ∃ m, L.member (Mean.mem u) = some m
  | .list _ _ _, _ => (Mean.list (B := S.sig)).isSome = true
  | .obj _ md _, _ => (Mean.map (B := S.sig)).isSome = true ∧ ∀ x, md x = .req ∨ md x = .opt
  | _, _ => False

omit [Leaf S.sig] in
/-- An object with no fill accepts the absence of each name that it does not require. -/
theorem absent_opt {F : MapA (Mean.V (B := S.sig)) (Mean.Mem (B := S.sig)) Mean.mem Mean.d}
    {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {t : Fin 2} {k : String}
    (hmd : ∀ x, md x = .req ∨ md x = .opt) (h : reqS md k = false) :
    (objShape F fs md t).absent o k = some none := by
  simp only [reqS] at h
  simp only [objShape]
  split
  · next hk =>
    rw [dif_pos hk] at h
    rcases hmd ⟨k, hk⟩ with e | e
    · rw [e] at h; exact nomatch h
    · rw [e]; rfl
  · rfl

/-- **Two nodes share a datum** where their positions share data. -/
theorem run_shares (wl : WLaws S o) {op op' : TOp S.sig} {a : op.Pos → Mean.C S.sig}
    {b : op'.Pos → Mean.C S.sig} (ha : TOp.Exact o op a) (hb : TOp.Exact o op' b)
    (h : TOp.Shares op op' fun p q => Share o (a p) (b q)) : Share o (TOp.run τ op a) (TOp.run τ op' b) := by
  cases op with
  | prim g => cases op' with
    | prim g' => exact wl.prim g g' h
    | _ => exact h.elim
  | set => cases op' with
    | set =>
      obtain ⟨u, h1, h2⟩ := h
      obtain ⟨L, hL, ka⟩ := ha
      obtain ⟨L', hL', kb⟩ := hb
      cases hL.symm.trans hL'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨m, hm⟩ := (ka u v hv).2
      obtain ⟨X, hX⟩ := L.unit hm
      refine ⟨X, ?_, ?_⟩ <;> simp only [TOp.run, hL]
      · exact (runSet_answers L fun u v h => (ka u v h).1).2 ⟨⟨u, (hX u).2 rfl⟩, fun x hx => (hX x).1 hx ▸ h1⟩
      · exact (runSet_answers L fun u v h => (kb u v h).1).2 ⟨⟨u, (hX u).2 rfl⟩, fun x hx => (hX x).1 hx ▸ h2⟩
    | _ => exact h.elim
  | list n t m => cases op' with
    | list n' t' m' =>
      obtain ⟨l, r, r', hr, hr', hF⟩ := h
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨xs, h1, h2⟩ : ∃ xs : List (Mean.V (B := S.sig)),
          List.Forall₂ (fun p x => ((a p).f o x).isSome = true) r xs ∧
          List.Forall₂ (fun q x => ((b q).f o x).isSome = true) r' xs := by
        clear hr hr'
        induction hF with
        | nil => exact ⟨[], .nil, .nil⟩
        | cons hw _ ih => obtain ⟨v, e1, e2⟩ := hw; obtain ⟨xs, f1, f2⟩ := ih; exact ⟨v :: xs, .cons e1 f1, .cons e2 f2⟩
      obtain rfl : xs.length = l := h1.length_eq.symm.trans (rowOfG_length hr)
      refine ⟨L.p.into xs, ?_, ?_⟩ <;> simp only [TOp.run, hL]
      · exact runList_answers.mpr ⟨r, hr, h1⟩
      · exact runList_answers.mpr ⟨r', hr', h2⟩
    | _ => exact h.elim
  | obj fs md t => cases op' with
    | obj fs' md' t' =>
      obtain ⟨hF, hmd⟩ := ha
      obtain ⟨-, hmd'⟩ := hb
      obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hF
      obtain ⟨x, hx⟩ := MapOf.of_family (l := (keysOf fs ++ keysOf fs').filter fun k => reqS md k || reqS md' k)
        (R := fun k u => (∃ p, objRow fs md t k = some p ∧ ((a p).f o u).isSome = true) ∧
          ∃ q, objRow fs' md' t' k = some q ∧ ((b q).f o u).isSome = true) fun k hk => by
          obtain ⟨p, q, hp, hq, u, h1, h2⟩ := h k (List.mem_filter.mp hk).2
          exact ⟨u, ⟨p, hp, h1⟩, q, hq, h2⟩
      have key : ∀ k, (∃ w, (objShape F fs md t).slot a o k (x.at k) w) ∧
          ∃ w, (objShape F fs' md' t').slot b o k (x.at k) w := fun k => by
        rcases hx k with ⟨u, e, ⟨p, hp, h1⟩, q, hq, h2⟩ | ⟨e, hk⟩ <;> rw [e]
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp h2
          exact ⟨⟨_, p, v, hp, hv, rfl⟩, _, q, v', hq, hv', rfl⟩
        · have hK : (reqS md k || reqS md' k) = false := Bool.eq_false_iff.mpr fun hK => hk (List.mem_filter.mpr
            ⟨List.mem_append.mpr ((Bool.or_eq_true_iff.mp hK).imp (mem_keysOf.mpr <| mem_of_reqS ·)
              (mem_keysOf.mpr <| mem_of_reqS ·)), hK⟩)
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hK
          exact ⟨⟨_, absent_opt hmd h1⟩, _, absent_opt hmd' h2⟩
      refine ⟨F.p.into x, ?_, ?_⟩ <;> simp only [TOp.run, hF]
      · exact runObj_answers.mpr fun k => (key k).1
      · exact runObj_answers.mpr fun k => (key k).2
    | _ => exact h.elim
  | _ => exact ha.elim

omit [Leaf S.sig] in
/-- A former or a primitive of the fragment has the premise of the converse, and a fragment term at each
    position. -/
theorem frag_exact {N : Nat} (d : GSys τ N) {op : TOp S.sig} {a : op.Pos → Graph S.sig N}
    (hc : op.cls.isSome = true) (h : Frag (.node op a) = true) :
    TOp.Exact o op (fun p => mng τ d (a p)) ∧ ∀ p, Frag (a p) = true := by
  cases op with
  | prim _ => exact ⟨trivial, fun p => nomatch p⟩
  | set =>
    simp only [Frag, Bool.and_eq_true] at h
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h.1
    exact ⟨⟨L, hL, elemFrag_keeps d hL _ h.2⟩, fun _ => frag_of_elemFrag _ h.2⟩
  | list _ _ _ => exact frag_list h
  | obj _ _ _ => obtain ⟨h1, h2, h3⟩ := frag_obj h; exact ⟨⟨h1, h2⟩, h3⟩
  | _ => exact nomatch hc

/-- **A row is complete** where the walk that it reads is complete. -/
theorem row_wit {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) (wl : WLaws S o)
    (hL : ∀ i, Frag (dL.sys i) = true) (hR : ∀ j, Frag (dR.sys j) = true)
    (prev : Tbl NL NR → Graph S.sig NL → Graph S.sig NR → Bool)
    (hp : Complete dL dR o prev) (A : Tbl NL NR) :
    ∀ x, Frag x = true → ∀ y, Frag y = true →
      rowG dL.sys dR.sys prev A x y = false → Wit dL dR o x y := by
  intro x
  induction x with
  | leaf j => exact fun _ y hy h => wit_leaf_left (hp A _ y (hL j) hy h)
  | node op a ih =>
    intro hx y hy h
    have former : op.cls.isSome = true → Wit dL dR o (.node op a) y := fun hc => by
      replace h := ((goW_eq_rowT (rowSpecG dL.sys dR.sys) prev A (.node op a) y).trans
        (rowT_former hc a _ _ y)).symm.trans h
      refine rightC_wit dR _ _ _ (fun j hj => wit_leaf_right (hp A _ _ hx (hR j) hj)) ?_ y hy h
      intro op' b hc' hy' hfam
      obtain ⟨ha, hq⟩ := frag_exact (o := o) dL hc hx
      obtain ⟨hb, hq'⟩ := frag_exact (o := o) dR hc' hy'
      have hT := fun p u hu => pairX_wit dL dR hL hR prev hp A (a p) u hu (hq p) (ih p (hq p))
      exact run_shares wl ha hb ((shares_of_famOf (fun p => Bool.not_eq_false _ ▸ fun e => by
        obtain ⟨_, _, h⟩ := hT p Graph.never rfl e; exact nomatch h) hc hc' hfam).mono fun p q => hT p _ (hq' q))
    cases op with
    | never => exact nomatch h
    | refine _ _ | opaq | held _ _ _ | legacy => exact nomatch hx
    | union m =>
      simp only [Frag] at hx
      obtain ⟨p, -, hp'⟩ := all_false h
      obtain ⟨v, h1, h2⟩ := ih p (List.all_eq_true.mp hx p (List.mem_finRange p)) y hy hp'
      exact ⟨v, union_of dL p h1, h2⟩
    | prim _ | set | list _ _ _ | obj _ _ _ => exact former rfl


/-- **Completeness of the optimistic walk**: over the fragment, an answer `false` at any fuel and
    any table has a common datum. -/
theorem decO_complete {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) (wl : WLaws S o)
    (hL : ∀ i, Frag (dL.sys i) = true) (hR : ∀ j, Frag (dR.sys j) = true) :
    ∀ n, Complete dL dR o (decO dL.sys dR.sys n)
  | 0 => fun _ _ _ _ _ h => nomatch h
  | n + 1 => fun A x y hx hy h =>
    row_wit dL dR wl hL hR (decO dL.sys dR.sys n) (decO_complete dL dR wl hL hR n) A x hx y hy h

end Wit

section Exact
variable {S : Syn} [Sem S] [Leaf S.sig] [Shapes S]
  {τ : (s : Bool) → TableAt S.sig s} {o : Orient}

omit [Shapes S] in
/-- **A refused pair has a common datum.** Two closed codecs of the fragment that `disjoint` does not
    separate both accept one datum. -/
theorem disjoint_false_witness (wl : WLaws S o) {NL NR : Nat}
    {dL : Closed S.sig NL} {dR : Closed S.sig NR} {rL : Fin NL} {rR : Fin NR}
    (hL : ∀ i, Frag (dL.graph i) = true) (hR : ∀ j, Frag (dR.graph j) = true)
    (hd : disjoint dL rL dR rR = false) : ∃ v : Mean.V (B := S.sig),
      ((Closed.meaning τ dL rL).f o v).isSome = true ∧ ((Closed.meaning τ dR rR).f o v).isSome = true := by
  have hO : decO dL.graph dR.graph (fuel NL NR) [] (.leaf rL) (.leaf rR) = false := by
    cases hc : decO dL.graph dR.graph (fuel NL NR) [] (.leaf rL) (.leaf rR) with
    | false => rfl
    | true =>
      have := decO_fuel_imp_decG dL.graph dR.graph (fun i => i.val) (fun j => j.val)
        (Closed.fueled dL dR) rL rR hc
      rw [disjoint] at hd
      rw [hd] at this
      exact nomatch this
  obtain ⟨v, h1, h2⟩ := decO_complete (Closed.toG τ dL) (Closed.toG τ dR) wl hL hR _ [] _ _ rfl rfl hO
  exact ⟨v, h1, h2⟩

/-- **The decision is exact over the fragment.** Two closed codecs of the fragment share no datum
    exactly where `disjoint` answers `true`. The universe supplies the laws of the decision and
    their duals. -/
theorem disjoint_exact (laws : Laws S o) (wl : WLaws S o) {NL NR : Nat}
    {dL : Closed S.sig NL} {dR : Closed S.sig NR} {rL : Fin NL} {rR : Fin NR}
    (hL : ∀ i, Frag (dL.graph i) = true) (hR : ∀ j, Frag (dR.graph j) = true) :
    disjoint dL rL dR rR = true ↔ ∀ v : Mean.V (B := S.sig),
      (((Closed.meaning τ dL rL).f o v).isSome && ((Closed.meaning τ dR rR).f o v).isSome) = false := by
  refine ⟨fun h v => disjoint_sound laws h v, fun h => ?_⟩
  cases hd : disjoint dL rL dR rR with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨v, h1, h2⟩ := disjoint_false_witness (τ := τ) wl hL hR hd
    have := h v
    rw [h1, h2] at this
    exact nomatch this

/-- **Inhabitation is the self disjointness.** A closed codec of the fragment accepts a datum
    exactly where `disjoint` answers `false` at the pair of the codec with itself. -/
theorem inhabited_iff (laws : Laws S o) (wl : WLaws S o) {N : Nat}
    {d : Closed S.sig N} {r : Fin N} (h : ∀ i, Frag (d.graph i) = true) :
    (∃ v : Mean.V (B := S.sig), ((Closed.meaning τ d r).f o v).isSome = true) ↔
      disjoint d r d r = false := by
  constructor
  · rintro ⟨v, hv⟩
    cases hd : disjoint d r d r with
    | false => rfl
    | true =>
      have := disjoint_sound (τ := τ) laws hd v
      rw [hv] at this
      exact nomatch this
  · intro hd
    obtain ⟨v, h1, _⟩ := disjoint_false_witness (τ := τ) wl h h hd
    exact ⟨v, h1⟩

end Exact

end Calculus.Alg.Scoped
