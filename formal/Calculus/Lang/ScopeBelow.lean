import Calculus.Lang.ScopeDisjoint

/-!
# Containment over the graph of a closed codec

`Scoped.below` decides the containment of two closed codecs: at the orientation, each datum that
the left meaning accepts, the right meaning accepts too. This is extraction (`extractF`) read on
two closed codecs. The decision reads the flat graph of each closed codec, with one row per
operation of the left operand (`rowSpecS`). The bottom is below each term. A union is below a term
where each option is, and a refinement is below a term where its inner term is. Any other left
term reads the right operand through `rightS`: a union on the right accepts what one option
accepts, and an `opaq` on the right accepts each datum. The walk is the walk of `Scoped.disjoint`.
A fuel bounds the walk, and an empty fuel answers `false`.

`Scoped.below_sound` states the soundness against `Closed.meaning`. The pairs that the walk visits
form one relation (`Vis`), and the relation is post-fixed up to the unfolding of two entries
(`vis_postW`). The proof is a rule induction on the derivation of the left answer (`Eval`). The
right side has no derivation, because the proof must produce the right answer. So the proof reads
the right operand by a strong induction on the index of the right entry: an unguarded edge of a
closed codec lowers the entry (`SSys.order`), and `rightS` unfolds an entry at an unguarded
position only.
-/

namespace Calculus.Alg.Scoped

/-- **The order of two primitives**, a fact of the signature: each datum that the left primitive
    accepts, the right primitive accepts too. -/
class LeafLe (B : Sig) where
  /-- Whether each datum of the left primitive is a datum of the right primitive. -/
  primLe : B.Ground → B.Ground → Bool

variable {B : Sig}

/-! ## The rows -/

section Rows
variable {NL NR : Nat} (sL : Fin NL → Graph B NL) (sR : Fin NR → Graph B NR)

/-- **The rows of the right operand that accept a datum**, the dual of `rightC`. `fam` answers
    each term first. The bottom accepts nothing. A union accepts what one option accepts. An entry
    unfolds through `restart`. -/
def rightS (restart fam : Graph B NR → Bool) : Graph B NR → Bool
  | .leaf j => fam (.leaf j) || restart (sR j)
  | .node .never _ => false
  | .node (.union m) a => fam (.node (.union m) a) ||
      (List.finRange m).any fun p => rightS restart fam (a p)
  | y => fam y

/-- The family of the top: an `opaq` on the right accepts each datum. -/
def famTop : Graph B NR → Bool
  | .node .opaq _ => true
  | _ => false

/-- The family of a primitive: a primitive that the order puts above it, or an `opaq`. -/
def famPrimS [LeafLe B] (g : B.Ground) : Graph B NR → Bool
  | .node (.prim g') _ => LeafLe.primLe g g'
  | .node .opaq _ => true
  | _ => false

/-- **The row of containment**, one case for each operation of the left operand. -/
def rowSpecS [LeafLe B] : Row sL sR where
  leaf rs j y := rs (sL j) y
  node rs op a self _ y := match op, a, self with
    | .never, _, _ => true
    | .refine _ _, _, self => self () y
    | .union m, _, self => (List.finRange m).all fun p => self p y
    | .prim g, a, _ => rightS sR (rs (.node (.prim g) a)) (famPrimS g) y
    | op, a, _ => rightS sR (rs (.node op a)) famTop y

/-- **The walk at a fuel**, the walk of the row of containment. -/
def belowG [LeafLe B] : Nat → Tbl NL NR → Graph B NL → Graph B NR → Bool :=
  walk (rowSpecS sL sR)

end Rows

/-- **Whether each datum of the left closed codec is a datum of the right closed codec**, at
    their roots. The fuel is the fuel of `disjoint`. -/
def below [LeafLe B] {NL NR : Nat} (dL : Closed B NL) (rL : Fin NL) (dR : Closed B NR)
    (rR : Fin NR) : Bool :=
  belowG dL.graph dR.graph (fuel NL NR) [] (.leaf rL) (.leaf rR)

/-- **The laws of a universe that containment reads**, at one orientation, over codecs. -/
structure SLaws (S : Syn) [Sem S] [LeafLe S.sig] (o : Orient) : Prop where
  /-- A primitive that the order puts above another accepts each datum of the other. -/
  prim : ∀ g g', LeafLe.primLe g g' = true → ∀ v,
    ((Mean.ground (B := S.sig) g).f o v).isSome = true →
      ((Mean.ground (B := S.sig) g').f o v).isSome = true

/-! ## Soundness -/

section Sound
variable {S : Syn} [Sem S] {τ : (s : Bool) → TableAt S.sig s} {o : Orient}
  {v : Mean.V (B := S.sig)}

/-- **A union accepts what one of its options accepts.** -/
theorem union_of_acc {N : Nat} (d : GSys τ N) :
    ∀ {m : Nat} (a : Fin m → Graph S.sig N) (p : Fin m), ((mng τ d (a p)).f o v).isSome = true →
      ((mng τ d (.node (TOp.union m) a)).f o v).isSome = true
  | 0, _, p, _ => p.elim0
  | m + 1, a, p, h => by
    rw [mng_union_succ]
    rcases Bool.eq_false_or_eq_true ((mng τ d (a 0)).f o v).isSome with h0 | h0
    · rw [if_pos h0]; exact h0
    · rw [if_neg (fun h' => Bool.false_ne_true (h0.symm.trans h'))]
      revert h
      refine Fin.cases (motive := fun p => ((mng τ d (a p)).f o v).isSome = true → _)
        (fun h => absurd (h0.symm.trans h) Bool.false_ne_true) (fun q h => ?_) p
      exact union_of_acc d (fun q : Fin m => a q.succ) q h

/-- **The rows of the right operand accept the datum**, by structural induction on the right term:
    a term of the family accepts it, and each entry that the rows unfold below the bound `n`
    accepts it. -/
theorem rightS_acc {NR : Nat} (dR : GSys τ NR) {restart fam : Graph S.sig NR → Bool} (n : Nat)
    (hfam : ∀ y, fam y = true → ((mng τ dR y).f o v).isSome = true)
    (hres : ∀ j : Fin NR, j.val < n → restart (dR.sys j) = true →
      ((mng τ dR (.leaf j)).f o v).isSome = true) :
    ∀ y : Graph S.sig NR, (∀ k : Fin NR, y.ulv (TSig S.sig) k = true → k.val < n) →
      rightS dR.sys restart fam y = true → ((mng τ dR y).f o v).isSome = true := by
  intro y
  induction y with
  | leaf j =>
    intro hn h
    simp only [rightS, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hfam _ h
    · exact hres j (hn j (decide_eq_true rfl)) h
  | node op a ih =>
    intro hn h
    cases op with
    | never => exact nomatch h
    | union m =>
      simp only [rightS, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and] at h
      rcases h with h | ⟨p, hp⟩
      · exact hfam _ h
      · exact union_of_acc dR a p
          (ih p (fun k hk => hn k (Flat.ulv_node_iff.mpr ⟨rfl, p, hk⟩)) hp)
    | prim _ | opaq | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _ =>
      exact hfam _ h

/-- An `opaq` accepts each datum, so the family of the top accepts the datum. -/
theorem famTop_acc {N : Nat} (d : GSys τ N) :
    ∀ y : Graph S.sig N, famTop y = true → ((mng τ d y).f o v).isSome = true
  | .node .opaq _, _ => by rw [mng_of_eval d Eval.opaq]; rfl
  | .leaf _, h => nomatch h
  | .node (.prim _) _, h | .node .never _, h | .node .set _, h | .node (.list _ _ _) _, h
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy _) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

variable [LeafLe S.sig]

/-- The family of a primitive that accepts the datum accepts the datum: the law of the order, or
    an `opaq`. -/
theorem famPrimS_acc (laws : SLaws S o) {N : Nat} (d : GSys τ N) {g : S.sig.Ground}
    (hg : ((Mean.ground (B := S.sig) g).f o v).isSome = true) :
    ∀ y : Graph S.sig N, famPrimS g y = true → ((mng τ d y).f o v).isSome = true
  | .node (.prim g') _, h => laws.prim g g' h v hg
  | .node .opaq _, _ => by rw [mng_of_eval d Eval.opaq]; rfl
  | .leaf _, h => nomatch h
  | .node .never _, h | .node .set _, h | .node (.list _ _ _) _, h
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy _) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

variable {NL NR : Nat} {cL : Closed S.sig NL} {cR : Closed S.sig NR}

/-- **A left node that reads the right operand through `rightS`**: each term that its rows admit
    accepts the datum, where each term of the family accepts it. The proof is a strong induction
    on the bound of the unguarded entries of the right term. -/
theorem rows_at {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph) R) {x : Graph S.sig NL} (hx : ∀ i, x ≠ .leaf i)
    {fam : Graph S.sig NR → Bool}
    (hfam : ∀ y, fam y = true → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (heq : ∀ Rr Rc y, rowT (rowSpecS cL.graph cR.graph) Rr Rc x y = rightS cR.graph (Rr x) fam y) :
    ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y, rowT (rowSpecS cL.graph cR.graph) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  suffices H : ∀ n Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      (∀ k : Fin NR, y.ulv (TSig S.sig) k = true → k.val < n) →
      rowT (rowSpecS cL.graph cR.graph) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true from
    fun Rr Rc hr hc y h => H NR Rr Rc hr hc y (fun k _ => k.isLt) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Rr Rc hr _ y hn h
  rw [heq] at h
  refine rightS_acc (Closed.toG τ cR) n hfam (fun j hj hres => ?_) y hn h
  rw [mng_leaf]
  rcases hR x (cR.graph j) (hr _ _ hres) with ⟨Rr', Rc', h1, h3, h4⟩ | ⟨i, _, hxi, _⟩
  · exact ih j.val hj Rr' Rc' h1 h3 (cR.graph j) (fun k hk => (SSys.order cR).1 j k hk) h4
  · exact absurd hxi (hx i)

/-- **The relation from the rows**, at one input: each term that the relation pairs with the left
    term accepts the datum. -/
theorem rformS {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph) R) {x : Graph S.sig NL}
    (hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (hleaf : ∀ i j, x = .leaf i → R (cL.graph i) (cR.graph j) →
      ((mng τ (Closed.toG τ cR) (cR.graph j)).f o v).isSome = true) :
    ∀ y, R x y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  intro y hy
  rcases hR x y hy with ⟨Rr, Rc, h1, h3, h4⟩ | ⟨i, j, rfl, rfl, h⟩
  · exact hrows Rr Rc h1 h3 _ h4
  · rw [mng_leaf]; exact hleaf i j rfl h

/-- **A left node below the top only**: each term that its rows or the relation admit accepts the
    datum, where each term of the family accepts it. -/
theorem node_at {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph) R) {op : TOp S.sig} {a : op.Pos → Graph S.sig NL}
    {fam : Graph S.sig NR → Bool}
    (hfam : ∀ y, fam y = true → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (heq : ∀ Rr Rc y, rowT (rowSpecS cL.graph cR.graph) Rr Rc (.node op a) y =
      rightS cR.graph (Rr (.node op a)) fam y) :
    (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph) Rr Rc (.node op a) y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
    ∀ y, R (.node op a) y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
  have hrows := rows_at hR (fun _ h => by cases h) hfam heq
  ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩

/-- **Soundness of `below` by rule induction on the left derivation**, over a relation post-fixed
    up to unfolding: where the left term accepts the datum, each term that the relation pairs with
    the left term accepts the datum too. -/
theorem post_soundS (laws : SLaws S o) {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph) R) :
    ∀ {x o' v r}, Eval (Closed.toG τ cL) x o' v r → o' = o → ∀ w, r = some w →
      (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph) Rr Rc x y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
      ∀ y, R x y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  intro x o' v r h
  induction h with
  | @leaf i o' v r _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph) Rr Rc (.leaf i) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
      fun _ _ hr _ y h => IH.2 y (hr _ _ h)
    exact ⟨hrows, rformS hR hrows fun i' j hxi h => by cases hxi; exact IH.2 _ h⟩
  | @prim g a o' v =>
    intro ho w hw; subst o'
    exact node_at hR (famPrimS_acc laws _ (by rw [hw]; rfl)) fun _ _ _ => rfl
  | @opaq a o' v =>
    intro ho w hw; subst o'
    exact node_at hR (famTop_acc _) fun _ _ _ => rfl
  | never => exact fun _ w hw => nomatch hw
  | @refine p pA a o' v r _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w (bind_some_eq hw)
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph) Rr Rc (.node (.refine p pA) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
      fun Rr Rc hr hc y h => IH.1 Rr Rc hr hc y h
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | unionNil => exact fun _ w hw => nomatch hw
  | @unionHead m o' v w' a _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph) Rr Rc (.node (.union (m + 1)) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
      intro Rr Rc hr hc y h
      simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies] at h
      exact IH.1 Rr Rc hr hc y (h 0)
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | @unionTail m o' v r a _ _ _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph) Rr Rc (.node (.union (m + 1)) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
      intro Rr Rc hr hc y h
      simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies] at h
      exact IH.1 Rr Rc hr hc y (by
        simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies]
        exact fun p => h p.succ)
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | @down op a o' v hk _ _ _ =>
    intro ho w hw; subst o'
    cases op with
    | set => exact node_at hR (famTop_acc _) fun _ _ _ => rfl
    | list _ _ _ => exact node_at hR (famTop_acc _) fun _ _ _ => rfl
    | obj _ _ _ => exact node_at hR (famTop_acc _) fun _ _ _ => rfl
    | _ => exact nomatch hk
  | @wall op a o' v hk _ _ =>
    intro ho w hw; subst o'
    cases op with
    | held _ _ _ => exact node_at hR (famTop_acc _) fun _ _ _ => rfl
    | legacy _ => exact node_at hR (famTop_acc _) fun _ _ _ => rfl
    | _ => exact nomatch hk

end Sound

/-- **Soundness of containment**: where `below` answers `true`, each datum that the left meaning
    accepts at the orientation, the right meaning accepts too. -/
theorem below_sound {S : Syn} [Sem S] [LeafLe S.sig]
    {τ : (s : Bool) → TableAt S.sig s} {o : Orient} (laws : SLaws S o) {NL NR : Nat}
    {dL : Closed S.sig NL} {dR : Closed S.sig NR} {rL : Fin NL} {rR : Fin NR}
    (h : below dL rL dR rR = true) (v : Mean.V (B := S.sig)) :
    ((Closed.meaning τ dL rL).f o v).isSome = true →
      ((Closed.meaning τ dR rR).f o v).isSome = true := by
  intro hl
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  exact (post_soundS (cL := dL) (cR := dR) laws (vis_postW (rowSpecS dL.graph dR.graph))
    (eval_of_mng (Closed.toG τ dL) (.leaf rL) o v) rfl w hw).2 _
    (vis_root dL.graph dR.graph _ h)

end Calculus.Alg.Scoped
