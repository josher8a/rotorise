import Calculus.Alg.Retract.Squares

/-!
# The list on retracts, over any carrier

`Retract.listLift pre sp suf` is the positional list over a prefix, at most one spread, and a
suffix, each position a retract of `V`: a retract of `List V`. A list of length `n` takes the row of
retracts that the shape assigns to `n`, and each position goes through its retract. The lift is
total, and monotone in each position with no premise. It keeps the bijection where each position is
a bijection. A list of a universe is the pull of the lift along the prism of the list summand.

* `Retract.pullList_square`: the pull of the lift along a list summand `sL` is `listCodec sL` over
  the encodings of the children, at the maps, with no premise.
* `Retract.pullList_eq`: stamped with the member of the summand, the encoding of the pull is
  `listCodec sL` over the encodings, on all fields.
* `Retract.listCodec_T`: the held set of `listCodec` reads the held sets of the children and the
  prism only (`Retract.pullT` of `Retract.listT`). At the encodings of the children it is the write
  domain of the lift (`Retract.listT_enc`).
-/

namespace Calculus.Alg

variable {V : Type}

namespace Retract

namespace listLift

/-- The row that a shape assigns to `n` positions: the prefix, the spread as often as the middle
    needs, then the suffix. `none` is a length that the shape refuses. -/
def row {α : Type} (pre : List α) (sp : Option α) (suf : List α) (n : Nat) : Option (List α) :=
  if n < pre.length + suf.length then none
  else match sp with
    | none => if n = pre.length + suf.length then some (pre ++ suf) else none
    | some b => some (pre ++ List.replicate (n - (pre.length + suf.length)) b ++ suf)

/-- A row that the shape assigns to `n` has `n` positions. -/
theorem row_len {α : Type} {pre : List α} {sp : Option α} {suf : List α} {n : Nat} {bs : List α}
    (h : row pre sp suf n = some bs) : bs.length = n := by
  unfold row at h
  split at h
  · cases h
  · rename_i hn
    cases sp with
    | none =>
      dsimp only at h
      split at h
      · rename_i he; cases h; simp only [List.length_append]; omega
      · cases h
    | some b =>
      dsimp only at h; cases h
      simp only [List.length_append, List.length_replicate]; omega

/-- Each retract of a row is in the prefix, is the spread, or is in the suffix. -/
theorem row_mem {α : Type} {pre suf : List α} {sp : Option α} {n : Nat} {fs : List α}
    (h : row pre sp suf n = some fs) : ∀ f ∈ fs, f ∈ pre ∨ sp = some f ∨ f ∈ suf := by
  intro f hf
  unfold row at h
  split at h
  · cases h
  · cases sp with
    | none =>
      dsimp only at h; split at h
      · cases h; rcases List.mem_append.mp hf with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · cases h
    | some b =>
      dsimp only at h; cases h
      rcases List.mem_append.mp hf with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inl (by rw [(List.mem_replicate.mp h'').2]))
      · exact Or.inr (Or.inr h')

/-- The row of the images is the image of the row. -/
theorem row_map {α β : Type} (h : α → β) (pre suf : List α) (sp : Option α) (n : Nat) :
    row (pre.map h) (sp.map h) (suf.map h) n = (row pre sp suf n).map (List.map h) := by
  unfold row
  simp only [List.length_map]
  split
  · rfl
  · cases sp with
    | none => simp only [Option.map_none]; split <;> simp
    | some b => simp [List.map_replicate]

/-- Each position passes its test, and the two lists have one length. -/
def zipAll (sel : Retract V → V → Bool) : List (Retract V) → List V → Bool
  | b :: bs, x :: xs => sel b x && zipAll sel bs xs
  | [], [] => true
  | _, _ => false

/-- Each position goes through its map. -/
def zipMap (sel : Retract V → V → V) : List (Retract V) → List V → List V
  | b :: bs, x :: xs => sel b x :: zipMap sel bs xs
  | _, _ => []

/-- A row that passes the test has the length of the list. -/
theorem zipAll_len {sel : Retract V → V → Bool} : ∀ {bs : List (Retract V)} {xs : List V},
    zipAll sel bs xs = true → xs.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [zipAll, Bool.and_eq_true] at h
    simp only [List.length_cons, zipAll_len h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The map of a row keeps the length of the list. -/
theorem zipMap_len {g : Retract V → V → V} : ∀ {bs : List (Retract V)} {xs : List V},
    xs.length = bs.length → (zipMap g bs xs).length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [zipMap, List.length_cons] at h ⊢
    rw [zipMap_len (Nat.succ.inj h)]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The map of a row lands in the test `q` where each map lands in it. -/
theorem zipAll_map {p q : Retract V → V → Bool} {f : Retract V → V → V}
    (h : ∀ b v, p b v = true → q b (f b v) = true) :
    ∀ {bs : List (Retract V)} {xs : List V}, zipAll p bs xs = true →
      zipAll q bs (zipMap f bs xs) = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, hz => by
    simp only [zipAll, zipMap, Bool.and_eq_true] at hz ⊢
    exact ⟨h _ _ hz.1, zipAll_map h hz.2⟩
  | [], _ :: _, hz => by cases hz
  | _ :: _, [], hz => by cases hz

/-- The map `g` inverts the map `f` on a row where it inverts it at each retract of the row. -/
theorem zipMap_inv {p : Retract V → V → Bool} {f g : Retract V → V → V} :
    ∀ {bs : List (Retract V)} {xs : List V}, (∀ b ∈ bs, ∀ v, p b v = true → g b (f b v) = v) →
      zipAll p bs xs = true → zipMap g bs (zipMap f bs xs) = xs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, hz => by
    simp only [zipAll, zipMap, Bool.and_eq_true] at hz ⊢
    rw [h _ List.mem_cons_self _ hz.1,
      zipMap_inv (fun b hb => h b (List.mem_cons_of_mem _ hb)) hz.2]
  | [], _ :: _, _, hz => by cases hz
  | _ :: _, [], _, hz => by cases hz

variable {pre suf : List (Retract V)} {sp : Option (Retract V)}

/-- The domain of a shape at a list: the row exists at its length, and each position is in the
    domain of its retract. -/
def dom (pre : List (Retract V)) (sp : Option (Retract V)) (suf : List (Retract V))
    (sel : Retract V → V → Bool) (xs : List V) : Bool :=
  match row pre sp suf xs.length with
  | some bs => zipAll sel bs xs
  | none => false

/-- The map of a shape at a list: each position through the map of its retract. -/
def map (pre : List (Retract V)) (sp : Option (Retract V)) (suf : List (Retract V))
    (g : Retract V → V → V) (xs : List V) : List V :=
  match row pre sp suf xs.length with
  | some bs => zipMap g bs xs
  | none => xs

/-- The domain of the shape at a list, through the row of its length. -/
theorem dom_row {sel : Retract V → V → Bool} {xs : List V} {bs : List (Retract V)}
    (hr : row pre sp suf xs.length = some bs) : dom pre sp suf sel xs = zipAll sel bs xs := by
  simp only [dom, hr]

/-- The domain of the shape is empty at a length that the shape refuses. -/
theorem dom_none {sel : Retract V → V → Bool} {xs : List V}
    (hr : row pre sp suf xs.length = none) : dom pre sp suf sel xs = false := by
  simp only [dom, hr]

/-- The map of the shape at a list whose row exists. -/
theorem map_eq {g : Retract V → V → V} {xs : List V} {bs : List (Retract V)}
    (hr : row pre sp suf xs.length = some bs) : map pre sp suf g xs = zipMap g bs xs := by
  simp only [map, hr]

/-- The domain of the shape: a list whose row exists and passes the test. -/
theorem dom_iff {sel : Retract V → V → Bool} {xs : List V} :
    dom pre sp suf sel xs = true ↔
      ∃ bs, row pre sp suf xs.length = some bs ∧ zipAll sel bs xs = true := by
  cases hr : row pre sp suf xs.length with
  | none => rw [dom_none hr]; exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some bs =>
    rw [dom_row hr]
    exact ⟨fun h => ⟨bs, rfl, h⟩, fun ⟨_, h, hz⟩ => by cases h; exact hz⟩

/-- The map of the shape lands in the domain `q` where each map lands in it. -/
theorem dom_map {p q : Retract V → V → Bool} {f : Retract V → V → V}
    (h : ∀ b v, p b v = true → q b (f b v) = true) :
    ∀ xs, dom pre sp suf p xs = true → dom pre sp suf q (map pre sp suf f xs) = true := by
  intro xs hv
  obtain ⟨bs, hr, hz⟩ := dom_iff.mp hv
  rw [map_eq hr]
  have hl : (zipMap f bs xs).length = xs.length := zipMap_len (zipAll_len hz)
  exact dom_iff.mpr ⟨bs, hl ▸ hr, zipAll_map h hz⟩

/-- The map `g` of the shape inverts the map `f` where each retract of the shape inverts it. -/
theorem map_inv {p : Retract V → V → Bool} {f g : Retract V → V → V}
    (h : ∀ b, (b ∈ pre ∨ sp = some b ∨ b ∈ suf) → ∀ v, p b v = true → g b (f b v) = v) :
    ∀ xs, dom pre sp suf p xs = true → map pre sp suf g (map pre sp suf f xs) = xs := by
  intro xs hv
  obtain ⟨bs, hr, hz⟩ := dom_iff.mp hv
  rw [map_eq hr]
  have hl : (zipMap f bs xs).length = xs.length := zipMap_len (zipAll_len hz)
  rw [map_eq (hl ▸ hr), zipMap_inv (fun b hb => h b (row_mem hr b hb)) hz]

end listLift

open listLift in
/-- **The positional list** of retracts: a prefix, at most one spread, and a suffix. A retract of
    `List V`. -/
def listLift (pre : List (Retract V)) (sp : Option (Retract V)) (suf : List (Retract V)) :
    Retract (List V) :=
  ofTotal (dom pre sp suf fun b => b.A) (dom pre sp suf fun b => b.B)
    (map pre sp suf fun b => b.et) (map pre sp suf fun b => b.pt)
    (dom_map fun _ _ h => et_B h) (dom_map fun _ _ h => pt_A h)
    (map_inv fun _ _ _ h => pt_et h)

namespace listLift

variable {pre suf : List (Retract V)} {sp : Option (Retract V)}

/-- Two lists related position by position have one length. -/
theorem f2_len {R : Retract V → Retract V → Prop} {l l' : List (Retract V)}
    (h : List.Forall₂ R l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- The relation position by position holds on two appended lists. -/
theorem f2_append {R : Retract V → Retract V → Prop} {a a' b b' : List (Retract V)}
    (ha : List.Forall₂ R a a') (hb : List.Forall₂ R b b') : List.Forall₂ R (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The relation position by position holds on two replicated lists. -/
theorem f2_rep {R : Retract V → Retract V → Prop} {x y : Retract V} (h : R x y) :
    ∀ n, List.Forall₂ R (List.replicate n x) (List.replicate n y)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (f2_rep h n)

/-- The rows of two shapes related position by position are related position by position. -/
theorem row_rel {pre' suf' : List (Retract V)} {sp' : Option (Retract V)}
    (hp : List.Forall₂ Retract.Le pre pre') (hs : Option.Rel Retract.Le sp sp')
    (hf : List.Forall₂ Retract.Le suf suf') {n : Nat} {bs : List (Retract V)}
    (h : row pre sp suf n = some bs) :
    ∃ bs', row pre' sp' suf' n = some bs' ∧ List.Forall₂ Retract.Le bs bs' := by
  have lp := f2_len hp
  have lf := f2_len hf
  unfold row at h ⊢
  rw [← lp, ← lf]
  split at h
  · cases h
  · rename_i hn
    rw [if_neg hn]
    cases hs with
    | none =>
      dsimp only at h ⊢
      split at h
      · rename_i he; cases h; rw [if_pos he]; exact ⟨_, rfl, f2_append hp hf⟩
      · cases h
    | some hb =>
      dsimp only at h ⊢; cases h
      exact ⟨_, rfl, f2_append (f2_append hp (f2_rep hb _)) hf⟩

/-- The test of a row is monotone in the retracts of the row. -/
theorem zipAll_mono {p p' : Retract V → V → Bool}
    (hpp : ∀ b b', b.Le b' → ∀ v, p b v = true → p' b' v = true) {bs bs' : List (Retract V)}
    (hb : List.Forall₂ Retract.Le bs bs') :
    ∀ {xs : List V}, zipAll p bs xs = true → zipAll p' bs' xs = true := by
  induction hb with
  | nil => intro xs hz; cases xs with
    | nil => rfl
    | cons _ _ => cases hz
  | cons h _ ih =>
    intro xs hz
    cases xs with
    | nil => cases hz
    | cons x xs =>
      simp only [zipAll, Bool.and_eq_true] at hz ⊢
      exact ⟨hpp _ _ h _ hz.1, ih hz.2⟩

/-- The map of a row is monotone in the retracts of the row, on the domain of the smaller row. -/
theorem zipMap_mono {p : Retract V → V → Bool} {f : Retract V → V → V}
    (hf : ∀ b b' v, b.Le b' → p b v = true → f b' v = f b v) {bs bs' : List (Retract V)}
    (hb : List.Forall₂ Retract.Le bs bs') :
    ∀ {xs : List V}, zipAll p bs xs = true → zipMap f bs' xs = zipMap f bs xs := by
  induction hb with
  | nil => intro xs _; cases xs <;> rfl
  | cons h _ ih =>
    intro xs hz
    cases xs with
    | nil => cases hz
    | cons x xs =>
      simp only [zipAll, Bool.and_eq_true] at hz
      simp only [zipMap, hf _ _ x h hz.1, ih hz.2]

end listLift

open listLift

/-- **The list is monotone** in each position, with no premise. -/
theorem listLift_mono {pre pre' suf suf' : List (Retract V)} {sp sp' : Option (Retract V)}
    (hp : List.Forall₂ Retract.Le pre pre') (hs : Option.Rel Retract.Le sp sp')
    (hf : List.Forall₂ Retract.Le suf suf') :
    (listLift pre sp suf).Le (listLift pre' sp' suf') := by
  have hdom : ∀ (sel : Retract V → V → Bool),
      (∀ b b', b.Le b' → ∀ v, sel b v = true → sel b' v = true) →
      ∀ xs, dom pre sp suf sel xs = true → dom pre' sp' suf' sel xs = true := by
    intro sel hsel xs hv
    obtain ⟨bs, hr, hz⟩ := dom_iff.mp hv
    obtain ⟨bs', hr', hb⟩ := row_rel hp hs hf hr
    exact dom_iff.mpr ⟨bs', hr', zipAll_mono hsel hb hz⟩
  have hmap : ∀ (sel : Retract V → V → Bool) (g : Retract V → V → V),
      (∀ b b' v, b.Le b' → sel b v = true → g b' v = g b v) →
      ∀ xs, dom pre sp suf sel xs = true → map pre' sp' suf' g xs = map pre sp suf g xs := by
    intro sel g hg xs hv
    obtain ⟨bs, hr, hz⟩ := dom_iff.mp hv
    obtain ⟨bs', hr', hb⟩ := row_rel hp hs hf hr
    rw [map_eq hr, map_eq hr', zipMap_mono hg hb hz]
  exact le_ofTotal (hdom _ fun _ _ h v hv => h.A v hv)
    (hmap _ _ fun _ _ v h hv => h.e v hv) (hdom _ fun _ _ h v hv => h.B v hv)
    (hmap _ _ fun _ _ v h hv => h.p v hv)

/-- **The list keeps the bijection**: each position is a bijection. -/
theorem listLift_bij {pre suf : List (Retract V)} {sp : Option (Retract V)}
    (h : ∀ b, (b ∈ pre ∨ sp = some b ∨ b ∈ suf) → b.Bij) : (listLift pre sp suf).Bij :=
  bij_ofTotal.mpr (map_inv fun b hb v hv => h b hb v hv)

/-! ## The square to `listCodec` -/

namespace listLift

variable {M : Type}

/-- The row of `slots`, as one closed form. -/
theorem slots_eq : ∀ (pre : List (Codec V M)) (sp : Option (Codec V M)) (k : Nat),
    slots pre sp k = if k < pre.length then none else match sp with
      | none => if k = pre.length then some pre else none
      | some c => some (pre ++ List.replicate (k - pre.length) c)
  | [], none, 0 => rfl
  | [], some c, 0 => rfl
  | [], none, _ + 1 => rfl
  | [], some c, k + 1 => by
    show (slots [] (some c) k).map (c :: ·) = _
    rw [slots_eq [] (some c) k]; simp [List.replicate_succ]
  | _ :: _, _, 0 => by simp [slots]
  | c :: cs, sp, k + 1 => by
    show (slots cs sp k).map (c :: ·) = _
    rw [slots_eq cs sp k]
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
      Nat.add_sub_add_right]
    split
    · rfl
    · cases sp with
      | none => simp only; split <;> rfl
      | some d => rfl

/-- **The row of `slotsL` is the row of the shape.** -/
theorem slotsL_row (pre suf : List (Codec V M)) (sp : Option (Codec V M)) (n : Nat) :
    slotsL pre sp suf n = row pre sp suf n := by
  unfold slotsL row
  rw [slots_eq]
  rcases Nat.lt_or_ge n suf.length with h1 | h1
  · rw [if_pos h1, if_pos (show n < pre.length + suf.length by omega)]
  · rw [if_neg (show ¬ n < suf.length by omega)]
    rcases Nat.lt_or_ge (n - suf.length) pre.length with h2 | h2
    · rw [if_pos h2, if_pos (show n < pre.length + suf.length by omega)]; rfl
    · rw [if_neg (show ¬ n - suf.length < pre.length by omega),
        if_neg (show ¬ n < pre.length + suf.length by omega)]
      cases sp with
      | none =>
        rcases Nat.lt_or_ge pre.length (n - suf.length) with h3 | h3
        · rw [if_neg (show ¬ n - suf.length = pre.length by omega),
            if_neg (show ¬ n = pre.length + suf.length by omega)]; rfl
        · rw [if_pos (show n - suf.length = pre.length by omega),
            if_pos (show n = pre.length + suf.length by omega)]; rfl
      | some b =>
        simp only [Option.map_some, List.append_assoc]
        rw [show n - suf.length - pre.length = n - (pre.length + suf.length) by omega]

/-- The traversal of the encodings of a row is the test and the map of the row. -/
theorem trav_zip (o : Orient) (sel : Retract V → V → Bool) (g : Retract V → V → V)
    (hF : ∀ b v, (b.codec (M := M)).f o v = if sel b v = true then some (g b v) else none) :
    ∀ (bs : List (Retract V)) (xs : List V), xs.length = bs.length →
      traverse (fun cv : Codec V M × V => cv.1.f o cv.2) ((bs.map Retract.codec).zip xs) =
        if zipAll sel bs xs = true then some (zipMap g bs xs) else none
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: bs, x :: xs, h => by
    rw [List.map_cons, List.zip_cons_cons, traverse_cons, hF,
      trav_zip o sel g hF bs xs (Nat.succ.inj h)]
    rcases Bool.eq_false_or_eq_true (sel b x) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (zipAll sel bs xs) with h2 | h2 <;>
      simp [zipAll, zipMap, h1, h2]

variable {pre suf : List (Retract V)} {sp : Option (Retract V)}

/-- The encoding of the list at an orientation, from a test and a map of each position. The map
    `G` of the list is the map of the shape on the domain. -/
theorem codec_f (o : Orient) (sel : Retract V → V → Bool) (g : Retract V → V → V)
    (hF : ∀ b v, (b.codec (M := M)).f o v = if sel b v = true then some (g b v) else none)
    (G : List V → List V) (hG : ∀ xs, dom pre sp suf sel xs = true → G xs = map pre sp suf g xs)
    (hL : ∀ xs, ((listLift pre sp suf).codec (M := M)).f o xs =
      if dom pre sp suf sel xs = true then some (G xs) else none) (xs : List V) :
    ((listLift pre sp suf).codec (M := M)).f o xs =
      (alignL (pre.map (Retract.codec (M := M))) (sp.map Retract.codec) (suf.map Retract.codec)
        xs).bind (traverse fun cv => cv.1.f o cv.2) := by
  rw [hL]
  unfold alignL; rw [slotsL_row, row_map]
  cases hr : row pre sp suf xs.length with
  | none => rw [dom_none hr]; rfl
  | some bs =>
    simp only [Option.map_some, Option.bind_some]
    rw [trav_zip o sel g hF bs xs (row_len hr).symm]
    rcases Bool.eq_false_or_eq_true (zipAll sel bs xs) with h | h
    · rw [hG _ (by rw [dom_row hr]; exact h), dom_row hr, if_pos h, if_pos h, map_eq hr]
    · rw [dom_row hr, h]; rfl

end listLift

variable {M : Type}

/-- **The square of the list lift**: its encoding is the payload map of `listCodec` over the
    encodings, at each orientation, with no premise. -/
theorem listLift_f (pre suf : List (Retract V)) (sp : Option (Retract V)) (o : Orient)
    (xs : List V) :
    ((listLift pre sp suf).codec (M := M)).f o xs =
      (alignL (pre.map (Retract.codec (M := M))) (sp.map Retract.codec) (suf.map Retract.codec)
        xs).bind (traverse fun cv => cv.1.f o cv.2) := by
  cases o using Orient.both
  · exact codec_f Orient.host (fun b => b.A) (fun b => b.et) (fun _ _ => rfl)
      (listLift pre sp suf).et (fun _ h => ofTotal_et h) (fun _ => rfl) xs
  · exact codec_f Orient.dual (fun b => b.B) (fun b => b.pt) (fun _ _ => rfl)
      (listLift pre sp suf).pt (fun _ h => ofTotal_pt h) (fun _ => rfl) xs

/-- **The square of the list**: the pull of the list lift along a list summand is `listCodec sL`
    over the encodings, at the maps, with no premise. -/
theorem pullList_square {member : V → M} (sL : Summand (List V) V M member)
    (pre suf : List (Retract V)) (sp : Option (Retract V)) :
    ((pull sL.p.piso (listLift pre sp suf)).codec (M := M)).f =
      (listCodec sL (pre.map (Retract.codec (M := M))) (sp.map Retract.codec)
        (suf.map Retract.codec)).f := by
  funext o v
  rw [pull_prism_f]
  show _ = ((sL.p.out v).bind fun vs => (alignL _ _ _ vs).bind _).map sL.p.into
  congr 1
  congr 1
  funext xs
  exact listLift_f pre suf sp o xs

/-! ## The held set as an interpreter -/

/-- Each position holds its condition, and the two lists have one length. -/
def zipT : List (V → Prop) → List V → Prop
  | t :: ts, x :: xs => t x ∧ zipT ts xs
  | [], [] => True
  | _, _ => False

/-- **The held set of the list shape**, read from the held sets of the children. -/
def listT (preT : List (V → Prop)) (spT : Option (V → Prop)) (sufT : List (V → Prop))
    (xs : List V) : Prop :=
  ∃ ts, row preT spT sufT xs.length = some ts ∧ zipT ts xs

/-- **The held set of a pull along a prism**, from the held set of the content. -/
def pullT {W : Type} (p : Ctor W V) (TL : W → Prop) (v : V) : Prop := ∃ x, v = p.into x ∧ TL x

namespace listLift

/-- Each pair of a zip holds its codec's held set, exactly where the held sets hold position by
    position. -/
theorem zip_T_iff : ∀ (ds : List (Codec V M)) (xs : List V), xs.length = ds.length →
    ((∀ q ∈ ds.zip xs, q.1.T q.2) ↔ zipT (ds.map Codec.T) xs)
  | [], [], _ => ⟨fun _ => trivial, fun _ _ hq => (nomatch hq)⟩
  | d :: ds, x :: xs, h => by
    simp only [List.zip_cons_cons, List.forall_mem_cons, List.map_cons, zipT]
    rw [zip_T_iff ds xs (Nat.succ.inj h)]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- At the encodings, the held sets position by position are the test of the write domains. -/
theorem zipT_enc : ∀ (bs : List (Retract V)) (xs : List V),
    zipT (bs.map fun r v => r.A v = true) xs ↔ zipAll (fun b => b.A) bs xs = true
  | [], [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | b :: bs, x :: xs => by
    simp only [List.map_cons, zipT, zipAll, Bool.and_eq_true]
    rw [zipT_enc bs xs]
  | [], _ :: _ => ⟨fun h => h.elim, fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => h.elim, fun h => (nomatch h)⟩

end listLift

/-- **The held set of `listCodec` is the interpreter of the pull**, for any children: it reads the
    held sets of the children and the prism, and nothing else. -/
theorem listCodec_T {member : V → M} (sL : Summand (List V) V M member)
    (pre suf : List (Codec V M)) (sp : Option (Codec V M)) :
    (listCodec sL pre sp suf).T =
      pullT sL.p (listT (pre.map Codec.T) (sp.map Codec.T) (suf.map Codec.T)) := by
  funext v
  refine propext (exists_congr fun x => and_congr Iff.rfl ?_)
  unfold listT
  rw [row_map]
  show (∃ ps, (slotsL pre sp suf x.length).map (·.zip x) = some ps ∧ ∀ q ∈ ps, q.1.T q.2) ↔ _
  rw [slotsL_row]
  cases hr : row pre sp suf x.length with
  | none => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some ds =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    exact zip_T_iff ds x (row_len hr).symm

/-- At children in the form of an encoding, the held set of the list shape is the write domain of
    the list lift. -/
theorem listT_enc (pre suf : List (Retract V)) (sp : Option (Retract V)) (xs : List V) :
    listT (pre.map fun r v => r.A v = true) (sp.map fun r v => r.A v = true)
      (suf.map fun r v => r.A v = true) xs ↔ (listLift pre sp suf).A xs = true := by
  unfold listT
  rw [row_map]
  show _ ↔ dom pre sp suf (fun b => b.A) xs = true
  cases hr : row pre sp suf xs.length with
  | none => rw [dom_none hr]; exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun h => (nomatch h)⟩
  | some bs =>
    rw [dom_row hr]
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    exact zipT_enc bs xs

/-- **The whole equality of the list.** Stamped with the member of the summand, the encoding of
    the pull of the list lift is `listCodec sL` over the encodings of the children, on all
    fields. -/
theorem pullList_eq {member : V → M} (sL : Summand (List V) V M member)
    (pre suf : List (Retract V)) (sp : Option (Retract V)) :
    stamped (some sL.μ) (pull sL.p.piso (listLift pre sp suf)) =
      listCodec sL (pre.map (Retract.codec (M := M))) (sp.map Retract.codec)
        (suf.map Retract.codec) := by
  have hf := pullList_square sL pre suf sp
  refine Codec.ext ?_ rfl (congrFun hf Orient.host) (congrFun hf Orient.dual)
  rw [listCodec_T]
  funext v
  refine propext ((pull_prism_A sL.p _ v).trans (exists_congr fun x => and_congr Iff.rfl ?_))
  simp only [List.map_map, Option.map_map]
  exact (listT_enc pre suf sp x).symm

end Retract

end Calculus.Alg
