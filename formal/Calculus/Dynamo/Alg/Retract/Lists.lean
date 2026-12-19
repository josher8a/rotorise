import Calculus.Alg.Retract.Primitives
import Calculus.Dynamo.Alg.Products

/-!
# The list on retracts at the DynamoDB carrier

`listRetract pre sp suf` is the positional list over a prefix, at most one spread, and a suffix,
each position a retract of `Attr`. A list of length `n` takes the row of retracts that the shape
assigns to `n`, and each position goes through its retract. The list is total, and monotone in
each position with no premise. It keeps the bijection where each position is a bijection.

`listRetract_square` is the square to `listCodec` with a prefix and a suffix: an equation of the
maps `f`, with no premise.
-/

namespace Calculus

open Alg

namespace listRetract

/-- The row that a shape assigns to `n` positions: the prefix, the spread as often as the middle
    needs, then the suffix. `none` is a length that the shape refuses. -/
def row {α : Type} (pre : List α) (sp : Option α) (suf : List α) (n : Nat) : Option (List α) :=
  if n < pre.length + suf.length then none
  else match sp with
    | none => if n = pre.length + suf.length then some (pre ++ suf) else none
    | some b => some (pre ++ List.replicate (n - (pre.length + suf.length)) b ++ suf)

/-- Each position passes its test, and the two lists have one length. -/
def zipAll (sel : Retract Attr → Attr → Bool) : List (Retract Attr) → List Attr → Bool
  | b :: bs, x :: xs => sel b x && zipAll sel bs xs
  | [], [] => true
  | _, _ => false

/-- Each position goes through its map. -/
def zipMap (sel : Retract Attr → Attr → Attr) : List (Retract Attr) → List Attr → List Attr
  | b :: bs, x :: xs => sel b x :: zipMap sel bs xs
  | _, _ => []

variable {sel : Retract Attr → Attr → Bool}

/-- A row that passes the test has the length of the list. -/
theorem zipAll_len : ∀ {bs : List (Retract Attr)} {xs : List Attr},
    zipAll sel bs xs = true → xs.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [zipAll, Bool.and_eq_true] at h
    simp only [List.length_cons, zipAll_len h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The map of a row keeps the length of the list. -/
theorem zipMap_len {g : Retract Attr → Attr → Attr} : ∀ {bs : List (Retract Attr)} {xs : List Attr},
    xs.length = bs.length → (zipMap g bs xs).length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [zipMap, List.length_cons] at h ⊢
    rw [zipMap_len (Nat.succ.inj h)]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The map of a row lands in the test `q` where each map lands in it. -/
theorem zipAll_map {p q : Retract Attr → Attr → Bool} {f : Retract Attr → Attr → Attr}
    (h : ∀ b v, p b v = true → q b (f b v) = true) :
    ∀ {bs : List (Retract Attr)} {xs : List Attr}, zipAll p bs xs = true →
      zipAll q bs (zipMap f bs xs) = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, hz => by
    simp only [zipAll, zipMap, Bool.and_eq_true] at hz ⊢
    exact ⟨h _ _ hz.1, zipAll_map h hz.2⟩
  | [], _ :: _, hz => by cases hz
  | _ :: _, [], hz => by cases hz

/-- The map `g` inverts the map `f` on a row where it inverts it at each retract of the row. -/
theorem zipMap_inv {p : Retract Attr → Attr → Bool} {f g : Retract Attr → Attr → Attr} :
    ∀ {bs : List (Retract Attr)} {xs : List Attr}, (∀ b ∈ bs, ∀ v, p b v = true → g b (f b v) = v) →
      zipAll p bs xs = true → zipMap g bs (zipMap f bs xs) = xs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, hz => by
    simp only [zipAll, zipMap, Bool.and_eq_true] at hz ⊢
    rw [h _ List.mem_cons_self _ hz.1,
      zipMap_inv (fun b hb => h b (List.mem_cons_of_mem _ hb)) hz.2]
  | [], _ :: _, _, hz => by cases hz
  | _ :: _, [], _, hz => by cases hz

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

/-- The domain of a shape at a list: the row exists at its length, and each position is in the
    domain of its retract. -/
def dom (pre : List (Retract Attr)) (sp : Option (Retract Attr)) (suf : List (Retract Attr))
    (sel : Retract Attr → Attr → Bool) : Attr → Bool
  | .l xs => match row pre sp suf xs.length with
    | some bs => zipAll sel bs xs
    | none => false
  | _ => false

/-- The map of a shape at a list: each position through the map of its retract. -/
def map (pre : List (Retract Attr)) (sp : Option (Retract Attr)) (suf : List (Retract Attr))
    (g : Retract Attr → Attr → Attr) : Attr → Attr
  | .l xs => match row pre sp suf xs.length with
    | some bs => .l (zipMap g bs xs)
    | none => .l xs
  | v => v

variable {pre suf : List (Retract Attr)} {sp : Option (Retract Attr)}

/-- The domain of the shape: a list whose row exists and passes the test. -/
theorem dom_iff {v : Attr} :
    dom pre sp suf sel v = true ↔
      ∃ xs bs, v = .l xs ∧ row pre sp suf xs.length = some bs ∧ zipAll sel bs xs = true := by
  constructor
  · intro h
    match v, h with
    | .l xs, h =>
      cases hr : row pre sp suf xs.length with
      | none => simp only [dom, hr] at h; cases h
      | some bs => exact ⟨xs, bs, rfl, hr, by simpa only [dom, hr] using h⟩
  · rintro ⟨xs, bs, rfl, hr, hz⟩
    simp only [dom, hr]; exact hz

/-- The map of the shape at a list whose row exists. -/
theorem map_eq {g : Retract Attr → Attr → Attr} {xs : List Attr} {bs : List (Retract Attr)}
    (hr : row pre sp suf xs.length = some bs) : map pre sp suf g (.l xs) = .l (zipMap g bs xs) := by
  simp only [map, hr]

/-- The map of the shape lands in the domain `q` where each map lands in it. -/
theorem dom_map {p q : Retract Attr → Attr → Bool} {f : Retract Attr → Attr → Attr}
    (h : ∀ b v, p b v = true → q b (f b v) = true) :
    ∀ v, dom pre sp suf p v = true → dom pre sp suf q (map pre sp suf f v) = true := by
  intro v hv
  obtain ⟨xs, bs, rfl, hr, hz⟩ := dom_iff.mp hv
  rw [map_eq hr]
  have hl : (zipMap f bs xs).length = xs.length := zipMap_len (zipAll_len hz)
  exact dom_iff.mpr ⟨_, bs, rfl, hl ▸ hr, zipAll_map h hz⟩

/-- The map `g` of the shape inverts the map `f` where each retract of the shape inverts it. -/
theorem map_inv {p : Retract Attr → Attr → Bool} {f g : Retract Attr → Attr → Attr}
    (h : ∀ b, (b ∈ pre ∨ sp = some b ∨ b ∈ suf) → ∀ v, p b v = true → g b (f b v) = v) :
    ∀ v, dom pre sp suf p v = true → map pre sp suf g (map pre sp suf f v) = v := by
  intro v hv
  obtain ⟨xs, bs, rfl, hr, hz⟩ := dom_iff.mp hv
  rw [map_eq hr]
  have hl : (zipMap f bs xs).length = xs.length := zipMap_len (zipAll_len hz)
  rw [map_eq (hl ▸ hr), zipMap_inv (fun b hb => h b (row_mem hr b hb)) hz]

end listRetract

open listRetract in
/-- **The positional list** of retracts: a prefix, at most one spread, and a suffix. -/
def listRetract (pre : List (Retract Attr)) (sp : Option (Retract Attr))
    (suf : List (Retract Attr)) : Retract Attr :=
  Retract.ofTotal (dom pre sp suf fun b => b.A) (dom pre sp suf fun b => b.B)
    (map pre sp suf fun b => b.et) (map pre sp suf fun b => b.pt)
    (dom_map fun _ _ h => Retract.et_B h) (dom_map fun _ _ h => Retract.pt_A h)
    (map_inv fun _ _ _ h => Retract.pt_et h)

namespace listRetract

/-- Two lists related position by position have one length. -/
theorem f2_len {R : Retract Attr → Retract Attr → Prop} {l l' : List (Retract Attr)}
    (h : List.Forall₂ R l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- The relation position by position holds on two appended lists. -/
theorem f2_append {R : Retract Attr → Retract Attr → Prop} {a a' b b' : List (Retract Attr)}
    (ha : List.Forall₂ R a a') (hb : List.Forall₂ R b b') : List.Forall₂ R (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The relation position by position holds on two replicated lists. -/
theorem f2_rep {R : Retract Attr → Retract Attr → Prop} {x y : Retract Attr} (h : R x y) :
    ∀ n, List.Forall₂ R (List.replicate n x) (List.replicate n y)
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons h (f2_rep h n)

variable {pre pre' suf suf' : List (Retract Attr)} {sp sp' : Option (Retract Attr)}

/-- The rows of two shapes related position by position are related position by position. -/
theorem row_rel (hp : List.Forall₂ Retract.Le pre pre') (hs : Option.Rel Retract.Le sp sp')
    (hf : List.Forall₂ Retract.Le suf suf') {n : Nat} {bs : List (Retract Attr)}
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
theorem zipAll_mono {p p' : Retract Attr → Attr → Bool}
    (hpp : ∀ b b', b.Le b' → ∀ v, p b v = true → p' b' v = true) {bs bs' : List (Retract Attr)}
    (hb : List.Forall₂ Retract.Le bs bs') :
    ∀ {xs : List Attr}, zipAll p bs xs = true → zipAll p' bs' xs = true := by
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
theorem zipMap_mono {p : Retract Attr → Attr → Bool} {f : Retract Attr → Attr → Attr}
    (hf : ∀ b b' v, b.Le b' → p b v = true → f b' v = f b v) {bs bs' : List (Retract Attr)}
    (hb : List.Forall₂ Retract.Le bs bs') :
    ∀ {xs : List Attr}, zipAll p bs xs = true → zipMap f bs' xs = zipMap f bs xs := by
  induction hb with
  | nil => intro xs _; cases xs <;> rfl
  | cons h _ ih =>
    intro xs hz
    cases xs with
    | nil => cases hz
    | cons x xs =>
      simp only [zipAll, Bool.and_eq_true] at hz
      simp only [zipMap, hf _ _ x h hz.1, ih hz.2]

end listRetract

open listRetract

/-- **The list is monotone** in each position, with no premise. -/
theorem listRetract_mono {pre pre' suf suf' : List (Retract Attr)} {sp sp' : Option (Retract Attr)}
    (hp : List.Forall₂ Retract.Le pre pre') (hs : Option.Rel Retract.Le sp sp')
    (hf : List.Forall₂ Retract.Le suf suf') :
    (listRetract pre sp suf).Le (listRetract pre' sp' suf') := by
  have hdom : ∀ (sel : Retract Attr → Attr → Bool),
      (∀ b b', b.Le b' → ∀ v, sel b v = true → sel b' v = true) →
      ∀ v, dom pre sp suf sel v = true → dom pre' sp' suf' sel v = true := by
    intro sel hsel v hv
    obtain ⟨xs, bs, rfl, hr, hz⟩ := dom_iff.mp hv
    obtain ⟨bs', hr', hb⟩ := row_rel hp hs hf hr
    exact dom_iff.mpr ⟨xs, bs', rfl, hr', zipAll_mono hsel hb hz⟩
  have hmap : ∀ (sel : Retract Attr → Attr → Bool) (g : Retract Attr → Attr → Attr),
      (∀ b b' v, b.Le b' → sel b v = true → g b' v = g b v) →
      ∀ v, dom pre sp suf sel v = true → map pre' sp' suf' g v = map pre sp suf g v := by
    intro sel g hg v hv
    obtain ⟨xs, bs, rfl, hr, hz⟩ := dom_iff.mp hv
    obtain ⟨bs', hr', hb⟩ := row_rel hp hs hf hr
    rw [map_eq hr, map_eq hr', zipMap_mono hg hb hz]
  exact Retract.le_ofTotal (hdom _ fun _ _ h v hv => h.A v hv)
    (hmap _ _ fun _ _ v h hv => h.e v hv) (hdom _ fun _ _ h v hv => h.B v hv)
    (hmap _ _ fun _ _ v h hv => h.p v hv)

/-- **The list keeps the bijection**: each position is a bijection. -/
theorem listRetract_bij {pre suf : List (Retract Attr)} {sp : Option (Retract Attr)}
    (h : ∀ b, (b ∈ pre ∨ sp = some b ∨ b ∈ suf) → b.Bij) : (listRetract pre sp suf).Bij :=
  Retract.bij_ofTotal.mpr (map_inv fun b hb v hv => h b hb v hv)

/-! ## The square to `listCodec` -/

namespace listRetract

/-- The row of `slots`, as one closed form. -/
theorem slots_eq {V M : Type} : ∀ (pre : List (Alg.Codec V M)) (sp : Option (Alg.Codec V M))
    (k : Nat), slots pre sp k = if k < pre.length then none else match sp with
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

/-- **The row of `listCodec` is the row of the retracts**, through the encoding. -/
theorem slotsL_codec (pre suf : List (Retract Attr)) (sp : Option (Retract Attr)) (n : Nat) :
    slotsL (pre.map (Retract.codec (M := Member))) (sp.map Retract.codec) (suf.map Retract.codec) n =
      (row pre sp suf n).map (List.map Retract.codec) := by
  rw [← row_map]
  unfold slotsL row
  simp only [List.length_map]
  rw [slots_eq]
  simp only [List.length_map]
  rcases Nat.lt_or_ge n suf.length with h1 | h1
  · rw [if_pos h1, if_pos (show n < pre.length + suf.length by omega)]
  · rw [if_neg (show ¬ n < suf.length by omega)]
    rcases Nat.lt_or_ge (n - suf.length) pre.length with h2 | h2
    · rw [if_pos h2, if_pos (show n < pre.length + suf.length by omega)]; rfl
    · rw [if_neg (show ¬ n - suf.length < pre.length by omega),
        if_neg (show ¬ n < pre.length + suf.length by omega)]
      cases sp with
      | none =>
        simp only [Option.map_none]
        rcases Nat.lt_or_ge pre.length (n - suf.length) with h3 | h3
        · rw [if_neg (show ¬ n - suf.length = pre.length by omega),
            if_neg (show ¬ n = pre.length + suf.length by omega)]; rfl
        · rw [if_pos (show n - suf.length = pre.length by omega),
            if_pos (show n = pre.length + suf.length by omega)]; rfl
      | some b =>
        simp only [Option.map_some, List.append_assoc]
        rw [show n - suf.length - pre.length = n - (pre.length + suf.length) by omega]

/-- The traversal of the encodings of a row is the test and the map of the row. -/
theorem trav_zip (o : Orient) (sel : Retract Attr → Attr → Bool) (g : Retract Attr → Attr → Attr)
    (hF : ∀ b v, (b.codec (M := Member)).f o v = if sel b v = true then some (g b v) else none) :
    ∀ (bs : List (Retract Attr)) (xs : List Attr), xs.length = bs.length →
      traverse (fun cv : Codec × Attr => cv.1.f o cv.2) ((bs.map Retract.codec).zip xs) =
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

/-- The domain of the list at a list of positions, through the row of its length. -/
theorem dom_row {sel : Retract Attr → Attr → Bool} {pre suf : List (Retract Attr)}
    {sp : Option (Retract Attr)} {xs : List Attr} {bs : List (Retract Attr)}
    (hr : row pre sp suf xs.length = some bs) : dom pre sp suf sel (.l xs) = zipAll sel bs xs := by
  simp only [dom, hr]

/-- The domain of the shape is empty at a length that the shape refuses. -/
theorem dom_none {sel : Retract Attr → Attr → Bool} {pre suf : List (Retract Attr)}
    {sp : Option (Retract Attr)} {xs : List Attr} (hr : row pre sp suf xs.length = none) :
    dom pre sp suf sel (.l xs) = false := by
  simp only [dom, hr]

/-- The encoding of the list at an orientation, from a test and a map of each position. The map
    `G` of the list is the map of the shape on the domain. -/
theorem codec_f (o : Orient) (sel : Retract Attr → Attr → Bool) (g : Retract Attr → Attr → Attr)
    (hF : ∀ b v, (b.codec (M := Member)).f o v = if sel b v = true then some (g b v) else none)
    (pre suf : List (Retract Attr)) (sp : Option (Retract Attr)) (G : Attr → Attr)
    (hG : ∀ v, dom pre sp suf sel v = true → G v = map pre sp suf g v)
    (hL : ∀ v, ((listRetract pre sp suf).codec (M := Member)).f o v =
      if dom pre sp suf sel v = true then some (G v) else none) (x : Attr) :
    ((listRetract pre sp suf).codec (M := Member)).f o x =
      (listCodec (pre.map Retract.codec) (sp.map Retract.codec) (suf.map Retract.codec)).f o x := by
  rw [hL]
  cases x with
  | l xs =>
    show _ = ((alignL (pre.map Retract.codec) (sp.map Retract.codec) (suf.map Retract.codec) xs).bind
      (traverse fun cv => cv.1.f o cv.2)).map Attr.l
    unfold alignL; rw [slotsL_codec]
    cases hr : row pre sp suf xs.length with
    | none => rw [dom_none hr]; rfl
    | some bs =>
      simp only [Option.map_some, Option.bind_some]
      rw [trav_zip o sel g hF bs xs (row_len hr).symm]
      rcases Bool.eq_false_or_eq_true (zipAll sel bs xs) with h | h
      · rw [hG _ (by rw [dom_row hr]; exact h), dom_row hr, if_pos h, if_pos h, map_eq hr]; rfl
      · rw [dom_row hr, h]; rfl
  | _ => rfl

end listRetract

/-- **The square of the list**: `listCodec` with a prefix, a spread and a suffix, at each
    orientation, with no premise. -/
theorem listRetract_square (pre suf : List (Retract Attr)) (sp : Option (Retract Attr)) :
    ((listRetract pre sp suf).codec (M := Member)).f =
      (listCodec (pre.map Retract.codec) (sp.map Retract.codec) (suf.map Retract.codec)).f := by
  funext o x
  cases o using Orient.both
  · exact codec_f Orient.host (fun b => b.A) (fun b => b.et) (fun _ _ => rfl) pre suf sp
      (listRetract pre sp suf).et (fun _ h => Retract.ofTotal_et h) (fun _ => rfl) x
  · exact codec_f Orient.dual (fun b => b.B) (fun b => b.pt) (fun _ _ => rfl) pre suf sp
      (listRetract pre sp suf).pt (fun _ h => Retract.ofTotal_pt h) (fun _ => rfl) x

end Calculus
