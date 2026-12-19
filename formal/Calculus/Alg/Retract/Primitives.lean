import Calculus.Alg.Retract.Basic
import Calculus.Alg.Converse

/-!
# The primitives on retracts, each total and monotone

Each primitive takes retracts to a retract with no premise, so a scope of primitives is an operator
on retracts. A condition of a former of `Codec` is the premise of the square between the two, not of
the primitive. The join is the one exception: it takes the read agreement of its two arms.

* `Retract.restrict` restricts the write domain to a predicate on the values, and
  `Retract.corestrict` restricts the read domain to a predicate on the attributes. Each cuts the
  other domain to what the retraction needs.
* `Retract.comp c a` writes through `a`, then through `c`, as `Codec.comp` does. Its read domain is
  cut to the reads whose value `a` writes back. `Retract.ofPair r w` is the adapter pair `w`, cut to
  the values whose entry `r` writes and whose pair cancels.
* A reader is a partial map with no law. `Retract.extendRead r rd` reads with `r` first, then with
  `rd` where `rd` answers a value of the write domain.
* `Retract.join` answers with the first arm that answers. The read agreement is the existence of
  the join; the write agreement is its monotonicity and its bijection.
* `Retract.pull j lb` reads a retract `lb` of `W` through a partial isomorphism `j : PIso V W`. The
  read is cut to the values whose written form embeds. The pull is monotone with no premise, and
  keeps the bijection. `Ctor.piso` is the prism of a summand as a partial isomorphism.

Each primitive is monotone for the order by restriction, under the premise that the probe of the
primitive names. Each one keeps the bijection, or keeps the bijection exactly under a stated
condition.
-/

namespace Calculus.Alg

variable {V : Type}

namespace Retract

section OfTotal
variable {A B A' B' : V → Bool} {E P E' P' : V → V} {hE : ∀ v, A v = true → B (E v) = true}
  {hP : ∀ a, B a = true → A (P a) = true} {inv : ∀ v, A v = true → P (E v) = v}
  {hE' : ∀ v, A' v = true → B' (E' v) = true} {hP' : ∀ a, B' a = true → A' (P' a) = true}
  {inv' : ∀ v, A' v = true → P' (E' v) = v}

/-- The order between two retracts of total maps: the domains grow, and the maps agree on the
    smaller domains. -/
theorem le_ofTotal (hA : ∀ v, A v = true → A' v = true) (he : ∀ v, A v = true → E' v = E v)
    (hB : ∀ a, B a = true → B' a = true) (hp : ∀ a, B a = true → P' a = P a) :
    (ofTotal A B E P hE hP inv).Le (ofTotal A' B' E' P' hE' hP' inv') :=
  ⟨hA, fun v h => by
      have h0 : A v = true := h
      rw [ofTotal_et (A := A') (hA v h0), ofTotal_et (A := A) h0]; exact he v h0, hB,
    fun a h => by
      have h0 : B a = true := h
      rw [ofTotal_pt (B := B') (hB a h0), ofTotal_pt (B := B) h0]; exact hp a h0⟩

/-- The bijection of a retract of total maps, on the maps. -/
theorem bij_ofTotal : (ofTotal A B E P hE hP inv).Bij ↔ ∀ a, B a = true → E (P a) = a := by
  constructor
  · intro h a ha
    have := h a ha
    rwa [ofTotal_pt (B := B) ha, ofTotal_et (A := A) (hP a ha)] at this
  · intro h a ha
    have ha0 : B a = true := ha
    rw [ofTotal_pt (B := B) ha0, ofTotal_et (A := A) (hP a ha0)]; exact h a ha0

end OfTotal

/-! ## The two restrictions -/

/-- **The restriction of the write domain** to the values that `q` passes. The read domain keeps
    the attributes whose read `q` passes. -/
def restrict (r : Retract V) (q : V → Bool) : Retract V :=
  ofTotal (fun v => r.A v && q v) (fun a => r.B a && q (r.pt a)) r.et r.pt
    (fun v h => by
      obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨et_B hA, by rw [pt_et hA]; exact hq⟩)
    (fun a h => by
      obtain ⟨hB, hq⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨pt_A hB, hq⟩)
    (fun v h => pt_et (Bool.and_eq_true_iff.mp h).1)

/-- The restriction of the write domain is monotone. -/
theorem restrict_mono (q : V → Bool) : Mono fun r : Retract V => r.restrict q := fun _ _ h =>
  le_ofTotal
    (fun v hv => by
      obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv
      exact Bool.and_eq_true_iff.mpr ⟨h.A v hA, hq⟩)
    (fun v hv => h.e v (Bool.and_eq_true_iff.mp hv).1)
    (fun a ha => by
      obtain ⟨hB, hq⟩ := Bool.and_eq_true_iff.mp ha
      exact Bool.and_eq_true_iff.mpr ⟨h.B a hB, by rw [h.p a hB]; exact hq⟩)
    (fun a ha => h.p a (Bool.and_eq_true_iff.mp ha).1)

/-- The restriction of the write domain keeps the bijection. -/
theorem restrict_bij {r : Retract V} (h : r.Bij) (q : V → Bool) : (r.restrict q).Bij :=
  bij_ofTotal.mpr fun a ha => h a (Bool.and_eq_true_iff.mp ha).1

/-- **The restriction of the read domain** to the attributes that `q` passes. The write domain
    keeps the values whose write `q` passes, and the read domain keeps the attributes whose read
    is written back into `q`. -/
def corestrict (r : Retract V) (q : V → Bool) : Retract V :=
  ofTotal (fun v => r.A v && q (r.et v)) (fun a => r.B a && q a && q (r.et (r.pt a))) r.et r.pt
    (fun v h => by
      obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp h
      simp only [et_B hA, hq, pt_et hA, Bool.and_self])
    (fun a h => by
      obtain ⟨⟨hB, -⟩, hq⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h)
      exact Bool.and_eq_true_iff.mpr ⟨pt_A hB, hq⟩)
    (fun v h => pt_et (Bool.and_eq_true_iff.mp h).1)

/-- The restriction of the read domain is monotone. -/
theorem corestrict_mono (q : V → Bool) : Mono fun r : Retract V => r.corestrict q := fun r _ h =>
  le_ofTotal
    (fun v hv => by
      obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv
      exact Bool.and_eq_true_iff.mpr ⟨h.A v hA, by rw [h.e v hA]; exact hq⟩)
    (fun v hv => h.e v (Bool.and_eq_true_iff.mp hv).1)
    (fun a ha => by
      obtain ⟨⟨hB, hq⟩, hq'⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha)
      have hpe : _ := (h.e (r.pt a) (pt_A hB))
      simp only [h.B a hB, hq, h.p a hB, hpe, hq', Bool.and_self])
    (fun a ha => h.p a (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1)

/-- The restriction of the read domain keeps the bijection. -/
theorem corestrict_bij {r : Retract V} (h : r.Bij) (q : V → Bool) : (r.corestrict q).Bij :=
  bij_ofTotal.mpr fun a ha =>
    h a (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1

/-! ## The composite, and the pair of an adapter -/

/-- **The composite** `c ∘ a`: the write of `a`, then the write of `c`; the read of `c`, then the
    read of `a`. The read domain keeps the attributes whose read value `a` writes into the write
    domain of `c`. -/
def comp (c a : Retract V) : Retract V :=
  ofTotal (fun v => a.A v && c.A (a.et v))
    (fun x => c.B x && a.B (c.pt x) && c.A (a.et (a.pt (c.pt x))))
    (fun v => c.et (a.et v)) (fun x => a.pt (c.pt x))
    (fun v h => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      simp only [et_B h₂, pt_et h₂, et_B h₁, pt_et h₁, Bool.and_true]
      exact h₂)
    (fun x h => by
      obtain ⟨⟨-, hB⟩, hA⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h)
      exact Bool.and_eq_true_iff.mpr ⟨pt_A hB, hA⟩)
    (fun v h => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      rw [pt_et h₂, pt_et h₁])

/-- The composite is monotone in each argument. -/
theorem comp_mono {c c' a a' : Retract V} (hc : c.Le c') (ha : a.Le a') :
    (comp c a).Le (comp c' a') :=
  le_ofTotal
    (fun v hv => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hv
      exact Bool.and_eq_true_iff.mpr ⟨ha.A v h₁, by rw [ha.e v h₁]; exact hc.A _ h₂⟩)
    (fun v hv => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hv
      rw [ha.e v h₁, hc.e _ h₂])
    (fun x hx => by
      obtain ⟨⟨hB, hB₁⟩, hA⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx)
      have hpa := ha.p _ hB₁
      have hea := ha.e _ (pt_A hB₁)
      simp only [hc.B x hB, hc.p x hB, ha.B _ hB₁, hpa, hea, hc.A _ hA, Bool.and_self])
    (fun x hx => by
      obtain ⟨⟨hB, hB₁⟩, -⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx)
      rw [hc.p x hB, ha.p _ hB₁])

/-- The composite keeps the bijection. -/
theorem comp_bij {c a : Retract V} (hc : c.Bij) (ha : a.Bij) : (comp c a).Bij :=
  bij_ofTotal.mpr fun x hx => by
    obtain ⟨⟨hB, hB₁⟩, -⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx)
    show c.et (a.et (a.pt (c.pt x))) = x
    rw [ha _ hB₁, hc x hB]

variable [DecidableEq V]

/-- **The pair of an adapter as a retract**: the entry function `w.1` from the values whose entry
    `r` writes and whose exit `w.2` cancels the entry, and the exit function back. -/
def ofPair (r : Retract V) (w : PairAt V) : Retract V :=
  ofTotal (fun x => r.A (w.1 x) && decide (w.2 (w.1 x) = x))
    (fun y => r.A y && decide (w.1 (w.2 y) = y)) w.1 w.2
    (fun x h => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      have e : w.2 (w.1 x) = x := of_decide_eq_true h₂
      simp [h₁, e])
    (fun y h => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      have e : w.1 (w.2 y) = y := of_decide_eq_true h₂
      simp [e, h₁])
    (fun x h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

/-- The total write of the pair is the entry function on its write domain. -/
theorem ofPair_et {r : Retract V} {w : PairAt V} {x : V} (h : (r.ofPair w).A x = true) :
    (r.ofPair w).et x = w.1 x :=
  ofTotal_et (A := fun x => r.A (w.1 x) && decide (w.2 (w.1 x) = x)) h

/-- The total read of the pair is the exit function on its read domain. -/
theorem ofPair_pt {r : Retract V} {w : PairAt V} {y : V} (h : (r.ofPair w).B y = true) :
    (r.ofPair w).pt y = w.2 y :=
  ofTotal_pt (B := fun y => r.A y && decide (w.1 (w.2 y) = y)) h

/-- The pair of an adapter is monotone in the retract that cuts it. -/
theorem ofPair_mono (w : PairAt V) : Mono fun r : Retract V => r.ofPair w := fun _ _ h =>
  le_ofTotal
    (fun x hx => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hx
      exact Bool.and_eq_true_iff.mpr ⟨h.A _ h₁, h₂⟩)
    (fun _ _ => rfl)
    (fun y hy => by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hy
      exact Bool.and_eq_true_iff.mpr ⟨h.A _ h₁, h₂⟩)
    (fun _ _ => rfl)

/-- The pair of an adapter is a bijection. -/
theorem ofPair_bij (r : Retract V) (w : PairAt V) : (r.ofPair w).Bij :=
  bij_ofTotal.mpr fun _ h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

end Retract

/-! ## The reader, and the read extension -/

/-- **A reader**: a partial map from the stored side to the values, with no law. The older side of
    `legacy` is a reader. -/
abbrev Reader (V : Type) : Type := V → Option V

/-- The order of readers: the larger answers each answer of the smaller. -/
def Reader.Le (rd rd' : Reader V) : Prop := ∀ a v, rd a = some v → rd' a = some v

namespace Retract

/-- The extra reads of a reader over a retract: the retract reads nothing at `a`, and the reader
    answers a value of the write domain. -/
def extra (r : Retract V) (rd : Reader V) (a : V) : Bool :=
  !r.B a && (match rd a with | some v => r.A v | none => false)

/-- An extra read is outside the read domain, and the reader answers a value of the write
    domain. -/
theorem extra_some {r : Retract V} {rd : Reader V} {a : V} (h : r.extra rd a = true) :
    r.B a = false ∧ ∃ v, rd a = some v ∧ r.A v = true := by
  unfold extra at h
  match hr : rd a with
  | none => rw [hr] at h; simp at h
  | some v => rw [hr] at h; simp at h; exact ⟨h.1, v, rfl, h.2⟩

/-- **The read extension by a reader**: the read of the retract first, then the answer of the
    reader where the answer is a value of the write domain. -/
def extendRead (r : Retract V) (rd : Reader V) : Retract V :=
  ofTotal r.A (fun a => r.B a || r.extra rd a) r.et
    (fun a => if r.B a = true then r.pt a else (rd a).getD a)
    (fun v h => by rw [et_B h]; rfl)
    (fun a h => by
      rcases Bool.eq_false_or_eq_true (r.B a) with hB | hB
      · rw [if_pos hB]; exact pt_A hB
      · rw [if_neg (ne_true_of_eq_false hB)]
        obtain ⟨-, v, hr, hA⟩ := extra_some (show r.extra rd a = true by simpa [hB] using h)
        rw [hr]; exact hA)
    (fun v h => by rw [if_pos (et_B h)]; exact pt_et h)

/-- **The read extension is monotone in the reader**, with no premise. -/
theorem extendRead_mono_reader (r : Retract V) {rd rd' : Reader V} (h : rd.Le rd') :
    (r.extendRead rd).Le (r.extendRead rd') := by
  have hx : ∀ a, r.extra rd a = true → r.extra rd' a = true ∧ (rd' a).getD a = (rd a).getD a :=
    fun a ha => by
      obtain ⟨hB, v, hr, hA⟩ := extra_some ha
      have hr' := h a v hr
      refine ⟨?_, by rw [hr, hr']⟩
      unfold extra; simp [hr', hB, hA]
  refine le_ofTotal (fun _ h => h) (fun _ _ => rfl) (fun a ha => ?_) (fun a ha => ?_)
  · rcases Bool.or_eq_true_iff.mp ha with h1 | h1
    · rw [h1]; rfl
    · rw [(hx a h1).1]; simp
  · rcases Bool.eq_false_or_eq_true (r.B a) with hb | hb
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg (ne_true_of_eq_false hb), if_neg (ne_true_of_eq_false hb)]
      exact (hx a (by simpa [hb] using ha)).2

/-- **The read extension is monotone in the retract** where each extra read of the smaller lies
    outside the read domain of the larger. -/
theorem extendRead_mono {r r' : Retract V} (rd : Reader V) (h : r.Le r')
    (hdis : ∀ a, r.extra rd a = true → r'.B a = false) :
    (r.extendRead rd).Le (r'.extendRead rd) := by
  have hx : ∀ a, r.extra rd a = true → r'.extra rd a = true := fun a ha => by
    obtain ⟨-, v, hr, hA⟩ := extra_some ha
    unfold extra; simp [hdis a ha, hr, h.A v hA]
  refine le_ofTotal h.A h.e (fun a ha => ?_) (fun a ha => ?_)
  · rcases Bool.or_eq_true_iff.mp ha with h1 | h1
    · rw [h.B a h1]; rfl
    · rw [hx a h1]; simp
  · rcases Bool.eq_false_or_eq_true (r.B a) with hb | hb
    · rw [if_pos hb, if_pos (h.B a hb)]; exact h.p a hb
    · have hx' : r.extra rd a = true := by simpa [hb] using ha
      rw [if_neg (ne_true_of_eq_false hb), if_neg (ne_true_of_eq_false (hdis a hx'))]

/-- **The read extension keeps the bijection exactly where the reader adds no read.** -/
theorem extendRead_bij_iff {r : Retract V} (hb : r.Bij) (rd : Reader V) :
    (r.extendRead rd).Bij ↔ ∀ a, r.extra rd a = false := by
  unfold extendRead; rw [bij_ofTotal]
  constructor
  · intro h a
    rcases Bool.eq_false_or_eq_true (r.extra rd a) with hx | hx
    · exfalso
      obtain ⟨hB, v, hr, hA⟩ := extra_some hx
      have e := h a (by simp [hx])
      simp only [hB, Bool.false_eq_true, if_false, hr, Option.getD_some] at e
      have := et_B hA
      rw [e, hB] at this
      exact Bool.false_ne_true this
    · exact hx
  · intro h a ha
    have hB : r.B a = true := by simpa [h a] using ha
    show r.et (if r.B a = true then r.pt a else (rd a).getD a) = a
    rw [if_pos hB]; exact hb a hB

/-! ## The join -/

/-- **The read agreement**: where both arms read an attribute, they read one value. -/
def ReadAgree (r₁ r₂ : Retract V) : Prop := ∀ a, r₁.B a = true → r₂.B a = true → r₁.pt a = r₂.pt a

/-- **The write agreement**: where both arms write a value, they write one attribute. -/
def WriteAgree (r₁ r₂ : Retract V) : Prop :=
  ∀ v, r₁.A v = true → r₂.A v = true → r₁.et v = r₂.et v

/-- The read agreement holds below a pair of arms that meets it. -/
theorem readAgree_down {r₁ r₂ r₁' r₂' : Retract V} (h₁ : r₁.Le r₁') (h₂ : r₂.Le r₂')
    (h : ReadAgree r₁' r₂') : ReadAgree r₁ r₂ := fun a ha₁ ha₂ => by
  rw [← h₁.p a ha₁, ← h₂.p a ha₂]; exact h a (h₁.B a ha₁) (h₂.B a ha₂)

/-- The write agreement holds below a pair of arms that meets it. -/
theorem writeAgree_down {r₁ r₂ r₁' r₂' : Retract V} (h₁ : r₁.Le r₁') (h₂ : r₂.Le r₂')
    (h : WriteAgree r₁' r₂') : WriteAgree r₁ r₂ := fun v hv₁ hv₂ => by
  rw [← h₁.e v hv₁, ← h₂.e v hv₂]; exact h v (h₁.A v hv₁) (h₂.A v hv₂)

/-- **The join**: the first arm that answers, at each side. The read agreement makes the read of a
    value of the second arm read it back where the first arm reads the attribute too. -/
def join (r₁ r₂ : Retract V) (hR : ReadAgree r₁ r₂) : Retract V :=
  ofTotal (fun v => r₁.A v || r₂.A v) (fun a => r₁.B a || r₂.B a)
    (fun v => if r₁.A v = true then r₁.et v else r₂.et v)
    (fun a => if r₁.B a = true then r₁.pt a else r₂.pt a)
    (fun v h => by
      rcases Bool.eq_false_or_eq_true (r₁.A v) with h₁ | h₁
      · rw [if_pos h₁, et_B h₁]; rfl
      · rw [if_neg (ne_true_of_eq_false h₁), et_B (by simpa [h₁] using h)]; simp)
    (fun a h => by
      rcases Bool.eq_false_or_eq_true (r₁.B a) with h₁ | h₁
      · rw [if_pos h₁, pt_A h₁]; rfl
      · rw [if_neg (ne_true_of_eq_false h₁), pt_A (by simpa [h₁] using h)]; simp)
    (fun v h => by
      rcases Bool.eq_false_or_eq_true (r₁.A v) with h₁ | h₁
      · rw [if_pos h₁, if_pos (et_B h₁)]; exact pt_et h₁
      · have h₂ : r₂.A v = true := by simpa [h₁] using h
        rw [if_neg (ne_true_of_eq_false h₁)]
        rcases Bool.eq_false_or_eq_true (r₁.B (r₂.et v)) with hB | hB
        · rw [if_pos hB, hR _ hB (et_B h₂)]; exact pt_et h₂
        · rw [if_neg (ne_true_of_eq_false hB)]; exact pt_et h₂)

/-- The total write of the join is the write of the first arm that writes. -/
theorem join_et {r₁ r₂ : Retract V} {hR : ReadAgree r₁ r₂} {v : V} (h : (join r₁ r₂ hR).A v = true) :
    (join r₁ r₂ hR).et v = if r₁.A v = true then r₁.et v else r₂.et v :=
  ofTotal_et (A := fun v => r₁.A v || r₂.A v) h

/-- The total read of the join is the read of the first arm that reads. -/
theorem join_pt {r₁ r₂ : Retract V} {hR : ReadAgree r₁ r₂} {a : V} (h : (join r₁ r₂ hR).B a = true) :
    (join r₁ r₂ hR).pt a = if r₁.B a = true then r₁.pt a else r₂.pt a :=
  ofTotal_pt (B := fun a => r₁.B a || r₂.B a) h

/-- **The join is monotone under the write agreement and the read agreement of the larger
    arms.** -/
theorem join_mono {r₁ r₂ r₁' r₂' : Retract V} {hR : ReadAgree r₁ r₂} {hR' : ReadAgree r₁' r₂'}
    (h₁ : r₁.Le r₁') (h₂ : r₂.Le r₂') (hW' : WriteAgree r₁' r₂') :
    (join r₁ r₂ hR).Le (join r₁' r₂' hR') := by
  refine le_ofTotal (fun v hv => ?_) (fun v hv => ?_) (fun a ha => ?_) (fun a ha => ?_)
  · rcases Bool.or_eq_true_iff.mp hv with h | h
    · rw [h₁.A v h]; rfl
    · rw [h₂.A v h]; simp
  · rcases Bool.eq_false_or_eq_true (r₁.A v) with ha | ha
    · rw [if_pos ha, if_pos (h₁.A v ha)]; exact h₁.e v ha
    · have ha₂ : r₂.A v = true := by simpa [ha] using hv
      rw [if_neg (ne_true_of_eq_false ha), ← h₂.e v ha₂]
      rcases Bool.eq_false_or_eq_true (r₁'.A v) with ha' | ha'
      · rw [if_pos ha']; exact hW' v ha' (h₂.A v ha₂)
      · rw [if_neg (ne_true_of_eq_false ha')]
  · rcases Bool.or_eq_true_iff.mp ha with h | h
    · rw [h₁.B a h]; rfl
    · rw [h₂.B a h]; simp
  · rcases Bool.eq_false_or_eq_true (r₁.B a) with hb | hb
    · rw [if_pos hb, if_pos (h₁.B a hb)]; exact h₁.p a hb
    · have hb₂ : r₂.B a = true := by simpa [hb] using ha
      rw [if_neg (ne_true_of_eq_false hb), ← h₂.p a hb₂]
      rcases Bool.eq_false_or_eq_true (r₁'.B a) with hb' | hb'
      · rw [if_pos hb']; exact hR' a hb' (h₂.B a hb₂)
      · rw [if_neg (ne_true_of_eq_false hb')]

/-- **The join keeps the bijection under the write agreement.** -/
theorem join_bij {r₁ r₂ : Retract V} {hR : ReadAgree r₁ r₂} (h₁ : r₁.Bij) (h₂ : r₂.Bij)
    (hW : WriteAgree r₁ r₂) : (join r₁ r₂ hR).Bij :=
  bij_ofTotal.mpr fun a ha => by
    show (if r₁.A (if r₁.B a = true then r₁.pt a else r₂.pt a) = true then
        r₁.et (if r₁.B a = true then r₁.pt a else r₂.pt a) else
        r₂.et (if r₁.B a = true then r₁.pt a else r₂.pt a)) = a
    rcases Bool.eq_false_or_eq_true (r₁.B a) with hB₁ | hB₁
    · simp only [hB₁, if_true, pt_A hB₁]; exact h₁ a hB₁
    · have hB₂ : r₂.B a = true := by simpa [hB₁] using ha
      simp only [hB₁, Bool.false_eq_true, if_false]
      rcases Bool.eq_false_or_eq_true (r₁.A (r₂.pt a)) with hA₁ | hA₁
      · rw [if_pos hA₁, hW _ hA₁ (pt_A hB₂)]; exact h₂ a hB₂
      · rw [if_neg (ne_true_of_eq_false hA₁)]; exact h₂ a hB₂

end Retract

/-! ## The pull along a partial isomorphism -/

/-- **A partial isomorphism** between `V` and `W`: each map inverts the other where it answers. -/
structure PIso (V W : Type) where
  proj : V → Option W
  emb : W → Option V
  emb_proj : ∀ {w v}, emb w = some v → proj v = some w
  proj_emb : ∀ {v w}, proj v = some w → emb w = some v

/-- **The prism as a partial isomorphism**: the projection is `out`, and the embedding is `into`,
    total. -/
def Ctor.piso {W : Type} (p : Ctor W V) : PIso V W where
  proj := p.out
  emb w := some (p.into w)
  emb_proj h := by cases h; exact p.out_into _
  proj_emb h := by rw [p.into_out h]

namespace Retract

section Pull
variable {W : Type}

/-- The write domain of the pull. -/
def pull.writeDom (j : PIso V W) (lb : Retract W) (v : V) : Bool :=
  match j.proj v with
  | some X => lb.A X && (j.emb (lb.et X)).isSome
  | none => false

/-- The read domain of the pull: the read embeds, and its write embeds. -/
def pull.readDom (j : PIso V W) (lb : Retract W) (a : V) : Bool :=
  match j.proj a with
  | some Y => lb.B Y && (j.emb (lb.pt Y)).isSome && (j.emb (lb.et (lb.pt Y))).isSome
  | none => false

/-- The write of the pull. -/
def pull.writeMap (j : PIso V W) (lb : Retract W) (v : V) : V :=
  match j.proj v with
  | some X => (j.emb (lb.et X)).getD v
  | none => v

/-- The read of the pull. -/
def pull.readMap (j : PIso V W) (lb : Retract W) (a : V) : V :=
  match j.proj a with
  | some Y => (j.emb (lb.pt Y)).getD a
  | none => a

/-- An embedded value projects back. -/
theorem pull.emb_get {j : PIso V W} {w : W} (h : (j.emb w).isSome = true) {d : V} :
    j.proj ((j.emb w).getD d) = some w := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv]; exact j.emb_proj hv

open pull in
/-- **The pull of a retract along a partial isomorphism**. The read is cut to the values whose
    written form embeds. Total, no premise. -/
def pull (j : PIso V W) (lb : Retract W) : Retract V :=
  ofTotal (writeDom j lb) (readDom j lb) (writeMap j lb) (readMap j lb)
    (fun v h => by
      unfold writeDom at h
      cases hv : j.proj v with
      | none => rw [hv] at h; cases h
      | some X =>
        rw [hv] at h
        obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp h
        unfold readDom writeMap; rw [hv]; simp only
        rw [emb_get hE]; simp only
        rw [pt_et hA, j.proj_emb hv, et_B hA]
        simpa using hE)
    (fun a h => by
      unfold readDom at h
      cases ha : j.proj a with
      | none => rw [ha] at h; cases h
      | some Y =>
        rw [ha] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hB, hP⟩, hEP⟩ := h
        unfold writeDom readMap; rw [ha]; simp only
        rw [emb_get hP]; simp only
        rw [pt_A hB]; simpa using hEP)
    (fun v h => by
      unfold writeDom at h
      cases hv : j.proj v with
      | none => rw [hv] at h; cases h
      | some X =>
        rw [hv] at h
        obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp h
        unfold readMap writeMap; rw [hv]; simp only
        rw [emb_get hE]; simp only
        rw [pt_et hA, j.proj_emb hv]; rfl)

open pull in
/-- **The pull is monotone**, with no premise. -/
theorem pull_mono (j : PIso V W) {lb lb' : Retract W} (h : lb.Le lb') :
    (pull j lb).Le (pull j lb') := by
  have hA : ∀ v, writeDom j lb v = true →
      writeDom j lb' v = true ∧ writeMap j lb' v = writeMap j lb v := fun v hv => by
    unfold writeDom at hv
    cases hp : j.proj v with
    | none => rw [hp] at hv; cases hv
    | some X =>
      rw [hp] at hv
      obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp hv
      unfold writeDom writeMap; rw [hp]; simp only
      rw [h.e X hA, h.A X hA]; simp [hE]
  have hB : ∀ a, readDom j lb a = true →
      readDom j lb' a = true ∧ readMap j lb' a = readMap j lb a := fun a ha => by
    unfold readDom at ha
    cases hp : j.proj a with
    | none => rw [hp] at ha; cases ha
    | some Y =>
      rw [hp] at ha
      simp only [Bool.and_eq_true] at ha
      obtain ⟨⟨hB, hP⟩, hEP⟩ := ha
      unfold readDom readMap; rw [hp]; simp only
      rw [h.p Y hB, h.B Y hB, h.e _ (pt_A hB)]; simp [hP, hEP]
  exact le_ofTotal (fun v hv => (hA v hv).1) (fun v hv => (hA v hv).2)
    (fun a ha => (hB a ha).1) (fun a ha => (hB a ha).2)

open pull in
/-- **The pull keeps the bijection**, along any partial isomorphism. -/
theorem pull_bij (j : PIso V W) {lb : Retract W} (h : lb.Bij) : (pull j lb).Bij := by
  refine bij_ofTotal.mpr fun a ha => ?_
  unfold readDom at ha
  cases hp : j.proj a with
  | none => rw [hp] at ha; cases ha
  | some Y =>
    rw [hp] at ha
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨hB, hP⟩, -⟩ := ha
    unfold readMap writeMap; rw [hp]; simp only
    rw [emb_get hP]; simp only
    rw [h Y hB]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hP
    rw [j.proj_emb hp]; rfl

end Pull

end Retract

end Calculus.Alg
