import Calculus.Alg.Retract.Primitives
import Calculus.Alg.System

/-!
# The squares between the primitives on retracts and the formers of `Codec`

Each square is an equation of the maps `f`: the encoding of a primitive on retracts and the former
of `Codec` on the encodings send the same pairs, at each orientation. A condition of the former is
the premise of its square, and no premise of the primitive.

* `Retract.restrict_square`: the restriction of the write domain is `Codec.restrict`, with no
  premise.
* `Retract.refine2_square`: the two restrictions are `refine2`, where the restriction of the read
  domain keeps the attributes that the retract writes back (`Retract.Keeps`). The cut of the
  primitive is then empty.
* `Retract.extendRead_square`: the read extension by a reader is `Codec.extendRead`, with no
  premise on the reader.
* `Retract.join_square`: the join is `altCodec` at two arms, with no write agreement, and
  `Retract.join_square_cons` takes the square from two arms to the head of a list.
* `Retract.pull_square`: the pull along the prism of a summand is `carriedCodec` at the maps, with
  no premise and for each condition on the content. `Retract.pull_carried` is the whole equality:
  the encoding stamped with the member of the summand (`Retract.stamped`) is `carriedCodec` with
  the write domain of the child as the condition. The member is a fact of the summand
  (`Retract.pull_member`).
* `Retract.held1_square`: the restriction of the composite of a retract with the pair of an
  adapter is `held1` at the side `false`, under `Obl1` at that side.
-/

namespace Calculus.Alg

variable {V M : Type}

namespace Retract

/-- The maps of two codecs are equal where each orientation sends the same pairs. -/
theorem f_eq_of_iff {c d : Codec V M} (he : ∀ x y, c.e x = some y ↔ d.e x = some y)
    (hp : ∀ x y, c.p x = some y ↔ d.p x = some y) : c.f = d.f := by
  funext o x
  apply Option.ext
  intro y
  cases o using Orient.both
  · exact he x y
  · exact hp x y

section OfTotal
variable {A B : V → Bool} {E P : V → V} {hE : ∀ v, A v = true → B (E v) = true}
  {hP : ∀ a, B a = true → A (P a) = true} {inv : ∀ v, A v = true → P (E v) = v}

/-- The write of the encoding of a retract of total maps. -/
theorem codec_e_ofTotal {x y : V} :
    ((ofTotal A B E P hE hP inv).codec (M := M)).e x = some y ↔ A x = true ∧ E x = y := by
  rw [codec_e]
  constructor
  · rintro ⟨h, hy⟩
    have h0 : A x = true := h
    exact ⟨h0, (ofTotal_et (A := A) h0).symm.trans hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨h, (ofTotal_et (A := A) h).trans hy⟩

/-- The read of the encoding of a retract of total maps. -/
theorem codec_p_ofTotal {x y : V} :
    ((ofTotal A B E P hE hP inv).codec (M := M)).p x = some y ↔ B x = true ∧ P x = y := by
  rw [codec_p]
  constructor
  · rintro ⟨h, hy⟩
    have h0 : B x = true := h
    exact ⟨h0, (ofTotal_pt (B := B) h0).symm.trans hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨h, (ofTotal_pt (B := B) h).trans hy⟩

end OfTotal

/-! ## The restrictions -/

/-- **The square of the restriction of the write domain**: `Codec.restrict`, with no premise. -/
theorem restrict_square (r : Retract V) (q : V → Bool) :
    ((r.restrict q).codec (M := M)).f = ((r.codec (M := M)).restrict q).f := by
  refine f_eq_of_iff (fun x y => codec_e_ofTotal.trans ⟨fun ⟨h, hy⟩ => ?_, fun h => ?_⟩)
    (fun x y => codec_p_ofTotal.trans ⟨fun ⟨h, hy⟩ => ?_, fun h => ?_⟩)
  · obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp h
    exact refine2_f.mpr ⟨hq, codec_e.mpr ⟨hA, hy⟩, rfl⟩
  · obtain ⟨hq, he, -⟩ := refine2_f.mp h
    obtain ⟨hA, hy⟩ := codec_e.mp he
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hA, hq⟩, hy⟩
  · obtain ⟨hB, hq⟩ := Bool.and_eq_true_iff.mp h
    subst hy
    exact refine2_f.mpr ⟨rfl, codec_p.mpr ⟨hB, rfl⟩, hq⟩
  · obtain ⟨-, hp, hq⟩ := refine2_f.mp h
    obtain ⟨hB, rfl⟩ := codec_p.mp hp
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hB, hq⟩, rfl⟩

/-- **A predicate keeps the reads of a retract**: an attribute that the retract reads and that `q`
    passes is written back to an attribute that `q` passes. -/
def Keeps (r : Retract V) (q : V → Bool) : Prop :=
  ∀ a, r.B a = true → q a = true → q (r.et (r.pt a)) = true

/-- **The square of the two restrictions**: `refine2`, where the predicate on the attributes keeps
    the reads of the restriction of the write domain. -/
theorem refine2_square (r : Retract V) (qV qA : V → Bool) (hK : (r.restrict qV).Keeps qA) :
    (((r.restrict qV).corestrict qA).codec (M := M)).f = (refine2 (r.codec (M := M)) qV qA).f := by
  have hres : ∀ {v}, (r.restrict qV).A v = true → (r.restrict qV).et v = r.et v :=
    fun h => ofTotal_et (A := fun v => r.A v && qV v) h
  have hrep : ∀ {a}, (r.restrict qV).B a = true → (r.restrict qV).pt a = r.pt a :=
    fun h => ofTotal_pt (B := fun a => r.B a && qV (r.pt a)) h
  refine f_eq_of_iff (fun x y => codec_e_ofTotal.trans ⟨fun ⟨h, hy⟩ => ?_, fun h => ?_⟩)
    (fun x y => codec_p_ofTotal.trans ⟨fun ⟨h, hy⟩ => ?_, fun h => ?_⟩)
  · obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hA₀, hqV⟩ := Bool.and_eq_true_iff.mp hA
    rw [hres hA] at hq hy
    subst hy
    exact refine2_f.mpr ⟨hqV, codec_e.mpr ⟨hA₀, rfl⟩, hq⟩
  · obtain ⟨hqV, he, hqA⟩ := refine2_f.mp h
    obtain ⟨hA₀, rfl⟩ := codec_e.mp he
    have hA : (r.restrict qV).A x = true := Bool.and_eq_true_iff.mpr ⟨hA₀, hqV⟩
    refine ⟨Bool.and_eq_true_iff.mpr ⟨hA, ?_⟩, hres hA⟩
    rw [hres hA]; exact hqA
  · obtain ⟨⟨hB, hqA⟩, -⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h)
    obtain ⟨hB₀, hqV⟩ := Bool.and_eq_true_iff.mp hB
    rw [hrep hB] at hy
    subst hy
    exact refine2_f.mpr ⟨hqA, codec_p.mpr ⟨hB₀, rfl⟩, hqV⟩
  · obtain ⟨hqA, hp, hqV⟩ := refine2_f.mp h
    obtain ⟨hB₀, rfl⟩ := codec_p.mp hp
    have hB : (r.restrict qV).B x = true := Bool.and_eq_true_iff.mpr ⟨hB₀, hqV⟩
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hB, hqA⟩, hK x hB hqA⟩, hrep hB⟩

/-! ## The read extension -/

/-- **The square of the read extension**: `Codec.extendRead`, with no premise on the reader. -/
theorem extendRead_square (r : Retract V) (rd : Reader V) :
    ((r.extendRead rd).codec (M := M)).f = ((r.codec (M := M)).extendRead rd).f := by
  refine f_eq_of_iff (fun x y => codec_e_ofTotal.trans (codec_e.symm.trans extendRead_e.symm))
    (fun x y => codec_p_ofTotal.trans (Iff.trans ?_ extendRead_p.symm))
  rcases Bool.eq_false_or_eq_true (r.B x) with hB | hB
  · rw [if_pos hB, codec_p]
    constructor
    · rintro ⟨-, hy⟩; exact Or.inl ⟨hB, hy⟩
    · rintro (⟨-, hy⟩ | ⟨hn, -⟩)
      · exact ⟨by simp [hB], hy⟩
      · exact absurd (codec_p.mpr ⟨hB, rfl⟩) (by rw [hn]; simp)
  · rw [if_neg (ne_true_of_eq_false hB)]
    have hn : (r.codec (M := M)).p x = none := by
      simp only [codec, Codec.ofEP_p, hB, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨h, hy⟩
      obtain ⟨-, v, hr, hA⟩ := extra_some (show r.extra rd x = true by simpa [hB] using h)
      rw [hr, Option.getD_some] at hy
      subst hy
      exact Or.inr ⟨hn, hr, by rw [codec_e_isSome]; exact hA⟩
    · rintro (hp | ⟨-, hr, hA⟩)
      · rw [hn] at hp; cases hp
      · rw [codec_e_isSome] at hA
        refine ⟨?_, by rw [hr, Option.getD_some]⟩
        simp [extra, hB, hr, hA]

/-- **The square of `legacy`**: the read extension of the retract of a codec with the core laws is
    `Codec.extendRead` of the codec, with no obligation on the reader. -/
theorem extendRead_square_of (c : Codec V M) {member : V → M} (h : LawfulCore member c)
    (rd : Reader V) : (((ofCodec c h).extendRead rd).codec (M := M)).f = (c.extendRead rd).f := by
  rw [extendRead_square]
  have hf := codec_ofCodec c h
  have he := congrFun hf Orient.host
  have hp := congrFun hf Orient.dual
  refine f_eq_of_iff (fun x y => ?_) (fun x y => ?_)
  · rw [extendRead_e, extendRead_e]; exact Iff.of_eq (congrArg (· = some y) (congrFun he x))
  · rw [extendRead_p, extendRead_p]
    have hpx := congrFun hp x
    simp only [Codec.p] at hpx ⊢
    rw [hpx]
    constructor
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨h1, h2, ?_⟩
        rw [← h3]; exact congrArg Option.isSome (congrFun he y).symm
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · refine Or.inr ⟨h1, h2, ?_⟩
        rw [← h3]; exact congrArg Option.isSome (congrFun he y)

/-! ## The join -/

/-- **The square of the join at two arms**: `altCodec`, the first admitter, with no write
    agreement. The read agreement is owed for the join to exist. -/
theorem join_square (r₁ r₂ : Retract V) (hR : ReadAgree r₁ r₂) (μA : Option M) :
    ((join r₁ r₂ hR).codec (M := M)).f = (altCodec [r₁.codec, r₂.codec] μA).f := by
  funext o x
  rw [altCodec_f_eq, select_cons_or, select_cons_or]
  show _ = (r₁.codec.f o x).or ((r₂.codec.f o x).or (select [] (·.f o) x))
  have hnil : select ([] : List (Codec V M)) (·.f o) x = none := rfl
  rw [hnil, Option.or_none]
  cases o using Orient.both
  · show ((join r₁ r₂ hR).codec (M := M)).e x = ((r₁.codec (M := M)).e x).or ((r₂.codec (M := M)).e x)
    simp only [codec, Codec.ofEP_e]
    rcases Bool.eq_false_or_eq_true (r₁.A x) with h₁ | h₁
    · have hj : (join r₁ r₂ hR).A x = true := by simp [join, ofTotal, h₁]
      rw [if_pos hj, if_pos h₁, join_et hj]
      simp [h₁]
    · rcases Bool.eq_false_or_eq_true (r₂.A x) with h₂ | h₂
      · have hj : (join r₁ r₂ hR).A x = true := by simp [join, ofTotal, h₂]
        rw [if_pos hj, if_neg (ne_true_of_eq_false h₁), if_pos h₂,
          join_et hj]
        simp [h₁]
      · have hj : (join r₁ r₂ hR).A x = false := by simp [join, ofTotal, h₁, h₂]
        rw [if_neg (ne_true_of_eq_false hj), if_neg (ne_true_of_eq_false h₁),
          if_neg (ne_true_of_eq_false h₂)]
        rfl
  · show ((join r₁ r₂ hR).codec (M := M)).p x = ((r₁.codec (M := M)).p x).or ((r₂.codec (M := M)).p x)
    simp only [codec, Codec.ofEP_p]
    rcases Bool.eq_false_or_eq_true (r₁.B x) with h₁ | h₁
    · have hj : (join r₁ r₂ hR).B x = true := by simp [join, ofTotal, h₁]
      rw [if_pos hj, if_pos h₁, join_pt hj]
      simp [h₁]
    · rcases Bool.eq_false_or_eq_true (r₂.B x) with h₂ | h₂
      · have hj : (join r₁ r₂ hR).B x = true := by simp [join, ofTotal, h₂]
        rw [if_pos hj, if_neg (ne_true_of_eq_false h₁), if_pos h₂,
          join_pt hj]
        simp [h₁]
      · have hj : (join r₁ r₂ hR).B x = false := by simp [join, ofTotal, h₁, h₂]
        rw [if_neg (ne_true_of_eq_false hj), if_neg (ne_true_of_eq_false h₁),
          if_neg (ne_true_of_eq_false h₂)]
        rfl

/-- **The square of the join, from two arms to the head of a list**: where the second arm is the
    union of the rest, the join is the union of the list. -/
theorem join_square_cons (r J : Retract V) (hR : ReadAgree r J) (cs : List (Codec V M))
    (μA μB : Option M) (hJ : (J.codec (M := M)).f = (altCodec cs μB).f) :
    ((join r J hR).codec (M := M)).f = (altCodec (r.codec :: cs) μA).f := by
  rw [join_square r J hR μA]
  funext o x
  rw [altCodec_f_eq, altCodec_f_eq, select_cons_or, select_cons_or, select_cons_or]
  show (r.codec.f o x).or ((J.codec.f o x).or none) = (r.codec.f o x).or (select cs (·.f o) x)
  rw [Option.or_none, hJ]
  rfl

/-! ## The pull -/

section Pull
variable {W : Type}

open pull in
/-- The write of the encoding of the pull. -/
theorem pull_codec_e (j : PIso V W) (lb : Retract W) (x : V) :
    ((pull j lb).codec (M := M)).e x = match j.proj x with
      | some X => if lb.A X = true then j.emb (lb.et X) else none
      | none => none := by
  show (if writeDom j lb x = true then some ((pull j lb).et x) else none) = _
  cases hp : j.proj x with
  | none =>
    have h : writeDom j lb x = false := by unfold writeDom; rw [hp]
    rw [h]; rfl
  | some X =>
    dsimp only
    have hq : writeDom j lb x = (lb.A X && (j.emb (lb.et X)).isSome) := by unfold writeDom; rw [hp]
    rcases Bool.eq_false_or_eq_true (writeDom j lb x) with h | h
    · have e : (pull j lb).et x = writeMap j lb x := ofTotal_et (A := writeDom j lb) h
      obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp (hq ▸ h)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hE
      rw [if_pos h, e, if_pos hA]
      unfold writeMap; rw [hp]; simp only [hw, Option.getD_some]
    · rw [h, if_neg Bool.false_ne_true]
      rcases Bool.eq_false_or_eq_true (lb.A X) with hA | hA
      · rw [if_pos hA]
        rw [hq, hA, Bool.true_and] at h
        cases hw : j.emb (lb.et X) with
        | none => rfl
        | some w => rw [hw] at h; cases h
      · rw [if_neg (by rw [hA]; exact Bool.false_ne_true)]

open pull in
/-- The read of the encoding of the pull. -/
theorem pull_codec_p (j : PIso V W) (lb : Retract W) (a : V) :
    ((pull j lb).codec (M := M)).p a = match j.proj a with
      | some Y => if lb.B Y = true ∧ (j.emb (lb.et (lb.pt Y))).isSome = true then j.emb (lb.pt Y)
          else none
      | none => none := by
  show (if readDom j lb a = true then some ((pull j lb).pt a) else none) = _
  cases hp : j.proj a with
  | none =>
    have h : readDom j lb a = false := by unfold readDom; rw [hp]
    rw [h]; rfl
  | some Y =>
    dsimp only
    have hq : readDom j lb a = (lb.B Y && (j.emb (lb.pt Y)).isSome &&
        (j.emb (lb.et (lb.pt Y))).isSome) := by unfold readDom; rw [hp]
    rcases Bool.eq_false_or_eq_true (readDom j lb a) with h | h
    · have e : (pull j lb).pt a = readMap j lb a := ofTotal_pt (B := readDom j lb) h
      rw [hq] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hB, hP⟩, hEP⟩ := h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hP
      rw [if_pos (by rw [hq]; simp [hB, hP, hEP]), e, if_pos ⟨hB, hEP⟩]
      unfold readMap; rw [hp]; simp only [hw, Option.getD_some]
    · rw [h, if_neg Bool.false_ne_true]
      rw [hq] at h
      rcases Bool.eq_false_or_eq_true (lb.B Y) with hB | hB
      · rcases Bool.eq_false_or_eq_true (j.emb (lb.et (lb.pt Y))).isSome with hE | hE
        · rw [if_pos ⟨hB, hE⟩]
          rw [hB, hE, Bool.true_and, Bool.and_true] at h
          cases hw : j.emb (lb.pt Y) with
          | none => rfl
          | some w => rw [hw] at h; cases h
        · rw [if_neg (fun hc => by rw [hE] at hc; exact Bool.false_ne_true hc.2)]
      · rw [if_neg (fun hc => by rw [hB] at hc; exact Bool.false_ne_true hc.1)]

/-- The encoding of the pull along a prism at each orientation: the child at the content, carried
    by the prism. -/
theorem pull_prism_f (p : Ctor W V) (lb : Retract W) (o : Orient) (v : V) :
    ((pull p.piso lb).codec (M := M)).f o v =
      ((p.out v).bind ((lb.codec (M := M)).f o)).map p.into := by
  cases o using Orient.both
  · show ((pull p.piso lb).codec (M := M)).e v = ((p.out v).bind (lb.codec (M := M)).e).map p.into
    rw [pull_codec_e]
    show (match p.out v with
      | some X => if lb.A X = true then some (p.into (lb.et X)) else none
      | none => none) = _
    cases p.out v with
    | none => rfl
    | some X => cases h : lb.A X <;> simp [h, codec]
  · show ((pull p.piso lb).codec (M := M)).p v = ((p.out v).bind (lb.codec (M := M)).p).map p.into
    rw [pull_codec_p]
    show (match p.out v with
      | some Y => if lb.B Y = true ∧ (some (p.into (lb.et (lb.pt Y)))).isSome = true then
          some (p.into (lb.pt Y)) else none
      | none => none) = _
    cases p.out v with
    | none => rfl
    | some Y => cases h : lb.B Y <;> simp [h, codec]

/-- **The square of the pull along a summand**, at the maps, with no premise and for each `P`:
    the payload map is the encoding of the child. -/
theorem pull_square {member : V → M} (s : Summand W V M member) (P : W → Prop) (lb : Retract W) :
    ((pull s.p.piso lb).codec (M := M)).f =
      (carriedCodec s P fun o => (lb.codec (M := M)).f o).f := by
  funext o v
  exact pull_prism_f s.p lb o v

open pull in
/-- The write domain of the pull along a prism: the content is in the write domain of the child. -/
theorem pull_prism_A (p : Ctor W V) (lb : Retract W) (v : V) :
    (pull p.piso lb).A v = true ↔ ∃ x, v = p.into x ∧ lb.A x = true := by
  show writeDom p.piso lb v = true ↔ _
  cases hv : p.out v with
  | none =>
    have h0 : writeDom p.piso lb v = false := by unfold writeDom; simp only [Ctor.piso, hv]
    rw [h0]
    exact ⟨fun h => (nomatch h), fun ⟨x, hx, _⟩ => by rw [hx, p.out_into] at hv; cases hv⟩
  | some X =>
    have hq : writeDom p.piso lb v = lb.A X := by unfold writeDom; simp [Ctor.piso, hv]
    rw [hq]
    refine ⟨fun h => ⟨X, p.into_out hv, h⟩, fun ⟨x, hx, h⟩ => ?_⟩
    rw [hx, p.out_into] at hv; cases hv; exact h

open pull in
/-- The read domain of the pull along a prism: the content is in the read domain of the child. -/
theorem pull_prism_B (p : Ctor W V) (lb : Retract W) (a : V) :
    (pull p.piso lb).B a = true ↔ ∃ y, a = p.into y ∧ lb.B y = true := by
  show readDom p.piso lb a = true ↔ _
  cases ha : p.out a with
  | none =>
    have h0 : readDom p.piso lb a = false := by unfold readDom; simp only [Ctor.piso, ha]
    rw [h0]
    exact ⟨fun h => (nomatch h), fun ⟨y, hy, _⟩ => by rw [hy, p.out_into] at ha; cases ha⟩
  | some Y =>
    have hq : readDom p.piso lb a = lb.B Y := by unfold readDom; simp [Ctor.piso, ha]
    rw [hq]
    refine ⟨fun h => ⟨Y, p.into_out ha, h⟩, fun ⟨y, hy, h⟩ => ?_⟩
    rw [hy, p.out_into] at ha; cases ha; exact h

end Pull

/-- **The encoding stamped with a member**: the encoding with the member `μ` in place of the top.
    The held set stays the write domain. -/
def stamped (μ : Option M) (r : Retract V) : Codec V M :=
  ⟨(r.codec (M := M)).T, μ, (r.codec (M := M)).f⟩

section Carried
variable {W : Type} {member : V → M}

/-- **The whole square of the pull along a summand**: stamped with the member of the summand, the
    encoding of the pull is `carriedCodec` with the write domain of the child as `P`. -/
theorem pull_carried (s : Summand W V M member) (lb : Retract W) :
    stamped (some s.μ) (pull s.p.piso lb) =
      carriedCodec s (fun x => lb.A x = true) fun o => (lb.codec (M := M)).f o := by
  have hf := pull_square (M := M) s (fun x => lb.A x = true) lb
  exact Codec.ext (funext fun v => propext (pull_prism_A s.p lb v)) rfl
    (congrFun hf Orient.host) (congrFun hf Orient.dual)

/-- **The member of a pull along a summand** is the member of the summand: no child gives it.
    `carriedCodec` stamps the same member for each `P` and each payload map. -/
theorem pull_member (s : Summand W V M member) (lb : Retract W) (P : W → Prop)
    (F : Orient → W → Option W) :
    (stamped (some s.μ) (pull s.p.piso lb)).μ = (carriedCodec s P F).μ := rfl

end Carried

/-! ## `held` at the side `false` -/

variable [DecidableEq V]

/-- **The square of the adapter at the side `false`**: the composite of a retract with the pair of
    an adapter is `through`, where the pair cancels on the values that the retract writes. -/
theorem through_square (r : Retract V) (w : PairAt V)
    (h : IsoCancels (r.codec (M := M)) w.1 w.2) :
    ((comp r (r.ofPair w)).codec (M := M)).f = ((r.codec (M := M)).through w.1 w.2).f := by
  have h1 : ∀ x, r.A (w.1 x) = true → w.2 (w.1 x) = x := fun x hx =>
    h.1 x (by show ((r.codec (M := M)).e (w.1 x)).isSome = true; rw [codec_e_isSome]; exact hx)
  have h2 : ∀ y, r.A y = true → w.1 (w.2 y) = y := fun y hy =>
    h.2 y (by show ((r.codec (M := M)).e y).isSome = true; rw [codec_e_isSome]; exact hy)
  refine f_eq_of_iff (fun x y => codec_e_ofTotal.trans (Iff.trans ?_ through_e.symm))
    (fun x y => codec_p_ofTotal.trans (Iff.trans ?_ through_p.symm))
  · rw [codec_e]
    constructor
    · rintro ⟨h, hy⟩
      have h' : (r.ofPair w).A x = true ∧ r.A ((r.ofPair w).et x) = true :=
        Bool.and_eq_true_iff.mp h
      have hA := h'.2
      have hy' : r.et ((r.ofPair w).et x) = y := hy
      rw [ofPair_et h'.1] at hA hy'
      exact ⟨hA, hy'⟩
    · rintro ⟨hA, hy⟩
      have hpa : (r.ofPair w).A x = true := by simp [ofPair, ofTotal, hA, h1 x hA]
      refine ⟨Bool.and_eq_true_iff.mpr ⟨hpa, ?_⟩, ?_⟩
      · show r.A ((r.ofPair w).et x) = true
        rw [ofPair_et hpa]; exact hA
      · show r.et ((r.ofPair w).et x) = y
        rw [ofPair_et hpa]; exact hy
  · constructor
    · rintro ⟨h, hy⟩
      have h' : (r.B x = true ∧ (r.ofPair w).B (r.pt x) = true) ∧
          r.A ((r.ofPair w).et ((r.ofPair w).pt (r.pt x))) = true :=
        And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h)
      have hy' : (r.ofPair w).pt (r.pt x) = y := hy
      rw [ofPair_pt h'.1.2] at hy'
      exact ⟨r.pt x, codec_p.mpr ⟨h'.1.1, rfl⟩, hy'.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hB, rfl⟩ := codec_p.mp hz
      have hA := pt_A hB
      have hpb : (r.ofPair w).B (r.pt x) = true := by simp [ofPair, ofTotal, hA, h2 _ hA]
      have hpa : (r.ofPair w).A (w.2 (r.pt x)) = true := by simp [ofPair, ofTotal, h2 _ hA, hA]
      refine ⟨?_, ?_⟩
      · show ((r.B x && (r.ofPair w).B (r.pt x)) &&
          r.A ((r.ofPair w).et ((r.ofPair w).pt (r.pt x)))) = true
        rw [ofPair_pt hpb, ofPair_et hpa, h2 _ hA]
        simp [hB, hpb, hA]
      · show (r.ofPair w).pt (r.pt x) = w.2 (r.pt x)
        exact ofPair_pt hpb

/-- **The square of `held` at the side `false`**: the composite of the inner retract with the
    pair of the adapter, restricted to the values that the outer writes, is `held1` at the side
    `false`, under `Obl1` at that side. -/
theorem held1_square {M₁ : Type} (r : Retract V) (P : Codec V M₁) (w : PairAt V)
    {member : V → M} (h : Obl1 member (r.codec (M := M)) false w) :
    (((comp r (r.ofPair w)).restrict fun v => (P.e v).isSome).codec (M := M)).f =
      (held1 false (r.codec (M := M)) P w).f := by
  rw [restrict_square, held1_host]
  have hf := through_square r w h.1
  funext o x
  show (if _ then ((comp r (r.ofPair w)).codec.f o x).bind _ else none) =
    (if _ then (((r.codec (M := M)).through w.1 w.2).f o x).bind _ else none)
  rw [hf]

end Retract

end Calculus.Alg
