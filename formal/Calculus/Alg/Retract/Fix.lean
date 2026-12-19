import Calculus.Alg.Retract.Bound
import Calculus.Alg.Retract.Limit

/-!
# The limit is a fixed point of an operator of the class

For an operator of `Retract.Cls`, the operator at the limit is below the limit
(`Retract.apply_limit_le`), so the limit is a fixed point, and `Retract.limit_fix` states the law
as an equation of the maps of the two encodings.

The continuity needs no property beyond the class. `Retract.cut` is the chain of the stages below a
cut `K`, and of the limit from `K` on. The bounds of the stages (`Retract.stage_A`,
`Retract.stage_B`) bound the cut chain, so `Retract.cls_A` and `Retract.cls_B` apply to it
unchanged: the operator at the limit answers at a value where the operator at a finite stage
answers.
-/

namespace Calculus.Alg

variable {V M : Type}

namespace Retract

/-! ## The cut chain -/

section Cut
variable {F : Retract V → Retract V} {N : V → Nat}
  (hF : Mono F) (hN : Bounded F N) (member : V → M)

/-- **The cut chain**: the stages below the cut `K`, and the limit from `K` on. -/
def cut (K m : Nat) (_ : Unit) : Retract V :=
  if m < K then stage F m else limit hF hN member

/-- Below the cut, the cut chain is the stage. -/
theorem cut_lt {K m : Nat} (h : m < K) (j : Unit) : cut hF hN member K m j = stage F m :=
  if_pos h

/-- From the cut on, the cut chain is the limit. -/
theorem cut_ge {K m : Nat} (h : ¬ m < K) (j : Unit) : cut hF hN member K m j = limit hF hN member :=
  if_neg h

/-- **The cut chain is a chain.** -/
theorem cut_chain (K : Nat) : ∀ n m, n ≤ m → ∀ j : Unit,
    (cut hF hN member K n j).Le (cut hF hN member K m j) := by
  intro n m hnm j
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hF hN member (Nat.lt_of_le_of_lt hnm hm), cut_lt hF hN member hm]
    exact stage_mono hF hnm
  · rw [cut_ge hF hN member (Nat.not_lt.mpr hm)]
    rcases Nat.lt_or_ge n K with hn | hn
    · rw [cut_lt hF hN member hn]; exact stage_le_limit hF hN member n
    · rw [cut_ge hF hN member (Nat.not_lt.mpr hn)]; exact Le.refl _

/-- A value of the write domain of a stage is in the write domain of the cut chain there. -/
theorem cut_of_stage_A {K m : Nat} {w : V} (j : Unit) (h : (stage F m).A w = true) :
    (cut hF hN member K m j).A w = true := by
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hF hN member hm]; exact h
  · rw [cut_ge hF hN member (Nat.not_lt.mpr hm)]; exact (stage_le_limit hF hN member m).A w h

/-- An attribute of the read domain of a stage is in the read domain of the cut chain there. -/
theorem cut_of_stage_B {K m : Nat} {a : V} (j : Unit) (h : (stage F m).B a = true) :
    (cut hF hN member K m j).B a = true := by
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hF hN member hm]; exact h
  · rw [cut_ge hF hN member (Nat.not_lt.mpr hm)]; exact (stage_le_limit hF hN member m).B a h

/-- A value of the write domain of the cut chain is in the write domain of a stage. -/
theorem stage_of_cut_A {K n : Nat} {w : V} {j : Unit} (h : (cut hF hN member K n j).A w = true) :
    ∃ k, (stage F k).A w = true := by
  rcases Nat.lt_or_ge n K with hn | hn
  · rw [cut_lt hF hN member hn] at h; exact ⟨n, h⟩
  · rw [cut_ge hF hN member (Nat.not_lt.mpr hn)] at h; exact ⟨N w, limit_A hF hN member h⟩

/-- An attribute of the read domain of the cut chain is in the read domain of a stage. -/
theorem stage_of_cut_B {K n : Nat} {a : V} {j : Unit} (h : (cut hF hN member K n j).B a = true) :
    ∃ k, (stage F k).B a = true := by
  rcases Nat.lt_or_ge n K with hn | hn
  · rw [cut_lt hF hN member hn] at h; exact ⟨n, h⟩
  · rw [cut_ge hF hN member (Nat.not_lt.mpr hn)] at h; exact ⟨N a, limit_B hF hN member h⟩

end Cut

/-! ## The fixed point at the class -/

section Class
variable {d : V → Nat} {D : Nat} {F : Retract V → Retract V}
  (hC : Cls d D (κ := Unit) true fun s => F (s ()))
  (hF : Mono F) (hN : Bounded F fun v => d v + D + 1) (member : V → M)
include hC

/-- The cut chain is bounded at the write domain at each stage, by the bound of `Retract.stage_A`. -/
theorem cut_boundA (K : Nat) :
    ∀ n (j : Unit), BoundA n (bnd d 0 false) fun m => cut hF hN member K m j := by
  intro n j w hw m hm
  obtain ⟨k, hk⟩ := stage_of_cut_A hF hN member hw
  exact cut_of_stage_A hF hN member j (stage_A D hC k w hk m hm)

/-- The cut chain is bounded at the read domain at each stage, by the bound of `Retract.stage_B`. -/
theorem cut_boundB (K : Nat) :
    ∀ n (j : Unit), BoundB n (bnd d D false) fun m => cut hF hN member K m j := by
  intro n j a ha m hm
  obtain ⟨k, hk⟩ := stage_of_cut_B hF hN member ha
  exact cut_of_stage_B hF hN member j (stage_B D hC k a hk m hm)

/-- **The continuity at the write domain**: the operator at the limit writes `v` only where the
    operator at the stage `d v` writes `v`. `Retract.cls_A` over the cut chain at `d v + 1`. -/
theorem apply_limit_A {v : V} (hv : (F (limit hF hN member)).A v = true) :
    (F (stage F (d v))).A v = true := by
  have h := cls_A (s := cut hF hN member (d v + 1)) (n := d v + 1) (c := 0)
    (cut_chain hF hN member _) (fun j => cut_boundA hC hF hN member _ (d v + 1) j) hC
  have h1 : (F (cut hF hN member (d v + 1) (d v + 1) ())).A v = true := by
    rw [cut_ge hF hN member (Nat.lt_irrefl _) ()]; exact hv
  have h2 : (F (cut hF hN member (d v + 1) (d v) ())).A v = true := h v h1 (d v) (Nat.le_refl _)
  rwa [cut_lt hF hN member (K := d v + 1) (m := d v) (by omega) ()] at h2

/-- **The continuity at the read domain**: the operator at the limit reads `a` only where the
    operator at the stage `d a + D` reads `a`. `Retract.cls_B` over the cut chain at
    `d a + D + 1`. -/
theorem apply_limit_B {a : V} (ha : (F (limit hF hN member)).B a = true) :
    (F (stage F (d a + D))).B a = true := by
  have h := cls_B (s := cut hF hN member (d a + D + 1)) (n := d a + D + 1)
    (cut_chain hF hN member _) (fun n j => cut_boundA hC hF hN member _ n j)
    (fun j => cut_boundB hC hF hN member _ (d a + D + 1) j) hC
  have h1 : (F (cut hF hN member (d a + D + 1) (d a + D + 1) ())).B a = true := by
    rw [cut_ge hF hN member (Nat.lt_irrefl _) ()]; exact ha
  have h2 : (F (cut hF hN member (d a + D + 1) (d a + D) ())).B a = true :=
    h a h1 (d a + D) (Nat.le_refl _)
  rwa [cut_lt hF hN member (K := d a + D + 1) (m := d a + D) (by omega) ()] at h2

/-- **The operator at the limit is below the limit.** With `Retract.limit_le_apply`, the limit is
    a fixed point. -/
theorem apply_limit_le : (F (limit hF hN member)).Le (limit hF hN member) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hF hN member]
    cases o using Orient.both
    · obtain ⟨hA, rfl⟩ := codec_e.mp h
      have hk := apply_limit_A hC hF hN member hA
      have hle := hF _ _ (stage_le_limit hF hN member (d x))
      exact solve_e hF hN (n := d x + 1) (codec_e.mpr ⟨hk, (hle.e x hk).symm⟩)
    · obtain ⟨hB, rfl⟩ := codec_p.mp h
      have hk := apply_limit_B hC hF hN member hB
      have hle := hF _ _ (stage_le_limit hF hN member (d x + D))
      exact solve_p hF hN (n := d x + D + 1) (codec_p.mpr ⟨hk, (hle.p x hk).symm⟩)

/-- **The fixed-point law at the maps**: the encoding of the operator at the limit has the maps of
    the solution. -/
theorem limit_fix :
    ((F (limit hF hN member)).codec (M := M)).f = (solve F (fun v => d v + D + 1) (M := M)).f := by
  rw [← limit_codec_f hF hN member]
  funext o x
  apply Option.ext
  intro y
  exact ⟨fun h => (apply_limit_le hC hF hN member).graph h,
    fun h => (limit_le_apply hF hN member).graph h⟩

end Class

end Retract

end Calculus.Alg
