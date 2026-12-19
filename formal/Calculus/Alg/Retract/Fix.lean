import Calculus.Alg.Retract.Bound
import Calculus.Alg.Retract.Limit

/-!
# The limit is a fixed point of a system of the class

For a system whose entries are operators of `Retract.Cls`, the system at the limit is below the
limit (`Retract.apply_limit_le`), so the limit is a fixed point, and `Retract.limit_fix` states the
law as an equation of the maps of the two encodings, at each entry.

The continuity needs no property beyond the class. `Retract.cut` is the chain of the stages below a
cut `K`, and of the limit from `K` on. The bounds of the stages (`Retract.stage_A`,
`Retract.stage_B`) bound the cut chain, so `Retract.cls_A` and `Retract.cls_B` apply to it
unchanged: the system at the limit answers at a value where the system at a finite stage answers.
-/

namespace Calculus.Alg

variable {V M : Type}

namespace Retract

/-! ## The cut chain -/

section Cut
variable {κ : Type} {Φ : (κ → Retract V) → κ → Retract V} {N : V → Nat}
  (hΦ : ∀ i, MonoFormer fun s => Φ s i) (hN : Bounded Φ N) (member : V → M)

/-- **The cut chain**: the stages below the cut `K`, and the limit from `K` on. -/
def cut (K m : Nat) (j : κ) : Retract V :=
  if m < K then stage Φ m j else limit hΦ hN member j

/-- Below the cut, the cut chain is the stage. -/
theorem cut_lt {K m : Nat} (h : m < K) (j : κ) : cut hΦ hN member K m j = stage Φ m j :=
  if_pos h

/-- From the cut on, the cut chain is the limit. -/
theorem cut_ge {K m : Nat} (h : ¬ m < K) (j : κ) :
    cut hΦ hN member K m j = limit hΦ hN member j :=
  if_neg h

/-- **The cut chain is a chain.** -/
theorem cut_chain (K : Nat) : ∀ n m, n ≤ m → ∀ j : κ,
    (cut hΦ hN member K n j).Le (cut hΦ hN member K m j) := by
  intro n m hnm j
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hΦ hN member (Nat.lt_of_le_of_lt hnm hm), cut_lt hΦ hN member hm]
    exact stage_mono hΦ hnm j
  · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hm)]
    rcases Nat.lt_or_ge n K with hn | hn
    · rw [cut_lt hΦ hN member hn]; exact stage_le_limit hΦ hN member n j
    · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hn)]; exact Le.refl _

/-- A value of the write domain of a stage is in the write domain of the cut chain there. -/
theorem cut_of_stage_A {K m : Nat} {w : V} (j : κ) (h : (stage Φ m j).A w = true) :
    (cut hΦ hN member K m j).A w = true := by
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hΦ hN member hm]; exact h
  · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hm)]; exact (stage_le_limit hΦ hN member m j).A w h

/-- An attribute of the read domain of a stage is in the read domain of the cut chain there. -/
theorem cut_of_stage_B {K m : Nat} {a : V} (j : κ) (h : (stage Φ m j).B a = true) :
    (cut hΦ hN member K m j).B a = true := by
  rcases Nat.lt_or_ge m K with hm | hm
  · rw [cut_lt hΦ hN member hm]; exact h
  · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hm)]; exact (stage_le_limit hΦ hN member m j).B a h

/-- A value of the write domain of the cut chain is in the write domain of a stage. -/
theorem stage_of_cut_A {K n : Nat} {w : V} {j : κ} (h : (cut hΦ hN member K n j).A w = true) :
    ∃ k, (stage Φ k j).A w = true := by
  rcases Nat.lt_or_ge n K with hn | hn
  · rw [cut_lt hΦ hN member hn] at h; exact ⟨n, h⟩
  · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hn)] at h; exact ⟨N w, limit_A hΦ hN member h⟩

/-- An attribute of the read domain of the cut chain is in the read domain of a stage. -/
theorem stage_of_cut_B {K n : Nat} {a : V} {j : κ} (h : (cut hΦ hN member K n j).B a = true) :
    ∃ k, (stage Φ k j).B a = true := by
  rcases Nat.lt_or_ge n K with hn | hn
  · rw [cut_lt hΦ hN member hn] at h; exact ⟨n, h⟩
  · rw [cut_ge hΦ hN member (Nat.not_lt.mpr hn)] at h; exact ⟨N a, limit_B hΦ hN member h⟩

end Cut

/-! ## The fixed point at the class -/

section Class
variable {κ : Type} {d : V → Nat} {D : Nat} {Φ : (κ → Retract V) → κ → Retract V}
  (hC : ∀ i, Cls d D true fun s => Φ s i)
  (hΦ : ∀ i, MonoFormer fun s => Φ s i) (hN : Bounded Φ fun v => d v + D + 1) (member : V → M)
include hC

/-- The cut chain is bounded at the write domain at each stage, by the bound of `Retract.stage_A`. -/
theorem cut_boundA (K : Nat) :
    ∀ n (j : κ), BoundA n (bnd d 0 false) fun m => cut hΦ hN member K m j := by
  intro n j w hw m hm
  obtain ⟨k, hk⟩ := stage_of_cut_A hΦ hN member hw
  exact cut_of_stage_A hΦ hN member j (stage_A D hC k j w hk m hm)

/-- The cut chain is bounded at the read domain at each stage, by the bound of `Retract.stage_B`. -/
theorem cut_boundB (K : Nat) :
    ∀ n (j : κ), BoundB n (bnd d D false) fun m => cut hΦ hN member K m j := by
  intro n j a ha m hm
  obtain ⟨k, hk⟩ := stage_of_cut_B hΦ hN member ha
  exact cut_of_stage_B hΦ hN member j (stage_B D hC k j a hk m hm)

/-- **The continuity at the write domain**: entry `i` of the system at the limit writes `v` only
    where entry `i` at the stage `d v` writes `v`. `Retract.cls_A` over the cut chain at
    `d v + 1`. -/
theorem apply_limit_A {i : κ} {v : V} (hv : (Φ (limit hΦ hN member) i).A v = true) :
    (Φ (stage Φ (d v)) i).A v = true := by
  have h := cls_A (s := cut hΦ hN member (d v + 1)) (n := d v + 1) (c := 0)
    (cut_chain hΦ hN member _) (fun j => cut_boundA hC hΦ hN member _ (d v + 1) j) (hC i)
  have h1 : (Φ (cut hΦ hN member (d v + 1) (d v + 1)) i).A v = true := by
    rw [funext (cut_ge hΦ hN member (Nat.lt_irrefl _))]; exact hv
  have h2 : (Φ (cut hΦ hN member (d v + 1) (d v)) i).A v = true := h v h1 (d v) (Nat.le_refl _)
  rwa [funext (cut_lt hΦ hN member (K := d v + 1) (m := d v) (by omega))] at h2

/-- **The continuity at the read domain**: entry `i` of the system at the limit reads `a` only
    where entry `i` at the stage `d a + D` reads `a`. `Retract.cls_B` over the cut chain at
    `d a + D + 1`. -/
theorem apply_limit_B {i : κ} {a : V} (ha : (Φ (limit hΦ hN member) i).B a = true) :
    (Φ (stage Φ (d a + D)) i).B a = true := by
  have h := cls_B (s := cut hΦ hN member (d a + D + 1)) (n := d a + D + 1)
    (cut_chain hΦ hN member _) (fun n j => cut_boundA hC hΦ hN member _ n j)
    (fun j => cut_boundB hC hΦ hN member _ (d a + D + 1) j) (hC i)
  have h1 : (Φ (cut hΦ hN member (d a + D + 1) (d a + D + 1)) i).B a = true := by
    rw [funext (cut_ge hΦ hN member (Nat.lt_irrefl _))]; exact ha
  have h2 : (Φ (cut hΦ hN member (d a + D + 1) (d a + D)) i).B a = true :=
    h a h1 (d a + D) (Nat.le_refl _)
  rwa [funext (cut_lt hΦ hN member (K := d a + D + 1) (m := d a + D) (by omega))] at h2

/-- **The system at the limit is below the limit**, at each entry. With `Retract.limit_le_apply`,
    the limit is a fixed point. -/
theorem apply_limit_le (i : κ) : (Φ (limit hΦ hN member) i).Le (limit hΦ hN member i) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hΦ hN member]
    cases o using Orient.both
    · obtain ⟨hA, rfl⟩ := codec_e.mp h
      have hk := apply_limit_A hC hΦ hN member hA
      have hle := hΦ i _ _ (stage_le_limit hΦ hN member (d x))
      exact solve_e hΦ hN (n := d x + 1) (codec_e.mpr ⟨hk, (hle.e x hk).symm⟩)
    · obtain ⟨hB, rfl⟩ := codec_p.mp h
      have hk := apply_limit_B hC hΦ hN member hB
      have hle := hΦ i _ _ (stage_le_limit hΦ hN member (d x + D))
      exact solve_p hΦ hN (n := d x + D + 1) (codec_p.mpr ⟨hk, (hle.p x hk).symm⟩)

/-- **The fixed-point law at the maps**, at each entry: the encoding of the system at the limit has
    the maps of the solution. -/
theorem limit_fix (i : κ) :
    ((Φ (limit hΦ hN member) i).codec (M := M)).f =
      (solve Φ (fun v => d v + D + 1) i (M := M)).f := by
  rw [← limit_codec_f hΦ hN member]
  funext o x
  apply Option.ext
  intro y
  exact ⟨fun h => (apply_limit_le hC hΦ hN member i).graph h,
    fun h => (limit_le_apply hΦ hN member i).graph h⟩

end Class

end Retract

end Calculus.Alg
