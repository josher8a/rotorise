import Calculus.Alg.Retract.Primitives

/-!
# The class of operators on retracts, and the bound of a scope

A family is a map from the index of a stage to a retract. A system of entries `κ` has the stages
`Retract.stages`, the iterates of the system on the empty retracts. `Retract.Cls` holds the
families that the primitives build from the entries of the stages. The flag of a family says that
each entry sits under a guarded former, a former that reads its children below the depth of the
value (`Retract.Guarded`). The list, the tuple and the object are guarded formers; their proofs
need the carrier, and sit with the carrier.

* `Retract.cls_A` and `Retract.cls_B`: one primitive at a time, a family of the class keeps a value
  of a domain at each later stage past the bound `Retract.bnd`. A guard takes one stage off.
* `Retract.stages_A` and `Retract.stages_B`: the bound of a system whose entries are guarded,
  `d v + 1` for the write domain, and `d v + D + 1` for the read domain. `D` bounds the depth of a
  value that a guarded former reads at a fixed place, such as the constant of a fill, and the depth
  that a reader adds.
* `Retract.bounded_of_cls`: an operator of the class is `Retract.Bounded` at `d v + D + 1`, the
  premise of `Retract.solve`.

The bound needs no monotonicity of the operator. The two restrictions need a stable map of their
child (`Retract.StableRead`, `Retract.StableWrite`), and a chain has both.
-/

namespace Calculus.Alg

variable {V : Type}

namespace Retract

/-! ## Stable maps of a family -/

/-- **A stable read**: where two stages of the family read an attribute, they read one value. -/
def StableRead (t : Nat → Retract V) : Prop :=
  ∀ n m a, (t n).B a = true → (t m).B a = true → (t m).pt a = (t n).pt a

/-- **A stable write**: where two stages of the family write a value, they write one attribute. -/
def StableWrite (t : Nat → Retract V) : Prop :=
  ∀ n m v, (t n).A v = true → (t m).A v = true → (t m).et v = (t n).et v

/-- A chain has a stable read. -/
theorem stableRead_of_chain {t : Nat → Retract V} (h : ∀ n m, n ≤ m → (t n).Le (t m)) :
    StableRead t := fun n m a hn hm => by
  rcases Nat.le_total n m with hnm | hmn
  · exact (h n m hnm).p a hn
  · exact ((h m n hmn).p a hm).symm

/-- A chain has a stable write. -/
theorem stableWrite_of_chain {t : Nat → Retract V} (h : ∀ n m, n ≤ m → (t n).Le (t m)) :
    StableWrite t := fun n m v hn hm => by
  rcases Nat.le_total n m with hnm | hmn
  · exact (h n m hnm).e v hn
  · exact ((h m n hmn).e v hm).symm

/-! ## The bound of a family -/

/-- **The bound of the write domain** of a family at stage `n`: a value of the write domain of
    stage `n` is a value of the write domain of each stage from `N v` on. -/
def BoundA (n : Nat) (N : V → Nat) (t : Nat → Retract V) : Prop :=
  ∀ v, (t n).A v = true → ∀ m, N v ≤ m → (t m).A v = true

/-- **The bound of the read domain** of a family at stage `n`. -/
def BoundB (n : Nat) (N : V → Nat) (t : Nat → Retract V) : Prop :=
  ∀ a, (t n).B a = true → ∀ m, N a ≤ m → (t m).B a = true

/-- The bound of a family: the depth, the constant `c`, and one more stage where the family is
    not guarded. -/
def bnd (d : V → Nat) (c : Nat) (g : Bool) (v : V) : Nat := d v + c + cond g 0 1

/-- The bound is at most one stage above the depth and the constant. -/
theorem bnd_le (d : V → Nat) : ∀ (c : Nat) (g : Bool) (v : V), bnd d c g v ≤ d v + c + 1
  | _, true, _ => Nat.le_succ _
  | _, false, _ => Nat.le_refl _

/-- The bound of a join is above the bound of its first arm. -/
theorem bnd_and_l (d : V → Nat) (c : Nat) (g₁ g₂ : Bool) (v : V) :
    bnd d c g₁ v ≤ bnd d c (g₁ && g₂) v := by
  cases g₁ <;> cases g₂ <;> simp [bnd]

/-- The bound of a join is above the bound of its second arm. -/
theorem bnd_and_r (d : V → Nat) (c : Nat) (g₁ g₂ : Bool) (v : V) :
    bnd d c g₂ v ≤ bnd d c (g₁ && g₂) v := by
  cases g₁ <;> cases g₂ <;> simp [bnd]

/-! ## The class -/

/-- **A guarded former** of children `ι`: the write domain at `v` reads the write domains of the
    children only at values of a smaller depth. The read domain at `a` reads the read domains of
    the children only below the depth of `a`, and their write domains only below the depth of `a`
    plus `D`. -/
structure Guarded (d : V → Nat) (D : Nat) {ι : Type} (G : (ι → Retract V) → Retract V) :
    Prop where
  A : ∀ rs rs' v, (∀ i w, d w < d v → (rs i).A w = true → (rs' i).A w = true) →
    (G rs).A v = true → (G rs').A v = true
  B : ∀ rs rs' a, (∀ i w, d w < d a → (rs i).B w = true → (rs' i).B w = true) →
    (∀ i w, d w < d a + D → (rs i).A w = true → (rs' i).A w = true) →
    (G rs).B a = true → (G rs').B a = true

/-- **The class of the families** that the primitives build from the entries `s` of a system. The
    flag says that each entry sits under a guarded former. `D` bounds the depth that a guarded
    former reads at a fixed place, and the depth that a reader adds. -/
inductive Cls (d : V → Nat) (D : Nat) {κ : Type} (s : Nat → κ → Retract V) :
    Bool → (Nat → Retract V) → Prop where
  | ref (j : κ) : Cls d D s false fun m => s m j
  | const (r : Retract V) : Cls d D s true fun _ => r
  | guard {ι : Type} (G : (ι → Retract V) → Retract V) (hG : Guarded d D G) {g : ι → Bool}
      {t : ι → Nat → Retract V} (ht : ∀ i, Cls d D s (g i) (t i)) :
      Cls d D s true fun m => G fun i => t i m
  | join {g₁ g₂ : Bool} {t₁ t₂ : Nat → Retract V} (hR : ∀ m, ReadAgree (t₁ m) (t₂ m)) :
      Cls d D s g₁ t₁ → Cls d D s g₂ t₂ → Cls d D s (g₁ && g₂) fun m => join (t₁ m) (t₂ m) (hR m)
  | restrict {g : Bool} {t : Nat → Retract V} (q : V → Bool) : StableRead t → Cls d D s g t →
      Cls d D s g fun m => (t m).restrict q
  | corestrict {g : Bool} {t : Nat → Retract V} (q : V → Bool) : StableWrite t → StableRead t →
      Cls d D s g t → Cls d D s g fun m => (t m).corestrict q
  | extendRead {g : Bool} {t : Nat → Retract V} (rd : Reader V)
      (hrd : ∀ a v, rd a = some v → d v ≤ d a + D) : Cls d D s g t →
      Cls d D s g fun m => (t m).extendRead rd

variable {d : V → Nat} {κ : Type} {s : Nat → κ → Retract V}

/-- **The write domain, one primitive at a time**: if the entries are bounded by `bnd d c false`
    at stage `n`, a family of the class is bounded by `bnd d c g`. A guard takes one stage off. -/
theorem cls_A {D c n : Nat} (hs : ∀ j, BoundA n (bnd d c false) fun m => s m j) {g : Bool}
    {t : Nat → Retract V} (h : Cls d D s g t) : BoundA n (bnd d c g) t := by
  induction h with
  | ref j => exact hs j
  | const _ => intro v hv _ _; exact hv
  | @guard ι G hG g t _ ih =>
    intro v hv m hm
    have hm' : d v + c ≤ m := hm
    refine hG.A (fun i => t i n) (fun i => t i m) v (fun i w hw hA => ?_) hv
    have := bnd_le d c (g i) w
    exact ih i w hA m (by omega)
  | @join g₁ g₂ t₁ t₂ hR _ _ ih₁ ih₂ =>
    intro v hv m hm
    have hv' : ((t₁ n).A v || (t₂ n).A v) = true := hv
    show ((t₁ m).A v || (t₂ m).A v) = true
    rcases Bool.or_eq_true_iff.mp hv' with h | h
    · rw [ih₁ v h m ((bnd_and_l d c g₁ g₂ v).trans hm)]; rfl
    · rw [ih₂ v h m ((bnd_and_r d c g₁ g₂ v).trans hm)]; simp
  | @restrict g t q _ _ ih =>
    intro v hv m hm
    have hv' : ((t n).A v && q v) = true := hv
    show ((t m).A v && q v) = true
    obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv'
    exact Bool.and_eq_true_iff.mpr ⟨ih v hA m hm, hq⟩
  | @corestrict g t q he _ _ ih =>
    intro v hv m hm
    have hv' : ((t n).A v && q ((t n).et v)) = true := hv
    show ((t m).A v && q ((t m).et v)) = true
    obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv'
    have hAm := ih v hA m hm
    exact Bool.and_eq_true_iff.mpr ⟨hAm, by rw [he n m v hA hAm]; exact hq⟩
  | extendRead _ _ _ ih => exact ih

/-- **The read domain, one primitive at a time**: the entries bounded at the read domain by
    `bnd d D false` at stage `n`, and at the write domain by `bnd d 0 false` at each stage. A
    guarded former and a reader read a write domain at the bound of the write domain. -/
theorem cls_B {D n : Nat} (hA : ∀ n j, BoundA n (bnd d 0 false) fun m => s m j)
    (hs : ∀ j, BoundB n (bnd d D false) fun m => s m j) {g : Bool} {t : Nat → Retract V}
    (h : Cls d D s g t) : BoundB n (bnd d D g) t := by
  induction h with
  | ref j => exact hs j
  | const _ => intro a ha _ _; exact ha
  | @guard ι G hG g t ht ih =>
    intro a ha m hm
    have hm' : d a + D ≤ m := hm
    refine hG.B (fun i => t i n) (fun i => t i m) a (fun i w hw hB => ?_) (fun i w hw hAw => ?_) ha
    · have := bnd_le d D (g i) w
      exact ih i w hB m (by omega)
    · have := bnd_le d 0 (g i) w
      exact cls_A (hA n) (ht i) w hAw m (by omega)
  | @join g₁ g₂ t₁ t₂ hR _ _ ih₁ ih₂ =>
    intro a ha m hm
    have ha' : ((t₁ n).B a || (t₂ n).B a) = true := ha
    show ((t₁ m).B a || (t₂ m).B a) = true
    rcases Bool.or_eq_true_iff.mp ha' with h | h
    · rw [ih₁ a h m ((bnd_and_l d D g₁ g₂ a).trans hm)]; rfl
    · rw [ih₂ a h m ((bnd_and_r d D g₁ g₂ a).trans hm)]; simp
  | @restrict g t q hp _ ih =>
    intro a ha m hm
    have ha' : ((t n).B a && q ((t n).pt a)) = true := ha
    show ((t m).B a && q ((t m).pt a)) = true
    obtain ⟨hB, hq⟩ := Bool.and_eq_true_iff.mp ha'
    have hBm := ih a hB m hm
    exact Bool.and_eq_true_iff.mpr ⟨hBm, by rw [hp n m a hB hBm]; exact hq⟩
  | @corestrict g t q he hp _ ih =>
    intro a ha m hm
    have ha' : ((t n).B a && q a && q ((t n).et ((t n).pt a))) = true := ha
    show ((t m).B a && q a && q ((t m).et ((t m).pt a))) = true
    obtain ⟨⟨hB, hq⟩, hq'⟩ :=
      And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha')
    have hBm := ih a hB m hm
    have hpt := hp n m a hB hBm
    have het := he n m ((t n).pt a) (pt_A hB) (by rw [← hpt]; exact pt_A hBm)
    simp only [hBm, hq, hpt, het, hq', Bool.and_self]
  | @extendRead g t rd hrd ht ih =>
    intro a ha m hm
    have ha' : ((t n).B a || (t n).extra rd a) = true := ha
    show ((t m).B a || (t m).extra rd a) = true
    rcases Bool.or_eq_true_iff.mp ha' with hB | hx
    · rw [ih a hB m hm]; rfl
    · obtain ⟨-, v, hrv, hAv⟩ := extra_some hx
      have hd := hrd a v hrv
      have hAm := cls_A (hA n) ht v hAv m (by
        have : bnd d 0 g v ≤ bnd d D g a := by cases g <;> simp [bnd] <;> omega
        exact this.trans hm)
      cases hBm : (t m).B a
      · unfold extra; rw [hrv]; simp [hAm, hBm]
      · rfl

/-! ## The bound of a system -/

/-- **The stages of a system** of entries `κ`: the iterates of the system on the empty
    retracts. -/
def stages (Φ : (κ → Retract V) → κ → Retract V) : Nat → κ → Retract V
  | 0 => fun _ => empty
  | n + 1 => Φ (stages Φ n)

/-- **The bound of the write domain of a system** whose entries are guarded: `d v + 1`. -/
theorem stages_A (Φ : (κ → Retract V) → κ → Retract V) (D : Nat)
    (hΦ : ∀ i, Cls d D (stages Φ) true fun m => Φ (stages Φ m) i) :
    ∀ n i, BoundA n (bnd d 0 false) fun m => stages Φ m i
  | 0, _ => fun _ hv => absurd hv Bool.false_ne_true
  | n + 1, i => by
    intro v hv m hm
    have h := cls_A (stages_A Φ D hΦ n) (hΦ i) v hv
    have hm' : d v + 0 + 1 ≤ m := hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact h m' (by show d v + 0 + 0 ≤ m'; omega)

/-- **The bound of the read domain of a system** whose entries are guarded: `d v + D + 1`. -/
theorem stages_B (Φ : (κ → Retract V) → κ → Retract V) (D : Nat)
    (hΦ : ∀ i, Cls d D (stages Φ) true fun m => Φ (stages Φ m) i) :
    ∀ n i, BoundB n (bnd d D false) fun m => stages Φ m i
  | 0, _ => fun _ ha => absurd ha Bool.false_ne_true
  | n + 1, i => by
    intro a ha m hm
    have h := cls_B (stages_A Φ D hΦ) (stages_B Φ D hΦ n) (hΦ i) a ha
    have hm' : d a + D + 1 ≤ m := hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact h m' (by show d a + D + 0 ≤ m'; omega)

/-! ## The bound of one operator -/

/-- The stages of one operator are the stages of the system of one entry. -/
theorem stages_unit (F : Retract V → Retract V) :
    stages (fun b (_ : Unit) => F (b ())) = fun m _ => stage F m := by
  funext m u
  induction m with
  | zero => rfl
  | succ m ih => show F (stages _ m ()) = F (stage F m); rw [ih]

/-- **An operator of the class is bounded** at `d v + D + 1`: each value of a domain of a stage
    is in the same domain at that stage. This is the premise of `Retract.solve`. -/
theorem bounded_of_cls {F : Retract V → Retract V} {D : Nat}
    (hF : Cls d D (fun m (_ : Unit) => stage F m) true fun m => F (stage F m)) :
    Bounded F fun v => d v + D + 1 := by
  have hΦ : ∀ i, Cls d D (stages fun b (_ : Unit) => F (b ())) true
      fun m => (fun b (_ : Unit) => F (b ())) (stages (fun b (_ : Unit) => F (b ())) m) i := by
    rw [stages_unit]; exact fun _ => hF
  intro n v
  have hA := stages_A _ D hΦ n () v
  have hB := stages_B _ D hΦ n () v
  rw [stages_unit] at hA hB
  exact ⟨fun h => hA h _ (by show d v + 0 + 1 ≤ d v + D + 1; omega),
    fun h => hB h _ (Nat.le_refl _)⟩

end Retract

end Calculus.Alg
