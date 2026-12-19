import Calculus.Alg.Retract.Primitives

/-!
# The class of operators on retracts, and the bound of a scope

An operator reads an environment of entries `κ` and gives a retract. `Retract.Cls` holds the
operators that the primitives build from the entries. The flag of an operator says that each entry
sits under a contractive former, a former whose domain at a value reads its children only below the
depth of the value (`Retract.Contractive`). The list and the object are guarded formers
(`Retract.Guarded`), and a guarded former is contractive. The set is contractive and not guarded.
The proofs of the formers need the carrier, and sit with the carrier.

* `Retract.cls_mono`: an operator of the class is monotone in its environment.
* `Retract.cls_A` and `Retract.cls_B`: over a chain of environments, an operator of the class keeps
  a value of a domain at each later stage past the bound `Retract.bnd`. A former takes one stage
  off.
* `Retract.bounded_of_cls`: one derivation gives `Retract.Mono` and `Retract.Bounded` at
  `d v + D + 1`, the two premises of `Retract.solve`. `D` bounds the depth of a value that a former
  reads at a fixed place, such as the constant of a fill, and the depth that a reader adds.
* `Retract.waitDeep_not_bounded`: a monotone operator need not be bounded, so the bound is a fact
  of the class.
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

/-! ## The formers -/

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

/-- **A contractive former** of children `ι`: the property `Retract.Guarded` asked only of
    children `rs'` below `rs` in `Retract.Le`. The former is the guard that makes the unfolding
    productive, in the order of the retracts: its domain at a value waits on no child at the same
    depth. -/
structure Contractive (d : V → Nat) (D : Nat) {ι : Type} (G : (ι → Retract V) → Retract V) :
    Prop where
  A : ∀ rs rs' v, (∀ i, (rs' i).Le (rs i)) →
    (∀ i w, d w < d v → (rs i).A w = true → (rs' i).A w = true) →
    (G rs).A v = true → (G rs').A v = true
  B : ∀ rs rs' a, (∀ i, (rs' i).Le (rs i)) →
    (∀ i w, d w < d a → (rs i).B w = true → (rs' i).B w = true) →
    (∀ i w, d w < d a + D → (rs i).A w = true → (rs' i).A w = true) →
    (G rs).B a = true → (G rs').B a = true

/-- A guarded former is contractive. -/
theorem contractive_of_guarded {d : V → Nat} {D : Nat} {ι : Type}
    {G : (ι → Retract V) → Retract V} (h : Guarded d D G) : Contractive d D G :=
  ⟨fun rs rs' v _ hA hv => h.A rs rs' v hA hv, fun rs rs' a _ hB hA ha => h.B rs rs' a hB hA ha⟩

/-- **A monotone former**: children below in `Retract.Le` give a retract below. -/
def MonoFormer {ι : Type} (G : (ι → Retract V) → Retract V) : Prop :=
  ∀ rs rs', (∀ i, (rs i).Le (rs' i)) → (G rs).Le (G rs')

/-! ## The class -/

/-- **The class of the operators** that the primitives build from the entries `κ`. The flag says
    that each entry sits under a contractive former. The join asks the read agreement and the
    write agreement at each environment, and the reader asks that its extra attributes stay out of
    the read domain at each environment above. -/
inductive Cls (d : V → Nat) (D : Nat) {κ : Type} :
    Bool → ((κ → Retract V) → Retract V) → Prop where
  | ref (j : κ) : Cls d D false fun s => s j
  | const (r : Retract V) : Cls d D true fun _ => r
  | guard {ι : Type} (G : (ι → Retract V) → Retract V) (hG : Contractive d D G)
      (hM : MonoFormer G) {g : ι → Bool} {E : ι → (κ → Retract V) → Retract V}
      (hE : ∀ i, Cls d D (g i) (E i)) : Cls d D true fun s => G fun i => E i s
  | join {g₁ g₂ : Bool} {E₁ E₂ : (κ → Retract V) → Retract V}
      (hR : ∀ s, ReadAgree (E₁ s) (E₂ s)) (hW : ∀ s, WriteAgree (E₁ s) (E₂ s)) :
      Cls d D g₁ E₁ → Cls d D g₂ E₂ → Cls d D (g₁ && g₂) fun s => join (E₁ s) (E₂ s) (hR s)
  | restrict {g : Bool} {E : (κ → Retract V) → Retract V} (q : V → Bool) : Cls d D g E →
      Cls d D g fun s => (E s).restrict q
  | corestrict {g : Bool} {E : (κ → Retract V) → Retract V} (q : V → Bool) : Cls d D g E →
      Cls d D g fun s => (E s).corestrict q
  | extendRead {g : Bool} {E : (κ → Retract V) → Retract V} (rd : Reader V)
      (hrd : ∀ a v, rd a = some v → d v ≤ d a + D)
      (hdis : ∀ s s', (∀ j, (s j).Le (s' j)) → ∀ a, (E s).extra rd a = true → (E s').B a = false) :
      Cls d D g E → Cls d D g fun s => (E s).extendRead rd

variable {d : V → Nat} {κ : Type}

/-- **An operator of the class is monotone** in its environment. -/
theorem cls_mono {D : Nat} {g : Bool} {E : (κ → Retract V) → Retract V} (h : Cls d D g E) :
    MonoFormer E := by
  induction h with
  | ref j => exact fun _ _ h => h j
  | const r => exact fun _ _ _ => Le.refl r
  | guard G _ hM _ ih => exact fun s s' h => hM _ _ fun i => ih i s s' h
  | join _ hW _ _ ih₁ ih₂ => exact fun s s' h => join_mono (ih₁ s s' h) (ih₂ s s' h) (hW s')
  | restrict q _ ih => exact fun s s' h => restrict_mono q _ _ (ih s s' h)
  | corestrict q _ ih => exact fun s s' h => corestrict_mono q _ _ (ih s s' h)
  | extendRead rd _ hdis _ ih => exact fun s s' h => extendRead_mono rd (ih s s' h) (hdis s s' h)

/-- An operator of the class maps a chain of environments to a chain. -/
theorem cls_chain {D : Nat} {s : Nat → κ → Retract V}
    (hs : ∀ n m, n ≤ m → ∀ j, (s n j).Le (s m j)) {g : Bool} {E : (κ → Retract V) → Retract V}
    (h : Cls d D g E) : ∀ n m, n ≤ m → (E (s n)).Le (E (s m)) :=
  fun n m hnm => cls_mono h _ _ (hs n m hnm)

/-- **The write domain, one primitive at a time**: over a chain of environments whose entries are
    bounded by `bnd d c false` at stage `n`, an operator of the class is bounded by `bnd d c g`. A
    former takes one stage off. -/
theorem cls_A {D c n : Nat} {s : Nat → κ → Retract V}
    (hs : ∀ n m, n ≤ m → ∀ j, (s n j).Le (s m j))
    (hb : ∀ j, BoundA n (bnd d c false) fun m => s m j) {g : Bool}
    {E : (κ → Retract V) → Retract V} (h : Cls d D g E) :
    BoundA n (bnd d c g) fun m => E (s m) := by
  induction h with
  | ref j => exact hb j
  | const _ => intro v hv _ _; exact hv
  | @guard ι G hG hM g E hE ih =>
    intro v hv m hm
    have hm' : d v + c ≤ m := hm
    rcases Nat.le_total n m with hnm | hmn
    · exact (hM _ _ fun i => cls_chain hs (hE i) n m hnm).A v hv
    · refine hG.A (fun i => E i (s n)) (fun i => E i (s m)) v
        (fun i => cls_chain hs (hE i) m n hmn) (fun i w hw hA => ?_) hv
      have := bnd_le d c (g i) w
      exact ih i w hA m (by omega)
  | @join g₁ g₂ E₁ E₂ hR _ _ _ ih₁ ih₂ =>
    intro v hv m hm
    have hv' : ((E₁ (s n)).A v || (E₂ (s n)).A v) = true := hv
    show ((E₁ (s m)).A v || (E₂ (s m)).A v) = true
    rcases Bool.or_eq_true_iff.mp hv' with h | h
    · rw [ih₁ v h m ((bnd_and_l d c g₁ g₂ v).trans hm)]; rfl
    · rw [ih₂ v h m ((bnd_and_r d c g₁ g₂ v).trans hm)]; simp
  | @restrict g E q _ ih =>
    intro v hv m hm
    have hv' : ((E (s n)).A v && q v) = true := hv
    show ((E (s m)).A v && q v) = true
    obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv'
    exact Bool.and_eq_true_iff.mpr ⟨ih v hA m hm, hq⟩
  | @corestrict g E q hE ih =>
    intro v hv m hm
    have he := stableWrite_of_chain (cls_chain hs hE)
    have hv' : ((E (s n)).A v && q ((E (s n)).et v)) = true := hv
    show ((E (s m)).A v && q ((E (s m)).et v)) = true
    obtain ⟨hA, hq⟩ := Bool.and_eq_true_iff.mp hv'
    have hAm := ih v hA m hm
    exact Bool.and_eq_true_iff.mpr ⟨hAm, by rw [he n m v hA hAm]; exact hq⟩
  | extendRead _ _ _ _ ih => exact ih

/-- **The read domain, one primitive at a time**: over a chain of environments whose entries are
    bounded at the read domain by `bnd d D false` at stage `n`, and at the write domain by
    `bnd d 0 false` at each stage. A former and a reader read a write domain at the bound of the
    write domain. -/
theorem cls_B {D n : Nat} {s : Nat → κ → Retract V}
    (hs : ∀ n m, n ≤ m → ∀ j, (s n j).Le (s m j))
    (hA : ∀ n j, BoundA n (bnd d 0 false) fun m => s m j)
    (hb : ∀ j, BoundB n (bnd d D false) fun m => s m j) {g : Bool}
    {E : (κ → Retract V) → Retract V} (h : Cls d D g E) :
    BoundB n (bnd d D g) fun m => E (s m) := by
  induction h with
  | ref j => exact hb j
  | const _ => intro a ha _ _; exact ha
  | @guard ι G hG hM g E hE ih =>
    intro a ha m hm
    have hm' : d a + D ≤ m := hm
    rcases Nat.le_total n m with hnm | hmn
    · exact (hM _ _ fun i => cls_chain hs (hE i) n m hnm).B a ha
    · refine hG.B (fun i => E i (s n)) (fun i => E i (s m)) a
        (fun i => cls_chain hs (hE i) m n hmn) (fun i w hw hB => ?_) (fun i w hw hAw => ?_) ha
      · have := bnd_le d D (g i) w
        exact ih i w hB m (by omega)
      · have := bnd_le d 0 (g i) w
        exact cls_A hs (hA n) (hE i) w hAw m (by omega)
  | @join g₁ g₂ E₁ E₂ hR _ _ _ ih₁ ih₂ =>
    intro a ha m hm
    have ha' : ((E₁ (s n)).B a || (E₂ (s n)).B a) = true := ha
    show ((E₁ (s m)).B a || (E₂ (s m)).B a) = true
    rcases Bool.or_eq_true_iff.mp ha' with h | h
    · rw [ih₁ a h m ((bnd_and_l d D g₁ g₂ a).trans hm)]; rfl
    · rw [ih₂ a h m ((bnd_and_r d D g₁ g₂ a).trans hm)]; simp
  | @restrict g E q hE ih =>
    intro a ha m hm
    have hp := stableRead_of_chain (cls_chain hs hE)
    have ha' : ((E (s n)).B a && q ((E (s n)).pt a)) = true := ha
    show ((E (s m)).B a && q ((E (s m)).pt a)) = true
    obtain ⟨hB, hq⟩ := Bool.and_eq_true_iff.mp ha'
    have hBm := ih a hB m hm
    exact Bool.and_eq_true_iff.mpr ⟨hBm, by rw [hp n m a hB hBm]; exact hq⟩
  | @corestrict g E q hE ih =>
    intro a ha m hm
    have he := stableWrite_of_chain (cls_chain hs hE)
    have hp := stableRead_of_chain (cls_chain hs hE)
    have ha' : ((E (s n)).B a && q a && q ((E (s n)).et ((E (s n)).pt a))) = true := ha
    show ((E (s m)).B a && q a && q ((E (s m)).et ((E (s m)).pt a))) = true
    obtain ⟨⟨hB, hq⟩, hq'⟩ :=
      And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha')
    have hBm := ih a hB m hm
    have hpt := hp n m a hB hBm
    have het := he n m ((E (s n)).pt a) (pt_A hB) (by rw [← hpt]; exact pt_A hBm)
    simp only [hBm, hq, hpt, het, hq', Bool.and_self]
  | @extendRead g E rd hrd _ hE ih =>
    intro a ha m hm
    have ha' : ((E (s n)).B a || (E (s n)).extra rd a) = true := ha
    show ((E (s m)).B a || (E (s m)).extra rd a) = true
    rcases Bool.or_eq_true_iff.mp ha' with hB | hx
    · rw [ih a hB m hm]; rfl
    · obtain ⟨-, v, hrv, hAv⟩ := extra_some hx
      have hd := hrd a v hrv
      have hAm := cls_A hs (hA n) hE v hAv m (by
        have : bnd d 0 g v ≤ bnd d D g a := by cases g <;> simp [bnd] <;> omega
        exact this.trans hm)
      cases hBm : (E (s m)).B a
      · unfold extra; rw [hrv]; simp [hAm, hBm]
      · rfl

/-! ## The bound of one operator -/

/-- **The bound of the write domain of the stages** of an operator whose entry is guarded:
    `d v + 1`. -/
theorem stage_A {F : Retract V → Retract V} (D : Nat)
    (hF : Cls d D (κ := Unit) true fun s => F (s ())) :
    ∀ n, BoundA n (bnd d 0 false) fun m => stage F m
  | 0 => fun _ hv => absurd hv Bool.false_ne_true
  | n + 1 => by
    intro v hv m hm
    have hs : ∀ n m, n ≤ m → ∀ _ : Unit, (stage F n).Le (stage F m) :=
      fun _ _ h _ => stage_mono (fun r r' h => cls_mono hF (fun _ => r) (fun _ => r') fun _ => h) h
    have h := cls_A (s := fun m _ => stage F m) hs (fun _ => stage_A D hF n) hF v hv
    have hm' : d v + 0 + 1 ≤ m := hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact h m' (by show d v + 0 + 0 ≤ m'; omega)

/-- **The bound of the read domain of the stages** of an operator whose entry is guarded:
    `d v + D + 1`. -/
theorem stage_B {F : Retract V → Retract V} (D : Nat)
    (hF : Cls d D (κ := Unit) true fun s => F (s ())) :
    ∀ n, BoundB n (bnd d D false) fun m => stage F m
  | 0 => fun _ ha => absurd ha Bool.false_ne_true
  | n + 1 => by
    intro a ha m hm
    have hs : ∀ n m, n ≤ m → ∀ _ : Unit, (stage F n).Le (stage F m) :=
      fun _ _ h _ => stage_mono (fun r r' h => cls_mono hF (fun _ => r) (fun _ => r') fun _ => h) h
    have h := cls_B (s := fun m _ => stage F m) hs (fun n _ => stage_A D hF n)
      (fun _ => stage_B D hF n) hF a ha
    have hm' : d a + D + 1 ≤ m := hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact h m' (by show d a + D + 0 ≤ m'; omega)

/-- **One derivation gives both premises of `Retract.solve`**: an operator of the class is
    monotone and bounded at `d v + D + 1`. -/
theorem bounded_of_cls {F : Retract V → Retract V} {D : Nat}
    (hF : Cls d D (κ := Unit) true fun s => F (s ())) :
    Mono F ∧ Bounded F fun v => d v + D + 1 :=
  ⟨fun r r' h => cls_mono hF (fun _ => r) (fun _ => r') fun _ => h, fun n v =>
    ⟨fun h => stage_A D hF n v h _ (by show d v + 0 + 1 ≤ d v + D + 1; omega),
      fun h => stage_B D hF n v h _ (Nat.le_refl _)⟩⟩

/-! ## A monotone operator with no bound -/

/-- The test of `Retract.waitDeep`: the child reads `105` to the value `0`. -/
def reads105 (r : Retract Nat) : Bool := r.B 105 && r.pt 105 == 0

/-- **An operator that waits on a deep read**, at the depth of a number as the number: the value
    `1` waits on the read of the attribute `105`, whose read value `0` is shallow, and the attribute
    `a > 100` waits on the read of `a - 1`. -/
def waitDeep (r : Retract Nat) : Retract Nat :=
  ofTotal (fun v => v == 0 || (v == 1 && reads105 r))
    (fun a => (decide (100 ≤ a) && (a == 100 || (r.B (a - 1) && r.pt (a - 1) == 0))) ||
      (a == 1 && reads105 r))
    (fun v => if v = 0 then 100 else v) (fun a => if 100 ≤ a then 0 else a)
    (fun v h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [beq_iff_eq.mp h]; rfl
      · obtain ⟨h1, hc⟩ := Bool.and_eq_true_iff.mp h
        rw [beq_iff_eq.mp h1]
        show ((decide (100 ≤ 1) && _) || ((1 : Nat) == 1 && reads105 r)) = true
        rw [hc]; rfl)
    (fun a h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.mp h
        rw [if_pos (of_decide_eq_true h1)]; rfl
      · obtain ⟨h1, hc⟩ := Bool.and_eq_true_iff.mp h
        rw [beq_iff_eq.mp h1]
        show ((1 : Nat) == 0 || ((1 : Nat) == 1 && reads105 r)) = true
        rw [hc]; rfl)
    (fun v h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [beq_iff_eq.mp h]; rfl
      · obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.mp h
        rw [beq_iff_eq.mp h1]; rfl)

/-- `Retract.waitDeep` is monotone. -/
theorem waitDeep_mono : Mono waitDeep := fun r r' h => by
  have hc : reads105 r = true → reads105 r' = true := fun hc => by
    obtain ⟨hB, hp⟩ := Bool.and_eq_true_iff.mp hc
    show (r'.B 105 && r'.pt 105 == 0) = true
    rw [h.B 105 hB, h.p 105 hB]; exact hp
  have hAimp : ∀ v, (waitDeep r).A v = true → (waitDeep r').A v = true := fun v hv => by
    have hv' : (v == 0 || (v == 1 && reads105 r)) = true := hv
    show (v == 0 || (v == 1 && reads105 r')) = true
    rcases Bool.or_eq_true_iff.mp hv' with h0 | h1
    · rw [h0]; rfl
    · obtain ⟨hv1, hc1⟩ := Bool.and_eq_true_iff.mp h1
      rw [hv1, hc hc1]; exact Bool.or_true _
  have hBimp : ∀ a, (waitDeep r).B a = true → (waitDeep r').B a = true := fun a ha => by
    have ha' : ((decide (100 ≤ a) && (a == 100 || (r.B (a - 1) && r.pt (a - 1) == 0))) ||
      (a == 1 && reads105 r)) = true := ha
    show ((decide (100 ≤ a) && (a == 100 || (r'.B (a - 1) && r'.pt (a - 1) == 0))) ||
      (a == 1 && reads105 r')) = true
    rcases Bool.or_eq_true_iff.mp ha' with h1 | h1
    · obtain ⟨hle, h2⟩ := Bool.and_eq_true_iff.mp h1
      rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
      · rw [hle, h3]; rfl
      · obtain ⟨hB, hp⟩ := Bool.and_eq_true_iff.mp h3
        rw [hle, h.B _ hB, h.p _ hB, hp, Bool.and_true, Bool.or_true]; rfl
    · obtain ⟨ha1, hc1⟩ := Bool.and_eq_true_iff.mp h1
      rw [ha1, hc hc1]; exact Bool.or_true _
  exact ⟨hAimp,
    fun v hv => by rw [et_of (hAimp v hv), et_of hv]; rfl,
    hBimp,
    fun a ha => by rw [pt_of (hBimp a ha), pt_of ha]; rfl⟩

/-- **A monotone operator need not be bounded**: the value `1` enters `Retract.waitDeep` at stage
    `7`, past the bound `1 + 0 + 1` at the depth of a number as the number. The class refuses the
    operator, because no derivation can give a bound that fails. -/
theorem waitDeep_not_bounded : Mono waitDeep ∧ ¬ Bounded waitDeep fun v => v + 0 + 1 :=
  ⟨waitDeep_mono, fun h => by
    have hl : (stage waitDeep 7).A 1 = true ∧ (stage waitDeep 2).A 1 = false := by decide
    have := (h 7 1).1 hl.1
    rw [hl.2] at this
    exact absurd this Bool.false_ne_true⟩

end Retract

end Calculus.Alg
