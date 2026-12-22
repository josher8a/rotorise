import Calculus.Alg.Containers
import Calculus.Alg.Relations

/-!
# Agreement below a depth, over any carriers

The solution of a system reads each input at the stage that the depth of the input names. Agreement
below a depth reads a universe only through one depth on the carrier, and the depth reads no
orientation.

The combinators keep agreement. A container reads its element codecs one layer down, so it turns
agreement below `d` into agreement below `d + 1`. The universe supplies that fact as the depth of
its prisms. A sum and a restriction read the same input, so they keep the depth.
-/

namespace Calculus.Alg

variable {V M : Type} {member : V → M} (depth : V → Nat)

/-! ## Agreement below a depth -/

/-- Two codecs agree on every input of depth at most `d`, at each orientation. `Lawful` relates
    the two orientations, so a statement about one orientation alone cannot carry the laws to a
    limit. -/
structure AgreeLe (d : Nat) (c₁ c₂ : Codec V M) : Prop where
  f : ∀ (o : Orient) (x : V), depth x ≤ d → c₁.f o x = c₂.f o x

namespace AgreeLe

variable {depth} {d : Nat} {c₁ c₂ c₃ : Codec V M}

/-- A codec agrees with itself at every depth. -/
theorem refl (d : Nat) (c : Codec V M) : AgreeLe depth d c c := ⟨fun _ _ _ => rfl⟩

/-- Agreement below a depth is symmetric. -/
theorem symm (h : AgreeLe depth d c₁ c₂) : AgreeLe depth d c₂ c₁ :=
  ⟨fun o x hx => (h.f o x hx).symm⟩

/-- Agreement below a depth is transitive. -/
theorem trans (h : AgreeLe depth d c₁ c₂) (h' : AgreeLe depth d c₂ c₃) : AgreeLe depth d c₁ c₃ :=
  ⟨fun o x hx => (h.f o x hx).trans (h'.f o x hx)⟩

/-- Agreement below a depth holds below every smaller depth. -/
theorem mono {d' : Nat} (h : AgreeLe depth d c₁ c₂) (hd : d' ≤ d) : AgreeLe depth d' c₁ c₂ :=
  ⟨fun o x hx => h.f o x (le_trans hx hd)⟩

/-- Where every input has depth at least one, any two codecs agree below depth zero. -/
theorem zero (hd : ∀ v, 0 < depth v) (c₁ c₂ : Codec V M) :
    AgreeLe depth 0 c₁ c₂ :=
  ⟨fun _ x hx => absurd hx (Nat.not_le.mpr (hd x))⟩

/-- Two codecs with one map agree at every depth. -/
theorem of_eq (h : c₁.f = c₂.f) : AgreeLe depth d c₁ c₂ :=
  ⟨fun o x _ => congrFun (congrFun h o) x⟩

/-- …and agreement at every depth is one map, because every input has a depth. -/
theorem eq_of_forall (h : ∀ d, AgreeLe depth d c₁ c₂) : c₁.f = c₂.f :=
  funext fun o => funext fun x => (h _).f o x le_rfl

end AgreeLe

/-! ## The limit of lawful approximants -/

variable {depth}

/-- **A codec that lawful codecs approximate at every depth is lawful**, where each approximant
    keeps the member of the codec. -/
theorem lawful_of_approx {c : Codec V M}
    (h : ∀ d, ∃ c', Lawful member c' ∧ AgreeLe depth d c c' ∧ ∀ m, c.μ = some m → c'.μ = some m) :
    Lawful member c where
  inv {o x y} hxy := by
    obtain ⟨c', hl, ha, -⟩ := h (max (depth x) (depth y))
    rw [ha.f o x (Nat.le_max_left _ _)] at hxy
    rw [ha.f o.op y (Nat.le_max_right _ _)]
    exact hl.inv hxy
  writes {m} hm {t a} he := by
    obtain ⟨c', hl, ha, hμ⟩ := h (depth t)
    have he' : c'.e t = some a := (ha.f Orient.host t le_rfl).symm.trans he
    exact hl.writes (hμ m hm) he'

/-! ## The combinators keep agreement -/

/-- First-match resolution reads each option at the input only. -/
theorem select_congr {X R : Type} {run : Codec V M → X → Option R} {x : X} :
    ∀ {os₁ os₂ : List (Codec V M)}, List.Forall₂ (fun o₁ o₂ => run o₁ x = run o₂ x) os₁ os₂ →
      select os₁ run x = select os₂ run x
  | [], [], .nil => rfl
  | o₁ :: os₁, o₂ :: os₂, .cons h hs => by
      have ih := select_congr hs
      simp only [select, List.find?_cons] at ih ⊢
      rw [h]
      cases run o₂ x <;> simp [ih, h]

/-- A sum reads its options at its own input, so it keeps the depth of their agreement. -/
theorem agreeLe_altCodec {d : Nat} {os₁ os₂ : List (Codec V M)} (μ₁ μ₂ : Option M)
    (h : List.Forall₂ (AgreeLe depth d) os₁ os₂) :
    AgreeLe depth d (altCodec os₁ μ₁) (altCodec os₂ μ₂) :=
  ⟨fun o x hx => select_congr (h.imp fun _ _ hc => hc.f o x hx)⟩

/-- The two-sided restriction keeps agreement below a depth. -/
theorem agreeLe_refine2 {d : Nat} {c₁ c₂ : Codec V M} (h : AgreeLe depth d c₁ c₂)
    (qV : V → Bool) (qA : V → Bool) :
    AgreeLe depth d (refine2 c₁ qV qA) (refine2 c₂ qV qA) :=
  ⟨fun o x hx => by simp only [refine2, h.f o x hx]⟩

/-- **A lifting agrees with a lifting below a depth** where the two relations are one relation at
    each element of a datum below the depth. -/
theorem IsLift.agreeLe {W K : Type} {D : Elems V W K} {φ : V → Prop}
    {R S : Orient → K → W → W → Prop} {c d : Codec V M} {n : Nat} {Q : W → Prop}
    (hc : IsLift D φ R c) (hd : IsLift D φ S d) (hQ : ∀ k u x, D.elem k u x → depth x ≤ n → Q u)
    (h : ∀ o k u w, Q u → (R o k u w ↔ S o k u w)) : AgreeLe depth n c d :=
  ⟨fun o x hx => Option.ext fun y => (hc o x y).trans (Iff.trans
    ⟨Elems.lift_mono fun k u w hu _ => (h o k u w (hQ k u x hu hx)).1,
      Elems.lift_mono fun k u w hu _ => (h o k u w (hQ k u x hu hx)).2⟩ (hd o x y).symm)⟩

/-! ## The stage-local form

A stage of a solution need not read canonically: an object reads absence at a fill as the constant,
and an early stage need not write the constant. The stage meets the canonical read at the inputs and
the outputs below its grade only, and that form suffices at the limit. A container moves the grade
one layer up, as for agreement. -/

/-- **The stage-local form of the canonical read**: at an input and an output of depth at most `n`,
    the codec reads only what it writes. -/
def SLoc (depth : V → Nat) (n : Nat) (c : Codec V M) : Prop :=
  ∀ x t, depth x ≤ n → depth t ≤ n → c.p x = some t → (c.e t).isSome = true

/-- **The stage-local form suffices at the limit**: approximants with the retraction and the
    member law, that agree with `c` below each depth and meet the stage-local form at that depth,
    give the core laws of `c`. -/
theorem lawfulCore_of_slocApprox {c : Codec V M}
    (h : ∀ d, ∃ c', AgreeLe depth d c c' ∧ SLoc depth d c' ∧
      (∀ {t a}, c'.e t = some a → c'.p a = some t) ∧
      ∀ {μ}, c.μ = some μ → ∀ {t a}, c'.e t = some a → member a = μ) :
    LawfulCore member c where
  retract {t a} he := by
    obtain ⟨c', ha, -, hr, -⟩ := h (max (depth t) (depth a))
    have he' : c'.e t = some a := (ha.f Orient.host t (Nat.le_max_left _ _)).symm.trans he
    exact (ha.f Orient.dual a (Nat.le_max_right _ _)).trans (hr he')
  canon {a t} hp := by
    obtain ⟨c', ha, hs, -, -⟩ := h (max (depth a) (depth t))
    have hp' : c'.p a = some t := (ha.f Orient.dual a (Nat.le_max_left _ _)).symm.trans hp
    exact (congrArg Option.isSome (ha.f Orient.host t (Nat.le_max_right _ _))).trans
      (hs a t (Nat.le_max_left _ _) (Nat.le_max_right _ _) hp')
  writes {μ} hμ {t a} he := by
    obtain ⟨c', ha, -, -, hw⟩ := h (depth t)
    exact hw hμ ((ha.f Orient.host t le_rfl).symm.trans he)

/-- **A codec with the core laws meets the stage-local form at each grade.** A wall reads a closed
    term, so a wall node needs no grade of its children. -/
theorem sloc_of_lawfulCore {c : Codec V M} (h : LawfulCore member c) (n : Nat) :
    SLoc depth n c := fun _ _ _ _ hp => h.canon hp

/-- **The invariant of a stage at grade `n`**: the retraction, the member law, and the stage-local
    form below `n`. The core laws are this invariant at every grade. -/
structure LawfulLe (member : V → M) (depth : V → Nat) (n : Nat) (c : Codec V M) : Prop where
  retract : ∀ {t a}, c.e t = some a → c.p a = some t
  writes  : ∀ {μ}, c.μ = some μ → ∀ {t a}, c.e t = some a → member a = μ
  sloc    : SLoc depth n c

/-- A codec with the core laws meets the invariant at each grade. -/
theorem LawfulCore.le {c : Codec V M} (h : LawfulCore member c) (n : Nat) :
    LawfulLe member depth n c :=
  ⟨h.retract, h.writes, sloc_of_lawfulCore h n⟩

/-- The invariant at a grade holds at each smaller grade. -/
theorem LawfulLe.mono {n m : Nat} {c : Codec V M} (h : LawfulLe member depth n c) (hm : m ≤ n) :
    LawfulLe member depth m c :=
  ⟨h.retract, h.writes, fun x t hx ht => h.sloc x t (le_trans hx hm) (le_trans ht hm)⟩

/-- **The invariant at every grade is the core laws.** -/
theorem lawfulCore_of_le {c : Codec V M} (h : ∀ n, LawfulLe member depth n c) :
    LawfulCore member c where
  retract := (h 0).retract
  canon {a t} hp := (h (max (depth a) (depth t))).sloc a t (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) hp
  writes := (h 0).writes

/-- **A refinement keeps the stage-local form** where the migration of the child keeps the
    predicate of the input. -/
theorem refine_sloc {n : Nat} {a : Codec V M} {qV qA : V → Bool}
    (hs : SLoc depth n a) (hm : MigKeeps a (qA · = true)) :
    SLoc depth n (refine2 a qV qA) := by
  intro x t hx ht h
  replace h : (if qA x = true then (a.p x).bind (fun y => if qV y = true then some y else none)
      else none) = some t := h
  split at h
  · next hqx =>
    obtain ⟨y, hy, hyt⟩ := Option.bind_eq_some_iff.mp h
    split at hyt
    · next hqy =>
      cases hyt
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs x t hx ht hy)
      have hqw : qA w = true := hm hqx (Codec.mig_eq_some.mpr ⟨t, hy, hw⟩)
      show (if qV t = true then (a.e t).bind (fun y => if qA y = true then some y else none)
        else none).isSome = true
      simp [hqy, hw, hqw]
    · cases hyt
  · cases h

/-- A union acts where one of its options acts. -/
theorem select_isSome_of_mem {X Y : Type} {os : List (Codec V M)} {run : Codec V M → X → Option Y}
    {x : X} {c : Codec V M} (hc : c ∈ os) (h : (run c x).isSome = true) :
    (select os run x).isSome = true := by
  unfold select
  cases hf : os.find? (fun c => (run c x).isSome) with
  | none => exact absurd (List.find?_eq_none.mp hf c hc) (by simp [h])
  | some c' => simpa using List.find?_some (p := fun c => (run c x).isSome) hf

/-- **A union keeps the stage-local form** of its options, with no premise. -/
theorem union_sloc {n : Nat} {os : List (Codec V M)} (μ : Option M)
    (hs : ∀ c ∈ os, SLoc depth n c) : SLoc depth n (altCodec os μ) := by
  intro x t hx ht h
  obtain ⟨c, hc, -, hct⟩ := select_admits (h : select os (·.f Orient.dual) x = some t)
  exact select_isSome_of_mem hc (hs c hc x t hx ht hct)

/-- **The extended read keeps the stage-local form**: the stored reader is read nowhere. -/
theorem extendRead_sloc {n : Nat} {c : Codec V M} (hs : SLoc depth n c) (r : V → Option V) :
    SLoc depth n (c.extendRead r) := by
  intro x t hx ht hp
  show (c.e t).isSome = true
  rcases extendRead_p.mp hp with h | ⟨-, -, hw⟩
  · exact hs x t hx ht h
  · exact hw

/-! ## The invariant of each former

Each former keeps the invariant at the grade of its children, and a container moves the grade one
layer up. The core law of a former that needs no depth law is the invariant at every grade of the
depth `0`. -/

/-- **A refinement keeps the invariant** where the migration of the child keeps the predicate of the
    input. -/
theorem LawfulLe.refine2 {n : Nat} {c : Codec V M} (hc : LawfulLe member depth n c) (qV qA : V → Bool)
    (hq : MigKeeps c (qA · = true)) : LawfulLe member depth n (refine2 c qV qA) where
  retract he := by
    obtain ⟨hv, hca, ha⟩ := refine2_f.mp he
    exact refine2_f.mpr ⟨ha, hc.retract hca, hv⟩
  writes hμ _ _ he := hc.writes hμ (refine2_f.mp he).2.1
  sloc := refine_sloc hc.sloc hq

/-- **The two-sided restriction keeps the core laws** where the migration keeps the attribute
    predicate. A read attribute that passes `qA` migrates to the attribute that the write sends,
    and that attribute must pass `qA` too. `refine2_breaks_core` shows the premise is needed. -/
theorem LawfulCore.refine2 {c : Codec V M} (hc : LawfulCore member c) (qV qA : V → Bool)
    (hq : MigKeeps c (qA · = true)) : LawfulCore member (refine2 c qV qA) :=
  lawfulCore_of_le (depth := fun _ => 0) fun n => (hc.le n).refine2 qV qA hq

/-- **The extended read keeps the invariant**: the stored reader is read nowhere. -/
theorem LawfulLe.extendRead {n : Nat} {c : Codec V M} (h : LawfulLe member depth n c)
    (r : V → Option V) : LawfulLe member depth n (c.extendRead r) where
  retract he := extendRead_p.mpr (.inl (h.retract (extendRead_e.mp he)))
  writes hμ _ _ he := h.writes hμ (extendRead_e.mp he)
  sloc := extendRead_sloc h.sloc r

/-- **A union keeps the invariant** over options that agree at the read. The write reads back
    through the first reader, which the read agreement makes answer the same value. -/
theorem LawfulLe.altCodec {n : Nat} {os : List (Codec V M)} {μA : Option M}
    (h : ∀ o ∈ os, LawfulLe member depth n o) (hd : PAgree .dual os)
    (hW : ∀ m, μA = some m → ∀ o ∈ os, ∀ t a, o.e t = some a → member a = m) :
    LawfulLe member depth n (altCodec os μA) where
  retract {v a} he := by
    obtain ⟨c, hc, _, hce⟩ := altCodec_admits he
    exact (select_eq_join hd a v).2 ⟨c, hc, (h c hc).retract hce⟩
  writes hμ _ _ he := let ⟨c, hc, _, hce⟩ := altCodec_admits he; hW _ hμ c hc _ _ hce
  sloc := union_sloc μA fun c hc => (h c hc).sloc

end Calculus.Alg
