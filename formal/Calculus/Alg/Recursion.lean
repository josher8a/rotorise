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

/-- Agreement from agreement at each orientation. -/
theorem ofF (h : ∀ o x, depth x ≤ d → c₁.f o x = c₂.f o x) : AgreeLe depth d c₁ c₂ := ⟨h⟩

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

/-- **A codec that core codecs approximate at every depth keeps the core laws**, where each
    approximant keeps the member of the codec. -/
theorem lawfulCore_of_approx {c : Codec V M}
    (h : ∀ d, ∃ c', LawfulCore member c' ∧ AgreeLe depth d c c' ∧
      ∀ m, c.μ = some m → c'.μ = some m) :
    LawfulCore member c where
  retract {t a} he := by
    obtain ⟨c', hl, ha, -⟩ := h (max (depth t) (depth a))
    have he' : c'.e t = some a := (ha.f Orient.host t (Nat.le_max_left _ _)).symm.trans he
    exact (ha.f Orient.dual a (Nat.le_max_right _ _)).trans (hl.retract he')
  canon {a t} hp := by
    obtain ⟨c', hl, ha, -⟩ := h (max (depth a) (depth t))
    have hq : c'.p a = some t := (ha.f Orient.dual a (Nat.le_max_left _ _)).symm.trans hp
    exact (congrArg Option.isSome (ha.f Orient.host t (Nat.le_max_right _ _))).trans (hl.canon hq)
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

/-- A row of codecs that agree below `d`, zipped with inputs no deeper than `d`, traverses to
    one answer. -/
theorem traverse_zip_congr {α β : Type} {d : Nat} {run : Codec V M → α → Option β}
    {dx : α → Nat}
    (hrun : ∀ c₁ c₂ x, AgreeLe depth d c₁ c₂ → dx x ≤ d → run c₁ x = run c₂ x) :
    ∀ {ds₁ ds₂ : List (Codec V M)} (xs : List α), List.Forall₂ (AgreeLe depth d) ds₁ ds₂ →
      (∀ x ∈ xs, dx x ≤ d) →
      traverse (fun cx => run cx.1 cx.2) (ds₁.zip xs)
        = traverse (fun cx => run cx.1 cx.2) (ds₂.zip xs)
  | _, _, [], .nil, _ => rfl
  | _, _, [], .cons _ _, _ => rfl
  | _, _, _ :: _, .nil, _ => rfl
  | _, _, x :: xs, .cons hc hcs, hx => by
      simp only [List.zip_cons_cons, traverse_cons]
      rw [hrun _ _ x hc (hx x List.mem_cons_self),
        traverse_zip_congr hrun xs hcs fun y hy => hx y (List.mem_cons_of_mem _ hy)]

/-- …and so does a row that the shape may refuse, when both rows refuse together. -/
theorem traverse_row_congr {α β : Type} {d : Nat} {run : Codec V M → α → Option β}
    {dx : α → Nat}
    (hrun : ∀ c₁ c₂ x, AgreeLe depth d c₁ c₂ → dx x ≤ d → run c₁ x = run c₂ x)
    (xs : List α) (hx : ∀ x ∈ xs, dx x ≤ d) :
    ∀ {r₁ r₂ : Option (List (Codec V M))}, Option.Rel (List.Forall₂ (AgreeLe depth d)) r₁ r₂ →
      (r₁.map (·.zip xs)).bind (traverse fun cx => run cx.1 cx.2)
        = (r₂.map (·.zip xs)).bind (traverse fun cx => run cx.1 cx.2)
  | _, _, .none => rfl
  | _, _, .some h => traverse_zip_congr hrun xs h hx

/-- A `list` reads each element one layer down, so it turns agreement below `d` into agreement
    below `d + 1`. The universe supplies the depth of its list prism. -/
theorem agreeLe_listCodec {sL : Summand (List V) V M member}
    (hd : ∀ vs, ∀ x ∈ vs, depth x + 1 ≤ depth (sL.p.into vs)) {d : Nat}
    {pre₁ pre₂ suf₁ suf₂ : List (Codec V M)} {sp₁ sp₂ : Option (Codec V M)}
    (hpre : List.Forall₂ (AgreeLe depth d) pre₁ pre₂) (hsp : Option.Rel (AgreeLe depth d) sp₁ sp₂)
    (hsuf : List.Forall₂ (AgreeLe depth d) suf₁ suf₂) :
    AgreeLe depth (d + 1) (listCodec sL pre₁ sp₁ suf₁)
      (listCodec sL pre₂ sp₂ suf₂) := by
  refine .ofF fun o v hv => ?_
  show ((sL.p.out v).bind _).map sL.p.into = ((sL.p.out v).bind _).map sL.p.into
  cases h : sL.p.out v with
  | none => rfl
  | some vs =>
    have hvv := sL.p.into_out h
    simp only [Option.bind_some, alignL]
    exact congrArg (Option.map sL.p.into) (traverse_row_congr (fun _ _ x hc hx => hc.f o x hx) vs
      (fun x hx => by have := hd vs x hx; rw [← hvv] at this; omega)
      (slotsL_rel hpre hsp hsuf vs.length))

/-! ### Objects

An object reads its entry codecs at the entries of a map, one layer below the map. A slot's
behavior at absence reads the shape of its field and never its codec, so two tables of one shape
act alike at absence. -/

section ObjectAgree
variable {R : Codec V M → Codec V M → Prop} {keys : Finset String}
  {F₁ F₂ : {k // k ∈ keys} → FieldSem V M}

/-- A lookup in two tables of one key set is related where the fields are. -/
theorem mapOf_at_rel (hF : ∀ k, FieldSem.Rel R (F₁ k) (F₂ k)) (k : String) :
    Option.Rel (FieldSem.Rel R) ((⟨keys, F₁⟩ : MapOf (FieldSem V M)).at k)
      ((⟨keys, F₂⟩ : MapOf (FieldSem V M)).at k) := by
  unfold MapOf.at
  split
  · exact .some (hF _)
  · exact .none

/-- The codec an entry goes through is related where the table and the rest codec are. -/
theorem entryCodec_rel {rc₁ rc₂ : Option (Codec V M)} (hr : Option.Rel R rc₁ rc₂) :
    ∀ {o₁ o₂ : Option (FieldSem V M)}, Option.Rel (FieldSem.Rel R) o₁ o₂ →
      Option.Rel R (match o₁ with | some fs => some fs.codec | none => rc₁)
        (match o₂ with | some fs => some fs.codec | none => rc₂)
  | _, _, .none => hr
  | _, _, .some h => .some h.codec

end ObjectAgree

/-- An object reads each entry one layer below the map, so it turns agreement below `d` into
    agreement below `d + 1`. The universe supplies the depth of its keyed-map prism. -/
theorem agreeLe_objectCodec {sM : Summand (MapOf V) V M member}
    (hd : ∀ (m : MapOf V) k, depth (m.get k) + 1 ≤ depth (sM.p.into m)) {d : Nat}
    {keys : Finset String} {F₁ F₂ : {k // k ∈ keys} → FieldSem V M}
    {r₁ r₂ : RestSem V M} (hF : ∀ k, FieldSem.Rel (AgreeLe depth d) (F₁ k) (F₂ k))
    (hr : RestSem.Rel (AgreeLe depth d) r₁ r₂) :
    AgreeLe depth (d + 1) (objectCodec sM ⟨keys, F₁⟩ r₁)
      (objectCodec sM ⟨keys, F₂⟩ r₂) := by
  have hent : ∀ k, Option.Rel (AgreeLe depth d) (entryCodec ⟨keys, F₁⟩ (rcOf r₁) k)
      (entryCodec ⟨keys, F₂⟩ (rcOf r₂) k) := fun k => entryCodec_rel hr.rcOf (mapOf_at_rel hF k)
  have hbind : ∀ {α β : Type} (run : Codec V M → α → Option β) (x : α),
      (∀ c₁ c₂, AgreeLe depth d c₁ c₂ → run c₁ x = run c₂ x) → ∀ k,
      (entryCodec ⟨keys, F₁⟩ (rcOf r₁) k).bind (run · x)
        = (entryCodec ⟨keys, F₂⟩ (rcOf r₂) k).bind (run · x) := fun run x hrun k =>
    optionRel_bind (fun _ _ h => hrun _ _ h) (hent k)
  unfold objectCodec
  refine .ofF fun o v hv => ?_
  show ((sM.p.out v).bind _).map sM.p.into = ((sM.p.out v).bind _).map sM.p.into
  cases h : sM.p.out v with
  | none => rfl
  | some m =>
    have hvv := sM.p.into_out h
    refine congrArg (Option.map sM.p.into) ?_
    simp only [Option.bind_some, objAt]
    refine objP_congr fun k _ => ?_
    rcases Decidable.em (k ∈ m.keys) with hk | hk
    · rw [MapOf.at_of_mem ⟨k, hk⟩]
      exact congrArg (Option.map some) (hbind (·.f o ·) (m.get ⟨k, hk⟩) (fun _ _ h => h.f o _ (by
        have := hd m ⟨k, hk⟩; rw [← hvv] at this; omega)) k)
    · rw [MapOf.at_none hk]
      exact absentOf_rel o (mapOf_at_rel hF k)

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

/-- A row that positions read at depth at most `n` writes back, position by position. -/
theorem zip_sloc {n : Nat} : ∀ (ds : List (Codec V M)) (as vs : List V),
    (∀ c ∈ ds, SLoc depth n c) → (∀ a ∈ as, depth a ≤ n) → (∀ v ∈ vs, depth v ≤ n) →
    traverse (fun ca : Codec V M × V => ca.1.p ca.2) (ds.zip as) = some vs →
    (traverse (fun cv : Codec V M × V => cv.1.e cv.2) (ds.zip vs)).isSome
  | [], _, _, _, _, _, h => by simp_all
  | _ :: _, [], _, _, _, _, h => by simp_all
  | d :: ds, a :: as, vs, hd, ha, hv, h => by
    rw [List.zip_cons_cons, traverse_cons] at h
    obtain ⟨v, hpv, hvs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs', rfl⟩ := Option.map_eq_some_iff.mp hvs
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp
      (hd d (by simp) a v (ha a (by simp)) (hv v (by simp)) hpv)
    obtain ⟨as', has'⟩ := Option.isSome_iff_exists.mp
      (zip_sloc ds as vs' (fun c hc => hd c (by simp [hc])) (fun x hx => ha x (by simp [hx]))
        (fun x hx => hv x (by simp [hx])) hvs')
    simp [List.zip_cons_cons, traverse_cons, ha', has']

/-- **A `list` moves the stage-local form one layer up**: the form below `n` at each position gives
    the form below `n + 1` at the list. The universe supplies the depth of its list prism. -/
theorem list_sloc {sL : Summand (List V) V M member}
    (hd : ∀ vs, ∀ x ∈ vs, depth x + 1 ≤ depth (sL.p.into vs)) {n : Nat}
    {pre : List (Codec V M)} {sp : Option (Codec V M)} {suf : List (Codec V M)}
    (hpre : ∀ c ∈ pre, SLoc depth n c) (hsp : ∀ c ∈ sp, SLoc depth n c)
    (hsuf : ∀ c ∈ suf, SLoc depth n c) :
    SLoc depth (n + 1) (listCodec sL pre sp suf) := by
  intro X T hX hT h
  obtain ⟨xs, ys, hxs, hF, rfl⟩ := carried_f.mp h
  have hXe : X = sL.p.into xs := sL.p.into_out hxs
  show ((listCodec sL pre sp suf).f Orient.host (sL.p.into ys)).isSome = true
  simp only [listCodec, carriedCodec, sL.p.out_into, Option.bind_some, Option.isSome_map]
  obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hF
  obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
  have hn : ys.length = xs.length := by
    rw [← traverse_length _ _ htr, List.length_zip, hlen, Nat.min_self]
  rw [alignL_of_slotsL hs hn, Option.bind_some]
  exact zip_sloc ds xs ys (slotsL_all hpre hsp hsuf hs)
    (fun a ha => by have := hd xs a ha; rw [← hXe] at this; omega)
    (fun v hv => by have := hd ys v hv; omega) htr

/-- **The typing of a fill at a grade**: the codec of each fill slot writes the constant of the
    slot, where the constant has depth at most `k`. -/
def FillWritesLe (depth : V → Nat) (k : Nat) (sems : MapOf (FieldSem V M)) : Prop :=
  ∀ key c v, sems.at key = some (.fill c v) → depth v ≤ k → (c.e v).isSome = true

/-- **An object moves the stage-local form one layer up**: the form below `n` at each slot, and
    the typing of a fill below `n`, give the form below `n + 1` at the object. The universe
    supplies the depth of its keyed-map prism. -/
theorem object_sloc {sM : Summand (MapOf V) V M member}
    (hd : ∀ (m : MapOf V) k, depth (m.get k) + 1 ≤ depth (sM.p.into m)) {n : Nat}
    {sems : MapOf (FieldSem V M)} {r : RestSem V M}
    (hF : ∀ k fs, sems.at k = some fs → SLoc depth n fs.codec)
    (hr : ∀ c, r = .codec c → SLoc depth n c)
    (hW : FillWritesLe depth n sems) :
    SLoc depth (n + 1) (objectCodec sM sems r) := by
  have hat : ∀ {m : MapOf V} {k : String} {w : V}, m.at k = some w →
      depth w + 1 ≤ depth (sM.p.into m) := fun h => by
    obtain ⟨hk, rfl⟩ := MapOf.at_eq_some.mp h
    exact hd _ ⟨_, hk⟩
  have hent : ∀ k c, entryCodec sems (rcOf r) k = some c → SLoc depth n c := by
    intro k c h
    cases hs : sems.at k with
    | some fs =>
      simp only [entryCodec, hs, Option.some.injEq] at h
      subst h; exact hF k fs hs
    | none =>
      simp only [entryCodec, hs] at h
      cases r with
      | refuse => cases h
      | codec b =>
        simp only [rcOf, Option.some.injEq] at h
        subst h; exact hr _ rfl
  intro x t hx ht h
  obtain ⟨q, p, hq, hE, rfl⟩ := carried_f.mp h
  have hxq : sM.p.into q = x := (sM.p.into_out hq).symm
  show ((objectCodec sM sems r).f Orient.host (sM.p.into p)).isSome = true
  simp only [objectCodec, objectCodecCore, carriedCodec, sM.p.out_into, Option.bind_some,
    Option.isSome_map]
  refine objP_isSome fun k _ => ?_
  have hk := objAt_at hE k
  rcases (q.at k).eq_none_or_eq_some with hqk | ⟨a, hqk⟩ <;> rw [hqk] at hk
  · simp only [liftTable] at hk
    cases hs : sems.at k with
    | none =>
      rw [hs] at hk
      simp only [absentOf, Option.some.injEq] at hk
      rw [← hk]; simp [liftTable, hs, absentOf]
    | some fs =>
      rw [hs] at hk
      rcases fs with c | c | ⟨c, v⟩
      · simp [absentOf] at hk
      · simp only [absentOf, Option.some.injEq] at hk
        rw [← hk]; simp [liftTable, hs, absentOf]
      · have hv : some v = p.at k := Option.some.inj (hk : some (some v) = some (p.at k))
        have hdv := hat hv.symm
        rw [← hv]
        simp only [liftTable, entryCodec, hs, FieldSem.codec, Option.bind_some, Option.isSome_map]
        exact hW k c v hs (by omega)
  · simp only [liftTable, Option.map_eq_some_iff] at hk
    obtain ⟨w, hw, hpw⟩ := hk
    obtain ⟨c, hc, hcw⟩ := Option.bind_eq_some_iff.mp hw
    have hda : depth a + 1 ≤ depth x := hxq ▸ hat hqk
    have hdw : depth w + 1 ≤ depth (sM.p.into p) := hat hpw.symm
    rw [← hpw]
    simp only [liftTable, hc, Option.bind_some, Option.isSome_map]
    exact hent k c hc a w (by omega) (by omega) hcw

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

/-- The extended read keeps the core laws. -/
theorem LawfulCore.extendRead {c : Codec V M} (h : LawfulCore member c) {r : V → Option V} :
    LawfulCore member (c.extendRead r) :=
  lawfulCore_of_le (depth := fun _ => 0) fun n => (h.le n).extendRead r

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

/-- **A union keeps the core laws** over options with the core laws that agree at the read. The
    write reads back through the first reader, which the read agreement makes answer the same
    value, and the first writer writes each value that an option reads. The core laws need no
    write agreement. -/
theorem lawfulCore_altCodec {os : List (Codec V M)} {μA : Option M}
    (h : ∀ o ∈ os, LawfulCore member o) (hd : PAgree .dual os)
    (hW : ∀ m, μA = some m → ∀ o ∈ os, ∀ t a, o.e t = some a → member a = m) :
    LawfulCore member (altCodec os μA) :=
  lawfulCore_of_le (depth := fun _ => 0) fun n => LawfulLe.altCodec (fun c hc => (h c hc).le n) hd hW

/-- **A `list` moves the invariant one layer up.** The universe supplies the depth of its list
    prism, so the core law of a list over any summand keeps its own proof. -/
theorem LawfulLe.listCodec {sL : Summand (List V) V M member}
    (hd : ∀ vs, ∀ x ∈ vs, depth x + 1 ≤ depth (sL.p.into vs)) {n : Nat}
    {pre : List (Codec V M)} {sp : Option (Codec V M)} {suf : List (Codec V M)}
    (hpre : ∀ c ∈ pre, LawfulLe member depth n c) (hsp : ∀ c ∈ sp, LawfulLe member depth n c)
    (hsuf : ∀ c ∈ suf, LawfulLe member depth n c) :
    LawfulLe member depth (n + 1) (listCodec sL pre sp suf) where
  retract := carried_retract (list_retract (fun c h _ _ => (hpre c h).retract)
    (fun c h _ _ => (hsp c h).retract) (fun c h _ _ => (hsuf c h).retract))
  writes := carried_writes
  sloc := list_sloc hd (fun c h => (hpre c h).sloc) (fun c h => (hsp c h).sloc)
    (fun c h => (hsuf c h).sloc)

/-- **An object moves the invariant one layer up**, where the codec of each fill slot writes the
    constant of the slot below the grade. The universe supplies the depth of its keyed-map prism, so
    the core law of an object over any summand keeps its own proof. -/
theorem LawfulLe.objectCodec {sM : Summand (MapOf V) V M member}
    (hd : ∀ (m : MapOf V) k, depth (m.get k) + 1 ≤ depth (sM.p.into m)) {n : Nat}
    {sems : MapOf (FieldSem V M)} {r : RestSem V M}
    (hF : ∀ k, LawfulLe member depth n (sems.2 k).codec)
    (hr : ∀ c, r = .codec c → LawfulLe member depth n c) (hW : FillWritesLe depth n sems) :
    LawfulLe member depth (n + 1) (objectCodec sM sems r) where
  retract := carried_retract (objAt_retract (fun k _ _ h => (hF k).retract h)
    fun c hc _ _ h => (hr c hc).retract h)
  writes := carried_writes
  sloc := object_sloc hd (fun _ _ h => MapOf.at_forall (Q := fun fs => SLoc depth n fs.codec)
    (fun k => (hF k).sloc) h) (fun c hc => (hr c hc).sloc) hW

end Calculus.Alg
