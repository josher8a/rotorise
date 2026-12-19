import Calculus.Alg.Codec

/-!
# The retract: the object of the codec algebra, and its encoding into `Codec`

A retract of the carrier `V` is two decidable subsets of `V`, the write domain `A` and the read
domain `B`, a write from `A` to `B`, and a read from `B` to `A` that inverts the write. The retract
carries no held set and no member. The encoding `Retract.codec` stamps the write domain as the held
set and the top as the member.

* `Retract.ofCodec` reads a retract off a codec with the core laws.
* `Retract.Le` orders two retracts by restriction: the domains grow, and the maps agree on the
  smaller domains.
* `Retract.core`: the greatest retract inside a codec (`Retract.le_core`). Its maps are the maps of
  the codec exactly where the codec meets the retraction and the canonicity (`Retract.core_maps_iff`).
-/

namespace Calculus.Alg

/-- **A retract** of the carrier `V`: the write `e` from the write domain `A` to the read domain
    `B`, and the read `p` back, with `p ∘ e` the identity on `A`. -/
structure Retract (V : Type) where
  A : V → Bool
  B : V → Bool
  e : {v // A v = true} → {v // B v = true}
  p : {v // B v = true} → {v // A v = true}
  retract : ∀ s, p (e s) = s

variable {V M : Type}

namespace Retract

variable (r : Retract V)

/-- The write, total: the identity outside the write domain. -/
def et (v : V) : V := if h : r.A v = true then (r.e ⟨v, h⟩).1 else v

/-- The read, total: the identity outside the read domain. -/
def pt (a : V) : V := if h : r.B a = true then (r.p ⟨a, h⟩).1 else a

variable {r}

/-- The total write of a value of the write domain is the write. -/
theorem et_of {v : V} (h : r.A v = true) : r.et v = (r.e ⟨v, h⟩).1 := by
  unfold et; rw [dif_pos h]

/-- The total read of an attribute of the read domain is the read. -/
theorem pt_of {a : V} (h : r.B a = true) : r.pt a = (r.p ⟨a, h⟩).1 := by
  unfold pt; rw [dif_pos h]

/-- The write lands in the read domain. -/
theorem et_B {v : V} (h : r.A v = true) : r.B (r.et v) = true := by
  rw [et_of h]; exact (r.e ⟨v, h⟩).2

/-- The read lands in the write domain. -/
theorem pt_A {a : V} (h : r.B a = true) : r.A (r.pt a) = true := by
  rw [pt_of h]; exact (r.p ⟨a, h⟩).2

/-- **The retraction, on the total maps**: the read of a write gives the value back. -/
theorem pt_et {v : V} (h : r.A v = true) : r.pt (r.et v) = v := by
  rw [pt_of (et_B h)]
  have hs : (⟨r.et v, et_B h⟩ : {a // r.B a = true}) = r.e ⟨v, h⟩ := Subtype.ext (et_of h)
  rw [hs, r.retract]

end Retract

/-- **The retract of two total maps**: the domains, the maps, and the retraction on the write
    domain. -/
def Retract.ofTotal (A B : V → Bool) (E P : V → V) (hE : ∀ v, A v = true → B (E v) = true)
    (hP : ∀ a, B a = true → A (P a) = true) (inv : ∀ v, A v = true → P (E v) = v) : Retract V where
  A := A
  B := B
  e s := ⟨E s.1, hE s.1 s.2⟩
  p d := ⟨P d.1, hP d.1 d.2⟩
  retract s := Subtype.ext (inv s.1 s.2)

section OfTotal
variable {A B : V → Bool} {E P : V → V} {hE : ∀ v, A v = true → B (E v) = true}
  {hP : ∀ a, B a = true → A (P a) = true} {inv : ∀ v, A v = true → P (E v) = v}

/-- The total write of `Retract.ofTotal` is `E` on the write domain. -/
theorem Retract.ofTotal_et {v : V} (h : A v = true) :
    (Retract.ofTotal A B E P hE hP inv).et v = E v :=
  Retract.et_of (r := Retract.ofTotal A B E P hE hP inv) h

/-- The total read of `Retract.ofTotal` is `P` on the read domain. -/
theorem Retract.ofTotal_pt {a : V} (h : B a = true) :
    (Retract.ofTotal A B E P hE hP inv).pt a = P a :=
  Retract.pt_of (r := Retract.ofTotal A B E P hE hP inv) h

end OfTotal

/-! ## The encoding -/

namespace Retract

/-- **The encoding of a retract** as a codec: the write on the write domain, the read on the read
    domain, the write domain as the held set, and the top as the member. -/
def codec (r : Retract V) : Codec V M :=
  Codec.ofEP (fun v => r.A v = true) none (fun v => if r.A v = true then some (r.et v) else none)
    (fun a => if r.B a = true then some (r.pt a) else none)

variable {r : Retract V}

/-- The write of the encoding answers exactly on the write domain, with the write. -/
theorem codec_e {v a : V} : (r.codec (M := M)).e v = some a ↔ r.A v = true ∧ r.et v = a := by
  simp only [codec, Codec.ofEP_e]
  rcases Bool.eq_false_or_eq_true (r.A v) with h | h <;> simp [h]

/-- The read of the encoding answers exactly on the read domain, with the read. -/
theorem codec_p {a v : V} : (r.codec (M := M)).p a = some v ↔ r.B a = true ∧ r.pt a = v := by
  simp only [codec, Codec.ofEP_p]
  rcases Bool.eq_false_or_eq_true (r.B a) with h | h <;> simp [h]

/-- The write of the encoding is defined exactly on the write domain. -/
theorem codec_e_isSome {v : V} : ((r.codec (M := M)).e v).isSome = r.A v := by
  simp only [codec, Codec.ofEP_e]
  rcases Bool.eq_false_or_eq_true (r.A v) with h | h <;> simp [h]

/-- **The retract of a codec with the core laws**: the write domain and the read domain are the
    domains of the two maps. -/
def ofCodec (c : Codec V M) {member : V → M} (h : LawfulCore member c) : Retract V where
  A v := (c.e v).isSome
  B a := (c.p a).isSome
  e s := ⟨(c.e s.1).get s.2, by rw [h.retract (Option.some_get s.2).symm]; rfl⟩
  p d := ⟨(c.p d.1).get d.2, h.canon (Option.some_get d.2).symm⟩
  retract s := Subtype.ext (by
    show (c.p ((c.e s.1).get s.2)).get _ = s.1
    simp [h.retract (Option.some_get s.2).symm])

/-! ## The order by restriction -/

/-- **The order by restriction**: the domains of the smaller retract are inside the domains of the
    larger, and the maps agree on the smaller domains. -/
structure Le (r r' : Retract V) : Prop where
  A : ∀ v, r.A v = true → r'.A v = true
  e : ∀ v, r.A v = true → r'.et v = r.et v
  B : ∀ a, r.B a = true → r'.B a = true
  p : ∀ a, r.B a = true → r'.pt a = r.pt a

/-! ## The core of a codec -/

section Core
variable [DecidableEq V]

/-- A value is in the core where the read cancels the write. -/
def coreA (c : Codec V M) (v : V) : Bool := decide ((c.e v).bind c.p = some v)

/-- An attribute is in the core where it reads a value of the core. -/
def coreB (c : Codec V M) (a : V) : Bool :=
  match c.p a with
  | some v => coreA c v
  | none => false

/-- A value of the core: the write answers, and the read cancels it. -/
theorem coreA_iff {c : Codec V M} {v : V} :
    coreA c v = true ↔ ∃ a, c.e v = some a ∧ c.p a = some v := by
  unfold coreA
  rw [decide_eq_true_iff]
  cases c.e v <;> simp

/-- An attribute of the core: the read answers with a value of the core. -/
theorem coreB_iff {c : Codec V M} {a : V} :
    coreB c a = true ↔ ∃ v, c.p a = some v ∧ coreA c v = true := by
  unfold coreB
  cases c.p a <;> simp

/-- **The core of a codec**: the write where the read cancels it, and the read on the attributes
    that read such a value. No premise. -/
def core (c : Codec V M) : Retract V :=
  Retract.ofTotal (coreA c) (coreB c) (fun v => (c.e v).getD v) (fun a => (c.p a).getD a)
    (fun v h => by
      obtain ⟨a, he, hp⟩ := coreA_iff.mp h
      rw [he]
      exact coreB_iff.mpr ⟨v, hp, h⟩)
    (fun a h => by
      obtain ⟨v, hp, hv⟩ := coreB_iff.mp h
      rw [hp]
      exact hv)
    (fun v h => by
      obtain ⟨a, he, hp⟩ := coreA_iff.mp h
      rw [he]
      simp [hp])

/-- The total write of the core is the write of the codec. -/
theorem core_et {c : Codec V M} {v : V} (h : coreA c v = true) :
    (core c).et v = (c.e v).getD v :=
  Retract.ofTotal_et (A := coreA c) h

/-- The total read of the core is the read of the codec. -/
theorem core_pt {c : Codec V M} {a : V} (h : coreB c a = true) :
    (core c).pt a = (c.p a).getD a :=
  Retract.ofTotal_pt (B := coreB c) h

/-- The write of the encoding of the core is the write of the codec on the core. -/
theorem core_e (c : Codec V M) (x : V) :
    ((core c).codec (M := M)).e x = if coreA c x = true then c.e x else none := by
  simp only [Retract.codec, Codec.ofEP_e]
  show (if coreA c x = true then some ((core c).et x) else none) = _
  split
  · next h =>
    obtain ⟨a, he, -⟩ := coreA_iff.mp h
    rw [core_et h, he]
    rfl
  · rfl

/-- The read of the encoding of the core is the read of the codec on the core. -/
theorem core_p (c : Codec V M) (a : V) :
    ((core c).codec (M := M)).p a = if coreB c a = true then c.p a else none := by
  simp only [Retract.codec, Codec.ofEP_p]
  show (if coreB c a = true then some ((core c).pt a) else none) = _
  split
  · next h =>
    obtain ⟨v, hp, -⟩ := coreB_iff.mp h
    rw [core_pt h, hp]
    rfl
  · rfl

/-- **The core lies inside the codec**: each pair of the core is a pair of the codec. -/
theorem core_sub (c : Codec V M) :
    ∀ o x y, ((core c).codec (M := M)).f o x = some y → c.f o x = some y := by
  intro o
  cases o using Orient.both
  · intro x y h
    have h' : ((core c).codec (M := M)).e x = some y := h
    rw [core_e] at h'
    split at h'
    · exact h'
    · exact nomatch h'
  · intro x y h
    have h' : ((core c).codec (M := M)).p x = some y := h
    rw [core_p] at h'
    split at h'
    · exact h'
    · exact nomatch h'

/-- **The coreflection**: a retract whose pairs are pairs of `c` is below `core c`. -/
theorem le_core (c : Codec V M) (r : Retract V)
    (h : ∀ o x y, (r.codec (M := M)).f o x = some y → c.f o x = some y) : r.Le (core c) := by
  have hA : ∀ v, r.A v = true → c.e v = some (r.et v) ∧ c.p (r.et v) = some v := fun v hv =>
    ⟨h .host v _ (Retract.codec_e.mpr ⟨hv, rfl⟩),
     h .dual _ v (Retract.codec_p.mpr ⟨Retract.et_B hv, Retract.pt_et hv⟩)⟩
  have hcA : ∀ v, r.A v = true → coreA c v = true := fun v hv =>
    coreA_iff.mpr ⟨_, (hA v hv).1, (hA v hv).2⟩
  have hB : ∀ a, r.B a = true → c.p a = some (r.pt a) := fun a ha =>
    h .dual a _ (Retract.codec_p.mpr ⟨ha, rfl⟩)
  refine ⟨hcA, fun v hv => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [core_et (hcA v hv), (hA v hv).1]; rfl
  · exact coreB_iff.mpr ⟨_, hB a ha, hcA _ (Retract.pt_A ha)⟩
  · rw [core_pt (coreB_iff.mpr ⟨_, hB a ha, hcA _ (Retract.pt_A ha)⟩), hB a ha]; rfl

/-- **The maps of the core are the maps of the codec exactly where the codec meets (R) and (C).**
    The member law of `LawfulCore` reads the member, which a retract does not carry. -/
theorem core_maps_iff (c : Codec V M) :
    ((core c).codec (M := M)).f = c.f ↔
      (∀ {t a}, c.e t = some a → c.p a = some t) ∧ (∀ {a t}, c.p a = some t → (c.e t).isSome) := by
  constructor
  · intro hf
    have he : ((core c).codec (M := M)).e = c.e := congrFun hf Orient.host
    have hp : ((core c).codec (M := M)).p = c.p := congrFun hf Orient.dual
    refine ⟨fun {t a} h => ?_, fun {a t} h => ?_⟩
    · rw [← he] at h
      obtain ⟨hA, rfl⟩ := Retract.codec_e.mp h
      rw [← hp]
      exact Retract.codec_p.mpr ⟨Retract.et_B hA, Retract.pt_et hA⟩
    · rw [← hp] at h
      obtain ⟨hB, rfl⟩ := Retract.codec_p.mp h
      rw [← he, Retract.codec_e_isSome]
      exact Retract.pt_A hB
  · rintro ⟨hR, hC⟩
    funext o x
    cases o using Orient.both
    · show ((core c).codec (M := M)).e x = c.e x
      rw [core_e]
      rcases Option.eq_none_or_eq_some (c.e x) with hx | ⟨a, hx⟩
      · rw [hx]; split <;> rfl
      · rw [if_pos (coreA_iff.mpr ⟨a, hx, hR hx⟩)]
    · show ((core c).codec (M := M)).p x = c.p x
      rw [core_p]
      rcases Option.eq_none_or_eq_some (c.p x) with hx | ⟨t, hx⟩
      · rw [hx]; split <;> rfl
      · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hC hx)
        rw [if_pos (coreB_iff.mpr ⟨t, hx, coreA_iff.mpr ⟨a', ha', hR ha'⟩⟩)]

end Core

end Retract

end Calculus.Alg
