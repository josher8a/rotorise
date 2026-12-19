import Calculus.Alg.Codec

/-!
# The retract: the object of the codec algebra, and its encoding into `Codec`

A retract of the carrier `V` is two decidable subsets of `V`, the write domain `A` and the read
domain `B`, a write from `A` to `B`, and a read from `B` to `A` that inverts the write. The retract
carries no held set and no member. The encoding `Retract.codec` stamps the write domain as the held
set and the top as the member, as `solve` does, so each comparison with a former of `Codec` is an
equation of the maps `f`.

* `Retract.codec_core`: the encoding of each retract meets the core laws. The core laws are no
  premise of a construction on retracts: each retract has them by its type.
* `Retract.ofCodec` reads a retract off a codec with the core laws, and `Retract.codec_ofCodec` is
  the round trip at the maps. The round trip is whole at a codec in the form of `solve`
  (`Retract.codec_ofCodec_eq`).
* `Retract.Le` orders two retracts by restriction: the domains grow, and the maps agree on the
  smaller domains. The order is the inclusion of the two graphs of the encoding.
* `Retract.stage` iterates an operator on the empty retract. For a monotone operator the stages form
  a chain, and `Retract.solve` reads each input at the stage that a bound names. The solution meets
  the core laws by `Retract.codec_core` at one stage, with no graded invariant.
* `Retract.Bij`: the retract is a bijection. The encoding meets the full laws exactly where the
  retract is a bijection, and the solution of an operator that keeps the bijection meets them.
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

/-- **The encoding of each retract meets the core laws.** The member law holds at the top. -/
theorem codec_core (r : Retract V) (member : V → M) : LawfulCore member r.codec where
  retract he := by
    obtain ⟨hA, rfl⟩ := codec_e.mp he
    exact codec_p.mpr ⟨et_B hA, pt_et hA⟩
  canon hp := by
    obtain ⟨hB, rfl⟩ := codec_p.mp hp
    rw [codec_e_isSome]; exact pt_A hB
  writes hμ := nomatch hμ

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

/-- **The round trip**: the encoding of the retract of a codec has the maps of the codec. -/
theorem codec_ofCodec (c : Codec V M) {member : V → M} (h : LawfulCore member c) :
    ((ofCodec c h).codec (M := M)).f = c.f := by
  funext o x
  cases o using Orient.both
  · show (if (c.e x).isSome = true then some ((ofCodec c h).et x) else none) = c.e x
    rcases Bool.eq_false_or_eq_true ((c.e x).isSome) with hs | hs
    · rw [if_pos hs, et_of (r := ofCodec c h) hs]; exact Option.some_get hs
    · rw [if_neg (by simp [hs])]; exact (Option.not_isSome_iff_eq_none.mp (by simp [hs])).symm
  · show (if (c.p x).isSome = true then some ((ofCodec c h).pt x) else none) = c.p x
    rcases Bool.eq_false_or_eq_true ((c.p x).isSome) with hs | hs
    · rw [if_pos hs, pt_of (r := ofCodec c h) hs]; exact Option.some_get hs
    · rw [if_neg (by simp [hs])]; exact (Option.not_isSome_iff_eq_none.mp (by simp [hs])).symm

/-- **The round trip is whole** at a codec whose held set is its write domain and whose member is
    the top, which is the form of `solve`. -/
theorem codec_ofCodec_eq (c : Codec V M) {member : V → M} (h : LawfulCore member c)
    (hT : ∀ v, c.T v ↔ (c.e v).isSome = true) (hμ : c.μ = none) : (ofCodec c h).codec = c := by
  have hf := codec_ofCodec c h
  exact Codec.ext (funext fun v => propext (hT v).symm) hμ.symm (congrFun hf Orient.host)
    (congrFun hf Orient.dual)

/-! ## The order by restriction -/

/-- **The order by restriction**: the domains of the smaller retract are inside the domains of the
    larger, and the maps agree on the smaller domains. -/
structure Le (r r' : Retract V) : Prop where
  A : ∀ v, r.A v = true → r'.A v = true
  e : ∀ v, r.A v = true → r'.et v = r.et v
  B : ∀ a, r.B a = true → r'.B a = true
  p : ∀ a, r.B a = true → r'.pt a = r.pt a

/-- The order is reflexive. -/
theorem Le.refl (r : Retract V) : r.Le r :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩

/-- The order is transitive. -/
theorem Le.trans {r₁ r₂ r₃ : Retract V} (h₁ : r₁.Le r₂) (h₂ : r₂.Le r₃) : r₁.Le r₃ :=
  ⟨fun v h => h₂.A v (h₁.A v h), fun v h => (h₂.e v (h₁.A v h)).trans (h₁.e v h),
    fun a h => h₂.B a (h₁.B a h), fun a h => (h₂.p a (h₁.B a h)).trans (h₁.p a h)⟩

/-- **The order is the inclusion of the graphs of the encoding**, at each orientation. -/
theorem Le.graph {r r' : Retract V} (h : r.Le r') {o : Orient} {x y : V}
    (hf : (r.codec (M := M)).f o x = some y) : (r'.codec (M := M)).f o x = some y := by
  cases o using Orient.both
  · obtain ⟨hA, rfl⟩ := codec_e.mp hf
    exact codec_e.mpr ⟨h.A x hA, h.e x hA⟩
  · obtain ⟨hB, rfl⟩ := codec_p.mp hf
    exact codec_p.mpr ⟨h.B x hB, h.p x hB⟩

/-- An operator on retracts is monotone for the order by restriction. -/
def Mono (F : Retract V → Retract V) : Prop := ∀ r r', r.Le r' → (F r).Le (F r')

/-- **The empty retract**: the two domains are empty. -/
def empty : Retract V where
  A _ := false
  B _ := false
  e s := absurd s.2 Bool.false_ne_true
  p d := absurd d.2 Bool.false_ne_true
  retract s := absurd s.2 Bool.false_ne_true

/-- The empty retract is below each retract. -/
theorem empty_le (r : Retract V) : (empty : Retract V).Le r :=
  ⟨fun _ h => absurd h Bool.false_ne_true, fun _ h => absurd h Bool.false_ne_true,
    fun _ h => absurd h Bool.false_ne_true, fun _ h => absurd h Bool.false_ne_true⟩

/-! ## The chain and the solution -/

/-- **The stages** of an operator: the iterates of the operator on the empty retract. The index
    counts the unfoldings of the scope. The stage `sysStage` of a system of codecs is indexed by
    the depth of a value instead. -/
def stage (F : Retract V → Retract V) : Nat → Retract V
  | 0 => empty
  | n + 1 => F (stage F n)

section Chain
variable {F : Retract V → Retract V}

/-- A stage is below the next stage. -/
theorem stage_succ (hF : Mono F) : ∀ n, (stage F n).Le (stage F (n + 1))
  | 0 => empty_le _
  | n + 1 => hF _ _ (stage_succ hF n)

/-- **The chain**: a later stage extends an earlier stage. -/
theorem stage_mono (hF : Mono F) {n m : Nat} (h : n ≤ m) : (stage F n).Le (stage F m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Le.refl _
  | succ k ih => exact (ih (Nat.le_add_right _ _)).trans (stage_succ hF (n + k))

/-- **A bound** of the chain: each value of a domain of a stage is in the same domain at the stage
    that `N` names. -/
def Bounded (F : Retract V → Retract V) (N : V → Nat) : Prop :=
  ∀ n v, ((stage F n).A v = true → (stage F (N v)).A v = true) ∧
    ((stage F n).B v = true → (stage F (N v)).B v = true)

/-- **The solution under a bound**: each input is read at the stage that `N` names. The write
    domain is the held set, and the top is the member. -/
def solve (F : Retract V → Retract V) (N : V → Nat) : Codec V M :=
  Codec.ofEP (fun v => (stage F (N v)).A v = true) none
    (fun v => ((stage F (N v)).codec (M := M)).e v) (fun a => ((stage F (N a)).codec (M := M)).p a)

variable {N : V → Nat}

/-- Each write of a stage is a write of the solution. -/
theorem solve_e (hF : Mono F) (hN : Bounded F N) {n : Nat} {x y : V}
    (he : ((stage F n).codec (M := M)).e x = some y) : (solve F N (M := M)).e x = some y := by
  show ((stage F (N x)).codec (M := M)).e x = some y
  obtain ⟨hA, rfl⟩ := codec_e.mp he
  have hA' := (hN n x).1 hA
  refine codec_e.mpr ⟨hA', ?_⟩
  rcases Nat.le_total n (N x) with h | h
  · exact (stage_mono hF h).e x hA
  · exact ((stage_mono hF h).e x hA').symm

/-- Each read of a stage is a read of the solution. -/
theorem solve_p (hF : Mono F) (hN : Bounded F N) {n : Nat} {x y : V}
    (hp : ((stage F n).codec (M := M)).p x = some y) : (solve F N (M := M)).p x = some y := by
  show ((stage F (N x)).codec (M := M)).p x = some y
  obtain ⟨hB, rfl⟩ := codec_p.mp hp
  have hB' := (hN n x).2 hB
  refine codec_p.mpr ⟨hB', ?_⟩
  rcases Nat.le_total n (N x) with h | h
  · exact (stage_mono hF h).p x hB
  · exact ((stage_mono hF h).p x hB').symm

/-- **The solution meets the core laws**, from `codec_core` at one stage. -/
theorem solve_core (hF : Mono F) (hN : Bounded F N) (member : V → M) :
    LawfulCore member (solve F N) where
  retract {t _} he := solve_p hF hN ((codec_core (stage F (N t)) member).retract he)
  canon {a _} hp := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((codec_core (stage F (N a)) member).canon hp)
    rw [solve_e hF hN hb]; rfl
  writes hμ := nomatch hμ

/-- **The solution is the union of the stages**, at each orientation. -/
theorem solve_union (hF : Mono F) (hN : Bounded F N) (o : Orient) (x y : V) :
    (solve F N (M := M)).f o x = some y ↔ ∃ n, ((stage F n).codec (M := M)).f o x = some y := by
  constructor
  · intro h; exact ⟨N x, by cases o using Orient.both <;> exact h⟩
  · rintro ⟨n, h⟩
    cases o using Orient.both
    · exact solve_e hF hN h
    · exact solve_p hF hN h

end Chain

/-! ## The full laws -/

/-- **The bijection**: the write of the read is the identity on the read domain. -/
def Bij (r : Retract V) : Prop := ∀ a, r.B a = true → r.et (r.pt a) = a

/-- The bijection, on the maps of the retract. -/
theorem bij_iff (r : Retract V) : r.Bij ↔ ∀ d, r.e (r.p d) = d := by
  constructor
  · intro h d
    have := h d.1 d.2
    rw [pt_of d.2, et_of (r.p d).2] at this
    exact Subtype.ext this
  · intro h a ha
    rw [pt_of ha, et_of (r.p ⟨a, ha⟩).2]
    exact congrArg Subtype.val (h ⟨a, ha⟩)

/-- **The encoding meets the full laws exactly where the retract is a bijection.** -/
theorem lawful_codec_iff (r : Retract V) (member : V → M) :
    Lawful member (r.codec (M := M)) ↔ r.Bij := by
  constructor
  · intro h a ha
    have := h.canon (codec_p.mpr ⟨ha, rfl⟩)
    exact (codec_e.mp this).2
  · intro h
    refine Lawful.ofRC (codec_core r member).retract (fun hp => ?_) (codec_core r member).writes
    obtain ⟨hB, rfl⟩ := codec_p.mp hp
    exact codec_e.mpr ⟨pt_A hB, h _ hB⟩

/-- Each stage of an operator that keeps the bijection is a bijection. -/
theorem stage_bij {F : Retract V → Retract V} (hK : ∀ r, r.Bij → (F r).Bij) :
    ∀ n, (stage F n).Bij
  | 0 => fun _ h => absurd h Bool.false_ne_true
  | n + 1 => hK _ (stage_bij hK n)

/-- **The solution of an operator that keeps the bijection meets the full laws.** -/
theorem solve_lawful {F : Retract V → Retract V} {N : V → Nat} (hF : Mono F) (hN : Bounded F N)
    (hK : ∀ r, r.Bij → (F r).Bij) (member : V → M) : Lawful member (solve F N (M := M)) :=
  Lawful.ofRC (solve_core hF hN member).retract
    (fun {a _} hp => solve_e hF hN
      (((lawful_codec_iff (stage F (N a)) member).mpr (stage_bij hK (N a))).canon hp))
    (solve_core hF hN member).writes

end Retract

end Calculus.Alg
