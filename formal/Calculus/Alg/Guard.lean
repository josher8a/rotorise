import Calculus.Alg.Select

/-!
# The guard of a selection: the free Boolean algebra and the certificate

A guard is a formula of the free Boolean algebra `F A` over atoms `A`. An evaluator of the atoms on a
datum gives the evaluation of a formula (`F.eval`), a homomorphism into `Bool`. The bits of a formula
(`F.bits`) read two bits of each atom: whether the atom can hold, and whether it can fail. The bits
are sound (`F.bits_sound`): from sound bits of the atoms, a formula with the bit `false` cannot hold
or cannot fail.

`cert_exact` states the certificate of a guard over any family of codecs: where the guard holds on
each datum of each kept option, and each other option is dropped by a sound witness, the guard holds
exactly on the guard `preS` of the kept options.
-/

namespace Calculus.Alg

/-- **The free Boolean algebra over the atoms `A`**: an atom, NOT, OR, AND, and `bot`. -/
inductive F (A : Type) where
  | cond (a : A)
  | not (p : F A)
  | or (p q : F A)
  | and (p q : F A)
  | bot
  deriving DecidableEq

section FBA
variable {I A : Type}

/-- **The evaluation of a formula**: the homomorphism of Boolean algebras into `Bool` that extends
    the evaluator of the atoms. -/
def F.eval (ev : A → I → Bool) : F A → I → Bool
  | .cond a, i => ev a i
  | .not p, i => !p.eval ev i
  | .or p q, i => p.eval ev i || q.eval ev i
  | .and p q, i => p.eval ev i && q.eval ev i
  | .bot, _ => false

/-- **The bits of a formula**, from the bits of each atom: whether it can hold, and whether it can
    fail. -/
def F.bits (v : A → Bool × Bool) : F A → Bool × Bool
  | .cond a => v a
  | .not p => let r := p.bits v; (r.2, r.1)
  | .or p q => let a := p.bits v; let b := q.bits v; (a.1 || b.1, a.2 && b.2)
  | .and p q => let a := p.bits v; let b := q.bits v; (a.1 && b.1, a.2 || b.2)
  | .bot => (false, true)

/-- Two bits are sound for a Boolean: the first bit `false` excludes `true`, and the second bit
    `false` excludes `false`. -/
def OK (b : Bool × Bool) (x : Bool) : Prop := (b.1 = false → x = false) ∧ (b.2 = false → x = true)

/-- **The bits of a formula are sound** where the bits of each atom are sound. -/
theorem F.bits_sound {v : A → Bool × Bool} {ev : A → I → Bool} {i : I} (hv : ∀ a, OK (v a) (ev a i)) :
    ∀ p : F A, OK (p.bits v) (p.eval ev i)
  | .cond a => hv a
  | .bot => ⟨fun _ => rfl, fun h => nomatch h⟩
  | .not p => by
      have hp := F.bits_sound hv p
      simp only [OK, F.bits, F.eval] at hp ⊢
      revert hp; cases p.eval ev i <;> simp
  | .or p q => by
      have hp := F.bits_sound hv p; have hq := F.bits_sound hv q
      simp only [OK, F.bits, F.eval] at hp hq ⊢
      revert hp hq; cases p.eval ev i <;> cases q.eval ev i <;> cases (p.bits v).1 <;>
        cases (p.bits v).2 <;> cases (q.bits v).1 <;> cases (q.bits v).2 <;> simp
  | .and p q => by
      have hp := F.bits_sound hv p; have hq := F.bits_sound hv q
      simp only [OK, F.bits, F.eval] at hp hq ⊢
      revert hp hq; cases p.eval ev i <;> cases q.eval ev i <;> cases (p.bits v).1 <;>
        cases (p.bits v).2 <;> cases (q.bits v).1 <;> cases (q.bits v).2 <;> simp

end FBA

/-- The conjunction of a list of formulas, right nested: one formula alone, and the empty
    conjunction as `not bot`. -/
def F.allOf {A : Type} : List (F A) → F A
  | [] => .not .bot
  | [p] => p
  | p :: q :: ps => .and p (F.allOf (q :: ps))

/-- The conjunction evaluates as the conjunction of its list. -/
theorem F.allOf_eval {I A : Type} (ev : A → I → Bool) (R : I) :
    ∀ ps : List (F A), (F.allOf ps).eval ev R = ps.all (·.eval ev R)
  | [] => rfl
  | [p] => by simp [F.allOf]
  | p :: q :: ps => by
      show (p.eval ev R && (F.allOf (q :: ps)).eval ev R) = _
      rw [F.allOf_eval ev R (q :: ps)]; rfl

/-- A conjunction that holds each conjunct of `cl` is the conjunction of `cl` and of the rest. -/
theorem all_split {β : Type} [DecidableEq β] (f : β → Bool) {cl gs : List β}
    (h : cl.all (fun g => decide (g ∈ gs)) = true) :
    gs.all f = ((gs.filter fun g => decide (g ∉ cl)).all f && cl.all f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at h ⊢
  constructor
  · intro hg; exact ⟨fun x hx => hg x hx.1, fun x hx => hg x (h x hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    cases hm : decide (x ∈ cl) with
    | true => exact h2 x (of_decide_eq_true hm)
    | false => exact h1 x ⟨hx, of_decide_eq_false hm⟩

/-- **The certificate of a guard is exact.** Each option `i` lists its members `mem i`, and the
    members cover each datum that the option reads. A kept option holds the guard on each member
    (`kd`). A dropped option either fails the guard on each member, or covers each held datum by a
    kept option (`dd`), or a kept option covers the whole option (`bd`). On a datum that the union
    reads, the guard `b` then holds exactly where a kept option reads the datum. -/
theorem cert_exact {ι V M : Type} {σ : ι → Type} (o : ι → Codec V M) (keep : ι → Bool)
    {a : V} {b : Bool} (mem : ∀ i, List (σ i)) (dm : ∀ i, σ i → Prop)
    (cover : ∀ i, ((o i).p a).isSome = true → ∃ t ∈ mem i, dm i t)
    (kd dd : ∀ i, σ i → Bool) (bd : ι → Bool)
    (kd_sound : ∀ i t, dm i t → kd i t = true → b = true)
    (dd_sound : ∀ i t, dm i t → dd i t = true → b = true → preS o (fun k => keep k = true) a)
    (bd_sound : ∀ i, bd i = true → ((o i).p a).isSome = true → preS o (fun k => keep k = true) a)
    (hc : ∀ i, (bif keep i then (mem i).all (kd i) else (mem i).all (dd i) || bd i) = true)
    (ha : preS o (fun _ => True) a) :
    b = true ↔ preS o (fun k => keep k = true) a := by
  constructor
  · intro hb
    obtain ⟨i, -, hi⟩ := ha
    have h := hc i
    cases hk : keep i with
    | true => exact ⟨i, hk, hi⟩
    | false =>
      rw [hk, cond_false, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨t, ht, hd⟩ := cover i hi
        exact dd_sound i t hd (List.all_eq_true.mp h t ht) hb
      · exact bd_sound i h hi
  · rintro ⟨i, hk, hi⟩
    have h := hc i
    rw [hk, cond_true] at h
    obtain ⟨t, ht, hd⟩ := cover i hi
    exact kd_sound i t hd (List.all_eq_true.mp h t ht)

end Calculus.Alg
