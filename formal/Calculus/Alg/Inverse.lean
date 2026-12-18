import Calculus.Alg.Agree
import Calculus.Alg.Relations

/-!
# The inverse monoid of the carrier: composition, the two legs, and the idempotents

A lawful codec is a partial bijection of the carrier (`Lawful.inv`). This file states the structure
that the inverse monoid gives to the codecs. Each law is an equation of the maps `f`, at each
orientation. The held set `T` and the member `μ` are not part of the inverse monoid.

* `Codec.comp` composes two codecs, and `Codec.adapt` is the composite with the pair of an adapter.
* `Codec.dom` and `Codec.ran` are the two legs of a codec: the partial identity on the values that
  the codec writes, and the partial identity on the attributes that the codec reads. A lawful codec is
  an arrow from its domain to its range: `c ∘ dom c = c` and `ran c ∘ c = c`, at each orientation.
* `Codec.inv` swaps the two orientations. On a lawful codec, `dom c = c⁻¹ ∘ c` and
  `ran c = c ∘ c⁻¹`: the two legs are the two idempotents of the inverse monoid.
* A held-free codec is a codec below the identity. Such a codec is its own domain and its own range,
  so the two legs agree there. The two legs also agree at a total iso, so their agreement does not
  mark a held-free codec.
* `idCodec` is the unit, `c ∘ c⁻¹ ∘ c = c`, and the inverse of a lawful codec is unique.
* `Sub` is the natural order of the inverse monoid: `c ≤ d` exactly when `c = d ∘ dom c`. On codecs
  `Sub` is a preorder, and on the maps it is a partial order. Composition and the inverse keep it.
* The lawful idempotents are the codecs below the identity, and two domains commute. The codecs below
  the identity are closed under the meet, and a union of them is their join.
* The composite distributes over a join on each side, with no premise. So the composite of a union
  is the union of the composites, on the maps.
* Under `Carrier`, the domain is inside the held set. The held set can be larger than the domain.
-/

namespace Calculus.Alg

variable {V M : Type} {member : V → M}

/-! ## Composition -/

/-- **The composite** `c ∘ a`: the write of `a`, then the write of `c`; the read of `c`, then the
    read of `a`. The held set is the set that `a` writes into the held set of `c`, and the member is
    the member of `c`. -/
def Codec.comp (c a : Codec V M) : Codec V M :=
  Codec.ofEP (T := fun v => ∃ w, a.e v = some w ∧ c.T w) (μ := c.μ)
    (e := fun v => (a.e v).bind c.e) (p := fun x => (c.p x).bind a.p)

/-- **`adapt` is the composite with the pair of the adapter.** -/
theorem Codec.adapt_eq_comp (c a : Codec V M) : c.adapt a.e a.p = c.comp a := rfl

/-- **A composite of a lawful codec and an inverse pair is lawful.** The pair `a` needs only that
    its two orientations are inverse. Its member is not read, because the composite writes what `c`
    writes. -/
theorem lawful_comp {c a : Codec V M} (hc : Lawful member c)
    (ha : ∀ {o : Orient} {x y : V}, a.f o x = some y → a.f o.op y = some x) :
    Lawful member (c.comp a) :=
  Lawful.ofRC
    (fun {t x} h => by
      simp only [Codec.comp, Codec.ofEP_e, Codec.ofEP_p] at h ⊢
      obtain ⟨w, hw, hcw⟩ := Option.bind_eq_some_iff.mp h
      rw [hc.retract hcw]
      exact ha (o := Orient.host) hw)
    (fun {x t} h => by
      simp only [Codec.comp, Codec.ofEP_e, Codec.ofEP_p] at h ⊢
      obtain ⟨w, hw, haw⟩ := Option.bind_eq_some_iff.mp h
      have hat : a.e t = some w := ha (o := Orient.dual) haw
      rw [hat]
      exact hc.canon hw)
    (fun {μ} hμ {t x} h => by
      simp only [Codec.comp, Codec.ofEP_e, Codec.ofEP_μ] at h hμ
      obtain ⟨w, -, hcw⟩ := Option.bind_eq_some_iff.mp h
      exact hc.writes hμ hcw)

/-- **Composition is associative** at each orientation. The held sets agree as propositions only,
    so the statement reads the maps. -/
theorem Codec.comp_assoc_f (c a b : Codec V M) :
    ∀ o, ((c.comp a).comp b).f o = (c.comp (a.comp b)).f o :=
  Orient.both (P := fun o => ((c.comp a).comp b).f o = (c.comp (a.comp b)).f o)
    (by funext v; simp only [Codec.comp, Codec.ofEP_e]; cases b.e v <;> rfl)
    (by funext x; simp only [Codec.comp, Codec.ofEP_p]; cases c.p x <;> rfl)

/-! ## The two legs -/

/-- **The domain** of a codec: the partial identity on the values that the codec writes. -/
def Codec.dom (c : Codec V M) : Codec V M where
  T v := (c.e v).isSome
  μ := none
  f _ v := if (c.e v).isSome then some v else none

/-- **The range** of a codec: the partial identity on the attributes that the codec reads. -/
def Codec.ran (c : Codec V M) : Codec V M where
  T a := (c.p a).isSome
  μ := none
  f _ a := if (c.p a).isSome then some a else none

/-- The write of the domain, for a rewrite. -/
theorem Codec.dom_e (c : Codec V M) : c.dom.e = fun v => if (c.e v).isSome then some v else none :=
  rfl

/-- The read of the domain, for a rewrite. -/
theorem Codec.dom_p (c : Codec V M) : c.dom.p = fun v => if (c.e v).isSome then some v else none :=
  rfl

/-- The write of the range, for a rewrite. -/
theorem Codec.ran_e (c : Codec V M) : c.ran.e = fun a => if (c.p a).isSome then some a else none :=
  rfl

/-- The read of the range, for a rewrite. -/
theorem Codec.ran_p (c : Codec V M) : c.ran.p = fun a => if (c.p a).isSome then some a else none :=
  rfl

/-- **The domain is below the identity.** -/
theorem Codec.dom_sub_id (c : Codec V M) : Sub c.dom idCodec := fun _ x y h => by
  simp only [Codec.dom] at h
  split at h
  · cases h; rfl
  · cases h

/-- **The range is below the identity.** -/
theorem Codec.ran_sub_id (c : Codec V M) : Sub c.ran idCodec := fun _ x y h => by
  simp only [Codec.ran] at h
  split at h
  · cases h; rfl
  · cases h

/-- **A lawful codec starts at its domain**: `c ∘ dom c = c`, at each orientation. -/
theorem Codec.comp_dom {c : Codec V M} (hc : Lawful member c) :
    ∀ o, (c.comp c.dom).f o = c.f o :=
  Orient.both (P := fun o => (c.comp c.dom).f o = c.f o)
    (show (c.comp c.dom).e = c.e by
      funext v
      simp only [Codec.comp, Codec.ofEP_e, Codec.dom_e]
      cases h : c.e v <;> simp [h])
    (show (c.comp c.dom).p = c.p by
      funext x
      simp only [Codec.comp, Codec.ofEP_p, Codec.dom_p]
      cases h : c.p x with
      | none => rfl
      | some w => simp [hc.canon h])

/-- **A lawful codec ends at its range**: `ran c ∘ c = c`, at each orientation. -/
theorem Codec.ran_comp {c : Codec V M} (hc : Lawful member c) :
    ∀ o, (c.ran.comp c).f o = c.f o :=
  Orient.both (P := fun o => (c.ran.comp c).f o = c.f o)
    (show (c.ran.comp c).e = c.e by
      funext v
      simp only [Codec.comp, Codec.ofEP_e, Codec.ran_e]
      cases h : c.e v with
      | none => rfl
      | some a => simp [hc.retract h])
    (show (c.ran.comp c).p = c.p by
      funext x
      simp only [Codec.comp, Codec.ofEP_p, Codec.ran_p]
      cases h : c.p x <;> simp [h])

/-! ## The inverse -/

/-- **The inverse** of a codec: the same pair, with the two orientations swapped. The held set is the
    set of attributes that the codec reads. -/
def Codec.inv (c : Codec V M) : Codec V M where
  T a := (c.p a).isSome
  μ := none
  f o := c.f o.op

/-- The write of the inverse is the read of the codec. -/
theorem Codec.inv_e (c : Codec V M) : c.inv.e = c.p := rfl

/-- The read of the inverse is the write of the codec. -/
theorem Codec.inv_p (c : Codec V M) : c.inv.p = c.e := rfl

/-- **The inverse of a lawful codec is lawful.** The inverse names no member, so it writes under no
    premise. -/
theorem lawful_inv {c : Codec V M} (hc : Lawful member c) : Lawful member c.inv where
  inv h := hc.inv h
  writes hμ := nomatch hμ

/-- **The domain is `c⁻¹ ∘ c`**, at each orientation. -/
theorem Codec.inv_comp {c : Codec V M} (hc : Lawful member c) :
    ∀ o, (c.inv.comp c).f o = c.dom.f o :=
  Orient.both (P := fun o => (c.inv.comp c).f o = c.dom.f o)
    (show (c.inv.comp c).e = c.dom.e by
      funext v
      simp only [Codec.comp, Codec.ofEP_e, Codec.inv_e, Codec.dom_e]
      cases h : c.e v with
      | none => rfl
      | some a => simp [hc.retract h])
    (show (c.inv.comp c).p = c.dom.p by
      funext v
      simp only [Codec.comp, Codec.ofEP_p, Codec.inv_p, Codec.dom_p]
      cases h : c.e v with
      | none => rfl
      | some a => simp [hc.retract h])

/-- **The range is `c ∘ c⁻¹`**, at each orientation. -/
theorem Codec.comp_inv {c : Codec V M} (hc : Lawful member c) :
    ∀ o, (c.comp c.inv).f o = c.ran.f o :=
  Orient.both (P := fun o => (c.comp c.inv).f o = c.ran.f o)
    (show (c.comp c.inv).e = c.ran.e by
      funext a
      simp only [Codec.comp, Codec.ofEP_e, Codec.inv_e, Codec.ran_e]
      cases h : c.p a with
      | none => rfl
      | some v => simp [hc.canon h])
    (show (c.comp c.inv).p = c.ran.p by
      funext a
      simp only [Codec.comp, Codec.ofEP_p, Codec.inv_p, Codec.ran_p]
      cases h : c.p a with
      | none => rfl
      | some v => simp [hc.canon h])

/-! ## The inverse monoid -/

/-- **The identity is a right unit**, at each orientation. -/
theorem Codec.comp_id_f (c : Codec V M) : ∀ o, (c.comp idCodec).f o = c.f o :=
  Orient.both (P := fun o => (c.comp idCodec).f o = c.f o) rfl
    (by funext x; change (c.p x).bind (fun y => some y) = c.p x; cases c.p x <;> rfl)

/-- **The identity is a left unit**, at each orientation. -/
theorem Codec.id_comp_f (c : Codec V M) : ∀ o, (idCodec.comp c).f o = c.f o :=
  Orient.both (P := fun o => (idCodec.comp c).f o = c.f o)
    (by funext x; change (c.e x).bind (fun y => some y) = c.e x; cases c.e x <;> rfl) rfl

/-- **The inverse is an involution**, at each orientation. -/
theorem Codec.inv_inv_f (c : Codec V M) : ∀ o, c.inv.inv.f o = c.f o := fun _ => rfl

/-- **The inverse reverses a composite**: `(c ∘ a)⁻¹ = a⁻¹ ∘ c⁻¹`, at each orientation. -/
theorem Codec.inv_comp_rev_f (c a : Codec V M) :
    ∀ o, (c.comp a).inv.f o = (a.inv.comp c.inv).f o :=
  Orient.both (P := fun o => (c.comp a).inv.f o = (a.inv.comp c.inv).f o) rfl rfl

/-- **A composite of two lawful codecs is lawful.** -/
theorem lawful_comp_lawful {c a : Codec V M} (hc : Lawful member c) (ha : Lawful member a) :
    Lawful member (c.comp a) := lawful_comp hc ha.inv

/-- **A lawful codec is regular**: `c ∘ c⁻¹ ∘ c = c`, at each orientation. -/
theorem Codec.comp_inv_comp {c : Codec V M} (hc : Lawful member c) :
    ∀ o, (c.comp (c.inv.comp c)).f o = c.f o :=
  Orient.both (P := fun o => (c.comp (c.inv.comp c)).f o = c.f o)
    (by funext v; change ((c.e v).bind c.p).bind c.e = c.e v
        cases h : c.e v with
        | none => rfl
        | some a => simp [hc.retract h, h])
    (by funext a; change (c.p a).bind (fun x => (c.e x).bind c.p) = c.p a
        cases h : c.p a with
        | none => rfl
        | some v => simp [hc.canon h, h])

/-- **The inverse of a lawful codec is unique**: a lawful `d` with `c ∘ d ∘ c = c` and
    `d ∘ c ∘ d = d` is `c⁻¹`, at each orientation. -/
theorem Codec.inv_unique {c d : Codec V M} (hc : Lawful member c) (hd : Lawful member d)
    (h1 : ∀ o, (c.comp (d.comp c)).f o = c.f o) (h2 : ∀ o, (d.comp (c.comp d)).f o = d.f o) :
    ∀ o, d.f o = c.inv.f o := by
  have key : ∀ a v, d.e a = some v ↔ c.p a = some v := by
    intro a v; constructor
    · intro h
      have := congrFun (h2 Orient.host) a
      change ((d.e a).bind c.e).bind d.e = d.e a at this
      rw [h] at this
      change (c.e v).bind d.e = some v at this
      cases hcv : c.e v with
      | none => rw [hcv] at this; cases this
      | some u =>
        rw [hcv] at this
        change d.e u = some v at this
        have : u = a := Option.some.inj ((hd.retract this).symm.trans (hd.retract h))
        subst this; exact hc.retract hcv
    · intro h
      have hv := hc.canon h
      have := congrFun (h1 Orient.host) v
      change ((c.e v).bind d.e).bind c.e = c.e v at this
      rw [hv] at this
      change (d.e a).bind c.e = some a at this
      cases hda : d.e a with
      | none => rw [hda] at this; cases this
      | some w =>
        rw [hda] at this
        change c.e w = some a at this
        have : w = v := Option.some.inj ((hc.retract this).symm.trans (hc.retract hv))
        subst this; rfl
  refine Orient.both (P := fun o => d.f o = c.inv.f o) ?_ ?_
  · funext a; change d.e a = c.p a
    cases h : c.p a with
    | none => cases h' : d.e a with
      | none => rfl
      | some v => rw [(key a v).mp h'] at h; cases h
    | some v => exact (key a v).mpr h
  · funext v; change d.p v = c.e v
    cases h : c.e v with
    | none => cases h' : d.p v with
      | none => rfl
      | some a => rw [hc.canon ((key a v).mp (hd.canon h'))] at h; cases h
    | some a => exact hd.retract ((key a v).mpr (hc.retract h))

/-- **A held-free codec is its own domain.** A lawful codec below the identity sends a datum only
    to itself, so its write and its read act at the same data. -/
theorem Codec.dom_f_of_sub_id {c : Codec V M} (hc : Lawful member c) (hs : Sub c idCodec) :
    ∀ o, c.dom.f o = c.f o := by
  have fix : ∀ {o x y}, c.f o x = some y → y = x := fun {o x y} h => by
    have := hs o x y h
    simp only [idCodec, Option.some.injEq] at this
    exact this.symm
  refine Orient.both (P := fun o => c.dom.f o = c.f o) ?_ ?_
  · show c.dom.e = c.e
    funext x
    simp only [Codec.dom_e]
    cases h : c.e x with
    | none => rfl
    | some y => simp [fix (o := Orient.host) h]
  · show c.dom.p = c.p
    funext x
    simp only [Codec.dom_p]
    cases h : c.p x with
    | none =>
      cases he : c.e x with
      | none => rfl
      | some y =>
        have hy := fix (o := Orient.host) he
        subst hy
        rw [hc.retract he] at h
        cases h
    | some y =>
      have hy := fix (o := Orient.dual) h
      subst hy
      simp [hc.canon h]

/-- **A held-free codec is its own range.** -/
theorem Codec.ran_f_of_sub_id {c : Codec V M} (hc : Lawful member c) (hs : Sub c idCodec) :
    ∀ o, c.ran.f o = c.f o := by
  have fix : ∀ {o x y}, c.f o x = some y → y = x := fun {o x y} h => by
    have := hs o x y h
    simp only [idCodec, Option.some.injEq] at this
    exact this.symm
  refine Orient.both (P := fun o => c.ran.f o = c.f o) ?_ ?_
  · show c.ran.e = c.e
    funext x
    simp only [Codec.ran_e]
    cases h : c.e x with
    | none =>
      cases hp : c.p x with
      | none => rfl
      | some y =>
        have hy := fix (o := Orient.dual) hp
        subst hy
        rw [hc.canon hp] at h
        cases h
    | some y =>
      have hy := fix (o := Orient.host) h
      subst hy
      simp [hc.retract h]
  · show c.ran.p = c.p
    funext x
    simp only [Codec.ran_p]
    cases h : c.p x with
    | none => rfl
    | some y => simp [fix (o := Orient.dual) h]

/-- **The two legs agree on a held-free codec.** -/
theorem Codec.dom_f_eq_ran_f {c : Codec V M} (hc : Lawful member c) (hs : Sub c idCodec) :
    ∀ o, c.dom.f o = c.ran.f o := fun o =>
  (Codec.dom_f_of_sub_id hc hs o).trans (Codec.ran_f_of_sub_id hc hs o).symm

/-- **The two legs also agree off the identity.** The swap of `Bool` is lawful and is not below the
    identity, and its domain and its range are both the identity. So the agreement of the two legs
    does not mark a held-free codec: only an adapter that moves the set of data separates them. -/
theorem legs_agree_off_the_identity :
    ∃ c : Codec Bool Unit, Lawful (fun _ => ()) c ∧ ¬ Sub c idCodec ∧ ∀ o, c.dom.f o = c.ran.f o :=
  ⟨⟨fun _ => True, none, fun _ b => some (!b)⟩,
    Lawful.ofRC
      (fun {t a} h => by
        change some (!t) = some a at h
        cases h
        change some (!!t) = some t
        rw [Bool.not_not])
      (fun {a t} h => by
        change some (!a) = some t at h
        cases h
        change some (!!a) = some a
        rw [Bool.not_not])
      (fun hμ => by cases hμ),
    fun h => by
      have := h Orient.host true false rfl
      simp [idCodec] at this,
    fun _ => rfl⟩

/-! ## The natural order -/

/-- **`Sub` is the natural order of the inverse monoid**: `c ≤ d` exactly when `c = d ∘ dom c`, at each
    orientation. So the order of graph inclusion is not a choice of the model: composition and the
    domain force the order, and the meet and the join of a compatible family are taken in that order.
    The direction from the equation to `Sub` reads no law. The direction from `Sub` to the equation
    reads the laws of both codecs: a read of `d` that `c` does not make reaches no datum that `c`
    writes. -/
theorem Codec.sub_iff_comp_dom {c d : Codec V M} (hc : Lawful member c) (hd : Lawful member d) :
    Sub c d ↔ ∀ o, c.f o = (d.comp c.dom).f o := by
  constructor
  · intro hs
    refine Orient.both (P := fun o => c.f o = (d.comp c.dom).f o) ?_ ?_
    · show c.e = (d.comp c.dom).e
      funext v
      simp only [Codec.comp, Codec.ofEP_e, Codec.dom_e]
      cases h : c.e v with
      | none => simp
      | some a =>
        have hde : d.e v = some a := hs Orient.host v a h
        simp [hde]
    · show c.p = (d.comp c.dom).p
      funext x
      simp only [Codec.comp, Codec.ofEP_p, Codec.dom_p]
      cases h : c.p x with
      | some w =>
        have hdp : d.p x = some w := hs Orient.dual x w h
        simp [hdp, hc.canon h]
      | none =>
        cases hdp : d.p x with
        | none => rfl
        | some w =>
          cases he : c.e w with
          | none => simp [he]
          | some a =>
            have h1 : d.e w = some a := hs Orient.host w a he
            have h2 : d.e w = some x := hd.canon hdp
            obtain rfl : a = x := Option.some.inj (h1.symm.trans h2)
            rw [hc.retract he] at h
            cases h
  · intro he
    refine Orient.both (P := fun o => ∀ x y, c.f o x = some y → d.f o x = some y) ?_ ?_
    · intro x y h
      rw [he Orient.host] at h
      change (d.comp c.dom).e x = some y at h
      simp only [Codec.comp, Codec.ofEP_e, Codec.dom_e] at h
      cases hce : c.e x with
      | none => simp [hce] at h
      | some a =>
        simp [hce] at h
        exact h
    · intro x y h
      rw [he Orient.dual] at h
      change (d.comp c.dom).p x = some y at h
      simp only [Codec.comp, Codec.ofEP_p, Codec.dom_p] at h
      obtain ⟨w, hw, hif⟩ := Option.bind_eq_some_iff.mp h
      split at hif
      · cases hif
        exact hw
      · cases hif

/-- **`Sub` is antisymmetric on the maps**: two codecs below each other have one map at each
    orientation. The held set and the member can differ. -/
theorem Codec.sub_antisymm_f {c d : Codec V M} (h : Sub c d) (h' : Sub d c) :
    ∀ o, c.f o = d.f o :=
  fun o => funext fun x => by
    cases hc : c.f o x with
    | none => cases hd : d.f o x with
      | none => rfl
      | some y => rw [h' o x y hd] at hc; cases hc
    | some y => exact (h o x y hc).symm

/-- **Composition keeps the order**: `c ≤ c'` and `a ≤ a'` give `c ∘ a ≤ c' ∘ a'`. -/
theorem Codec.sub_comp {c c' a a' : Codec V M} (hc : Sub c c') (ha : Sub a a') :
    Sub (c.comp a) (c'.comp a') := by
  refine Orient.both
    (P := fun o => ∀ x y, (c.comp a).f o x = some y → (c'.comp a').f o x = some y) ?_ ?_
  · intro x y h
    change (a.e x).bind c.e = some y at h; change (a'.e x).bind c'.e = some y
    obtain ⟨w, hw, hcw⟩ := Option.bind_eq_some_iff.mp h
    have h' : a'.e x = some w := ha Orient.host x w hw
    rw [h']; exact hc Orient.host w y hcw
  · intro x y h
    change (c.p x).bind a.p = some y at h; change (c'.p x).bind a'.p = some y
    obtain ⟨w, hw, haw⟩ := Option.bind_eq_some_iff.mp h
    have h' : c'.p x = some w := hc Orient.dual x w hw
    rw [h']; exact ha Orient.dual w y haw

/-- **The inverse keeps the order.** -/
theorem Codec.sub_inv {c d : Codec V M} (h : Sub c d) : Sub c.inv d.inv := fun o => h o.op

/-! ## The idempotents -/

/-- **Two domains commute**, at each orientation, with no law. -/
theorem Codec.dom_comm (c d : Codec V M) :
    ∀ o, (c.dom.comp d.dom).f o = (d.dom.comp c.dom).f o :=
  Orient.both (P := fun o => (c.dom.comp d.dom).f o = (d.dom.comp c.dom).f o)
    (by funext v; simp only [Codec.comp, Codec.ofEP_e, Codec.dom_e]
        cases h1 : (c.e v).isSome <;> cases h2 : (d.e v).isSome <;> simp [h1, h2])
    (by funext v; simp only [Codec.comp, Codec.ofEP_p, Codec.dom_p]
        cases h1 : (c.e v).isSome <;> cases h2 : (d.e v).isSome <;> simp [h1, h2])

/-- **A codec below the identity is idempotent**, at each orientation, with no law. -/
theorem idem_of_sub_id {c : Codec V M} (hs : Sub c idCodec) : ∀ o, (c.comp c).f o = c.f o := by
  have fix : ∀ {o x y}, c.f o x = some y → y = x := fun {o x y} h => by
    have := hs o x y h; simp only [idCodec, Option.some.injEq] at this; exact this.symm
  refine Orient.both (P := fun o => (c.comp c).f o = c.f o) ?_ ?_
  · funext x; change (c.e x).bind c.e = c.e x
    cases h : c.e x with
    | none => rfl
    | some y => have := fix (o := Orient.host) h; subst this; simp [h]
  · funext x; change (c.p x).bind c.p = c.p x
    cases h : c.p x with
    | none => rfl
    | some y => have := fix (o := Orient.dual) h; subst this; simp [h]

/-- **A lawful idempotent is below the identity**, so the identity is the top of the lawful
    idempotents. -/
theorem sub_id_of_idem {c : Codec V M} (hc : Lawful member c)
    (hi : ∀ o, (c.comp c).f o = c.f o) : Sub c idCodec := by
  have he : ∀ x y, c.e x = some y → y = x := fun x y h => by
    have h2 : ((c.e x).bind c.e) = c.e x := congrFun (hi Orient.host) x
    rw [h] at h2
    have h3 : c.e y = some y := by simpa using h2
    exact Option.some.inj ((hc.retract h3).symm.trans (hc.retract h))
  refine Orient.both (P := fun o => ∀ x y, c.f o x = some y → idCodec.f o x = some y) ?_ ?_
  · intro x y h; rw [he x y h]; rfl
  · intro x y h
    have := he y x (hc.canon h); subst this; rfl

/-- **The idempotents are closed under the meet.** -/
theorem sub_id_meet [DecidableEq V] {c d : Codec V M} (hs : Sub c idCodec) :
    Sub (c.meet d) idCodec := fun o x y h => hs o x y (sub_meet_left o x y h)

/-- **A union of idempotents is their join.** Two codecs below the identity send a datum only to
    itself, so every family of them agrees at each orientation, and the first admitter is the
    join. -/
theorem isJoin_of_sub_id {os : List (Codec V M)} (hs : ∀ c ∈ os, Sub c idCodec) (μ : Option M) :
    IsJoin os (altCodec os μ) := by
  have agree : ∀ o, PAgree o os := fun o c hc d hd x y z hy hz => by
    have h1 := hs c hc o x y hy
    have h2 := hs d hd o x z hz
    simp only [idCodec, Option.some.injEq] at h1 h2
    exact h1.symm.trans h2
  exact altCodec_eq_join μ (agree Orient.host) (agree Orient.dual)

/-! ## The composite and the join

The composite distributes over a join on each side, with no premise: a join is a union of graphs,
and the composite of graphs distributes over a union. So the composite of a union is the union of
the composites, on the maps. -/

/-- **The composite distributes over a join from the right.** -/
theorem comp_join_right {os : List (Codec V M)} {j a : Codec V M} (h : IsJoin os j) :
    IsJoin (os.map (·.comp a)) (j.comp a) := by
  refine Orient.both (P := fun o => ∀ x y, (j.comp a).f o x = some y ↔
    ∃ c ∈ os.map (·.comp a), c.f o x = some y) ?_ ?_
  · intro x y
    constructor
    · intro hy
      have hy' : (a.e x).bind j.e = some y := hy
      obtain ⟨w, hw, hj⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨c, hc, hcy⟩ := (h Orient.host w y).1 hj
      refine ⟨c.comp a, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      show (a.e x).bind c.e = some y
      rw [hw]; exact hcy
    · rintro ⟨d, hd, hy⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have hy' : (a.e x).bind c.e = some y := hy
      obtain ⟨w, hw, hcw⟩ := Option.bind_eq_some_iff.mp hy'
      show (a.e x).bind j.e = some y
      rw [hw]; exact (h Orient.host w y).2 ⟨c, hc, hcw⟩
  · intro x y
    constructor
    · intro hy
      have hy' : (j.p x).bind a.p = some y := hy
      obtain ⟨w, hj, hw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨c, hc, hcy⟩ := (h Orient.dual x w).1 hj
      refine ⟨c.comp a, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      show (c.p x).bind a.p = some y
      have hcy' : c.p x = some w := hcy
      rw [hcy']; exact hw
    · rintro ⟨d, hd, hy⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have hy' : (c.p x).bind a.p = some y := hy
      obtain ⟨w, hcw, hw⟩ := Option.bind_eq_some_iff.mp hy'
      show (j.p x).bind a.p = some y
      have hjw : j.p x = some w := (h Orient.dual x w).2 ⟨c, hc, hcw⟩
      rw [hjw]; exact hw

/-- **The composite distributes over a join from the left.** -/
theorem comp_join_left {os : List (Codec V M)} {j c : Codec V M} (h : IsJoin os j) :
    IsJoin (os.map (c.comp ·)) (c.comp j) := by
  refine Orient.both (P := fun o => ∀ x y, (c.comp j).f o x = some y ↔
    ∃ d ∈ os.map (c.comp ·), d.f o x = some y) ?_ ?_
  · intro x y
    constructor
    · intro hy
      have hy' : (j.e x).bind c.e = some y := hy
      obtain ⟨w, hw, hc⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨d, hd, hdw⟩ := (h Orient.host x w).1 hw
      refine ⟨c.comp d, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
      have hdw' : d.e x = some w := hdw
      show (d.e x).bind c.e = some y
      rw [hdw']; exact hc
    · rintro ⟨d', hd', hy⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
      have hy' : (d.e x).bind c.e = some y := hy
      obtain ⟨w, hw, hcw⟩ := Option.bind_eq_some_iff.mp hy'
      have hj : j.e x = some w := (h Orient.host x w).2 ⟨d, hd, hw⟩
      show (j.e x).bind c.e = some y
      rw [hj]; exact hcw
  · intro x y
    constructor
    · intro hy
      have hy' : (c.p x).bind j.p = some y := hy
      obtain ⟨w, hw, hjw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨d, hd, hdw⟩ := (h Orient.dual w y).1 hjw
      refine ⟨c.comp d, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
      show (c.p x).bind d.p = some y
      rw [hw]; exact hdw
    · rintro ⟨d', hd', hy⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
      have hy' : (c.p x).bind d.p = some y := hy
      obtain ⟨w, hw, hdw⟩ := Option.bind_eq_some_iff.mp hy'
      show (c.p x).bind j.p = some y
      rw [hw]; exact (h Orient.dual w y).2 ⟨d, hd, hdw⟩

/-- The left composite keeps the agreement, at each orientation. -/
theorem agree_comp_left (c : Codec V M) {d d' : Codec V M} :
    ∀ o, Agree o d d' → Agree o (c.comp d) (c.comp d') :=
  Orient.both (P := fun o => Agree o d d' → Agree o (c.comp d) (c.comp d'))
    (fun h x y z hy hz => by
      have hy' : (d.e x).bind c.e = some y := hy
      have hz' : (d'.e x).bind c.e = some z := hz
      obtain ⟨w, hw, hcw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨w', hw', hcw'⟩ := Option.bind_eq_some_iff.mp hz'
      have := h x w w' hw hw'
      subst this
      exact Option.some.inj (hcw.symm.trans hcw'))
    (fun h x y z hy hz => by
      have hy' : (c.p x).bind d.p = some y := hy
      have hz' : (c.p x).bind d'.p = some z := hz
      obtain ⟨w, hw, hdw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨w', hw', hdw'⟩ := Option.bind_eq_some_iff.mp hz'
      have := Option.some.inj (hw.symm.trans hw')
      subst this
      exact h w y z hdw hdw')

/-- The right composite keeps the agreement, at each orientation. -/
theorem agree_comp_right (a : Codec V M) {d d' : Codec V M} :
    ∀ o, Agree o d d' → Agree o (d.comp a) (d'.comp a) :=
  Orient.both (P := fun o => Agree o d d' → Agree o (d.comp a) (d'.comp a))
    (fun h x y z hy hz => by
      have hy' : (a.e x).bind d.e = some y := hy
      have hz' : (a.e x).bind d'.e = some z := hz
      obtain ⟨w, hw, hdw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨w', hw', hdw'⟩ := Option.bind_eq_some_iff.mp hz'
      have := Option.some.inj (hw.symm.trans hw')
      subst this
      exact h w y z hdw hdw')
    (fun h x y z hy hz => by
      have hy' : (d.p x).bind a.p = some y := hy
      have hz' : (d'.p x).bind a.p = some z := hz
      obtain ⟨w, hw, haw⟩ := Option.bind_eq_some_iff.mp hy'
      obtain ⟨w', hw', haw'⟩ := Option.bind_eq_some_iff.mp hz'
      have := h x w w' hw hw'
      subst this
      exact Option.some.inj (haw.symm.trans haw'))

/-- Two joins of one family have one map. -/
theorem isJoin_unique {os : List (Codec V M)} {j j' : Codec V M} (h : IsJoin os j)
    (h' : IsJoin os j') : j.f = j'.f := by
  funext o x
  exact option_eq_of_some_iff fun y => (h o x y).trans (h' o x y).symm

/-- **The composite of a union is the union of the composites**, on the maps, where the family
    agrees at both orientations. -/
theorem comp_altCodec_left (c : Codec V M) {os : List (Codec V M)} (μ μ' : Option M)
    (hh : PAgree .host os) (hd : PAgree .dual os) :
    (c.comp (altCodec os μ)).f = (altCodec (os.map (c.comp ·)) μ').f :=
  isJoin_unique (comp_join_left (altCodec_eq_join μ hh hd))
    (altCodec_eq_join μ'
      (fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        exact agree_comp_left c .host (hh a' ha' b' hb'))
      (fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        exact agree_comp_left c .dual (hd a' ha' b' hb')))

/-! ## The held set against the domain -/

/-- **Under `Carrier`, the domain is inside the held set.** -/
theorem Carrier.vsub_dom {c : Codec V M} (h : Carrier c) : VSub c.dom c := fun v hv => by
  simp only [Codec.dom] at hv
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
  exact h.domE ha

/-- **The held set can be larger than the domain.** A codec that holds every datum and writes none
    is lawful and on its carrier. So the order of the held sets (`VSub`) is not the order of the
    domains, and the record carries `T` as an index of its own. -/
theorem held_set_off_the_domain :
    ∃ c : Codec Bool Unit, Lawful (fun _ => ()) c ∧ Carrier c ∧ ¬ VSub c c.dom :=
  ⟨⟨fun _ => True, none, fun _ _ => none⟩,
    Lawful.ofRC (fun h => by cases h) (fun h => by cases h) (fun hμ => by cases hμ),
    ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
    fun h => absurd (h true trivial) Bool.false_ne_true⟩

end Calculus.Alg
