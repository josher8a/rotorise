import Calculus.Alg.Containers
import Calculus.Alg.Recursion

/-!
# Agreement of two codecs, one half at a time

Two partial bijections `s` and `t` are compatible when `s⁻¹t` and `st⁻¹` are idempotents
(Lawson). On codecs the two conditions are two halves of agreement. **Write agreement** says
that two writers of one value write one attribute. **Read agreement** says that two readers of
one attribute read one value. Each half is symmetric, and the obligation of a union is the two
halves.

Each combinator keeps each half: a restriction on either side, a union option by option, one
adapter over two agreeing stored sides, and a list or an object position by position. The soundness of the decision `Scoped.compatPair` reads these lemmas, one per row.
-/

namespace Calculus.Alg

section Agree
variable {V M : Type}

/-- One half, by the side flag: `true` is the write half, at the host. -/
abbrev AgreeS (side : Bool) : Codec V M → Codec V M → Prop :=
  Agree (bif side then Orient.host else Orient.dual)

/-- **A congruence of agreement on each half is a congruence at every orientation.** A lemma
    that reads the asymmetric write and read of a combinator states the two halves apart. -/
theorem agree_of_agreeS {c d c' d' : Codec V M}
    (h : ∀ side, AgreeS side c d → AgreeS side c' d') : ∀ o, Agree o c d → Agree o c' d' :=
  Orient.both (P := fun o => Agree o c d → Agree o c' d') (h true) (h false)

/-- The empty codec agrees with every codec at each orientation. -/
theorem agree_empty_left (o : Orient) (d : Codec V M) : Agree o .empty d :=
  fun _ _ _ h => nomatch h

/-- Agreement is antitone on the left. -/
theorem agree_sub_left {o : Orient} {c c' d : Codec V M} (hs : Sub c c')
    (h : Agree o c' d) : Agree o c d :=
  fun x y z hy hz => h x y z (hs o x y hy) hz

/-- …and on the right. -/
theorem agree_sub_right {o : Orient} {c d d' : Codec V M} (hs : Sub d d')
    (h : Agree o c d') : Agree o c d :=
  fun x y z hy hz => h x y z hy (hs o x z hz)

/-- Two codecs below one function agree. -/
theorem agree_bound {o : Orient} {c d u : Codec V M} (hc : Sub c u) (hd : Sub d u) :
    Agree o c d := by
  intro x y z hy hz
  have h2 := hd o x z hz; rw [hc o x y hy] at h2; exact Option.some.inj h2

/-- Two codecs with apart domains at an orientation agree there. -/
theorem agree_apart {o : Orient} {c d : Codec V M}
    (h : ∀ x, ((c.f o x).isSome && (d.f o x).isSome) = false) : Agree o c d := by
  intro x y z hy hz; have := h x; rw [hy, hz] at this; exact nomatch this

/-! ### The union is the join

The meaning of a union is the join of its options: the union sends `x` to `y` exactly where some
option does. The join is defined where the options agree, and the first admitter is how the
host computes it. So under agreement no order of the options is observable, and no lawfulness
is needed. -/

/-- **The square of the union**: under agreement at both orientations, the migration of a union
    is the migration of each option that reads the attribute. -/
theorem mig_altCodec {os : List (Codec V M)} {μA : Option M} {member : V → M}
    (h : ∀ o ∈ os, LawfulCore member o) (hh : PAgree .host os) (hd : PAgree .dual os)
    {a b : V} (hm : (altCodec os μA).mig a = some b) {o : Codec V M} (ho : o ∈ os)
    (hr : (o.p a).isSome) : o.mig a = some b := by
  obtain ⟨t, hp, he⟩ := Codec.mig_eq_some.mp hm
  obtain ⟨r, hrm, _, hrp⟩ := altCodec_admits hp
  obtain ⟨w, hwm, _, hwe⟩ := altCodec_admits he
  have hop : o.p a = some t := (Option.some_get hr).symm.trans
    (congrArg some (hd o ho r hrm a _ t (Option.some_get hr).symm hrp))
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((h o ho).canon hop)
  rw [hh w hwm o ho t b b' hwe hb']
  exact Codec.mig_of hop hb'

/-- An option with the core laws that reads `1` and `2` as `0`, and writes `0` to `1`. -/
def wrOne : Codec Nat Unit :=
  Codec.ofEP (fun _ => True) none (fun v => if v = 0 then some 1 else none)
    (fun a => if a = 1 ∨ a = 2 then some 0 else none)
/-- …and one that writes `0` to `2`. -/
def wrTwo : Codec Nat Unit :=
  Codec.ofEP (fun _ => True) none (fun v => if v = 0 then some 2 else none)
    (fun a => if a = 1 ∨ a = 2 then some 0 else none)

/-- `wrOne` keeps the core laws. -/
theorem wrOne_core : LawfulCore (fun _ : Nat => ()) wrOne where
  retract {t a} he := by
    simp only [wrOne, Codec.ofEP_e, Codec.ofEP_p] at he ⊢
    split at he <;> simp_all
  canon {a t} hp := by
    simp only [wrOne, Codec.ofEP_e, Codec.ofEP_p] at hp ⊢
    split at hp <;> simp_all
  writes hμ := nomatch hμ

/-- `wrTwo` keeps the core laws. -/
theorem wrTwo_core : LawfulCore (fun _ : Nat => ()) wrTwo where
  retract {t a} he := by
    simp only [wrTwo, Codec.ofEP_e, Codec.ofEP_p] at he ⊢
    split at he <;> simp_all
  canon {a t} hp := by
    simp only [wrTwo, Codec.ofEP_e, Codec.ofEP_p] at hp ⊢
    split at hp <;> simp_all
  writes hμ := nomatch hμ

/-- `wrOne` and `wrTwo` agree at the dual: the two read one value at each attribute. -/
theorem agree_wr : Agree .dual wrOne wrTwo := by
  intro a t w ht hw
  simp only [Codec.f, wrOne, wrTwo, Codec.ofEP_p] at ht hw
  split at ht <;> simp_all

/-- **Without write agreement, the order of a union is observable**: `wrOne` and `wrTwo` keep the
    core laws and agree at the dual, and the union of the two migrates `1` by the order. -/
theorem altCodec_order :
    (altCodec [wrOne, wrTwo] none).mig 1 = some 1 ∧ (altCodec [wrTwo, wrOne] none).mig 1 = some 2 :=
  ⟨rfl, rfl⟩

end Agree

end Calculus.Alg
