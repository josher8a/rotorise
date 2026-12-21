import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Lang.ScopeExact

/-!
# Exactness of disjointness at DynamoDB

The witness laws hold at DynamoDB. Two primitives that the leaf does not keep apart share the
datum of their base, or their literal. A set holds strings, numbers and bytes, and such a
primitive is the identity at its data.
-/

namespace Calculus

open Alg

/-- The kind of set that holds the elements of a base. -/
def GroundKind.setKind : GroundKind → Option SetKind
  | .string => some .string
  | .number => some .number
  | .binary => some .binary
  | _ => none

/-- **The primitives that a set holds**: a base or a literal of a string, a number or bytes. -/
def dynSetOk : Ground → Bool
  | .base k | .literal k _ => k.setKind.isSome

/-- A base with a kind of set stamps a member that has a set member. -/
theorem GroundKind.setMember_of_setKind {k : GroundKind} (h : k.setKind.isSome = true) :
    ∃ mS, setMember k.member = some mS := by
  cases k <;> first | exact ⟨_, rfl⟩ | exact nomatch h


/-- **A primitive that a set holds is the identity at its data**, and the member of each datum
    has a set member. -/
theorem ground_set_id (o : Orient) {g : Ground} (hg : dynSetOk g = true) {u : Value}
    (h : ((Mean.ground (B := dynSig) g).f o u).isSome = true) :
    (Mean.ground (B := dynSig) g).f o u = some u ∧ ∃ mS, setMember u.member = some mS := by
  cases g with
  | base k =>
    have hf : (baseCodec k).f o u = if Attr.member u = k.member then some u else none := rfl
    change ((baseCodec k).f o u).isSome = true at h
    rw [hf] at h
    split at h
    · next hm =>
      exact ⟨by change (baseCodec k).f o u = _; rw [hf, if_pos hm],
        by rw [hm]; exact GroundKind.setMember_of_setKind hg⟩
    · exact nomatch h
  | literal k x =>
    change ((literalCodec k x).f o u).isSome = true at h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    have hy' := (refine2_f (c := baseCodec k) (qV := inL k x) (qA := fun _ => true)).mp hy
    have hb : (baseCodec k).f o u = some y := hy'.2.1
    have hf : (baseCodec k).f o u = if Attr.member u = k.member then some u else none := rfl
    rw [hf] at hb
    split at hb
    · next hm =>
      cases hb
      exact ⟨hy, by rw [hm]; exact GroundKind.setMember_of_setKind hg⟩
    · exact nomatch hb


/-- A base accepts exactly the data of its member. -/
theorem base_acc (o : Orient) (k : GroundKind) (v : Value) :
    ((Mean.ground (B := dynSig) (.base k)).f o v).isSome = decide (Attr.member v = k.member) :=
  fiberCodec_isSome Attr.member k.member o v

/-- A literal accepts the datum that it names. -/
theorem lit_acc (o : Orient) (k : GroundKind) (x : k.Carrier) :
    ((Mean.ground (B := dynSig) (.literal k x)).f o (k.prism.into x)).isSome = true := by
  have hh : ((groundCodec (.literal k x)).f .host (k.prism.into x)).isSome = true :=
    (PrimAdm.admV_exact (S := dynSyn) (.literal k x) _).mp (inL_iff.mpr rfl)
  have h1 := congrFun (ground_selfdual (.literal k x)) (k.prism.into x)
  simp only [Codec.e, Codec.p] at h1
  refine Orient.both
    (P := fun o => ((groundCodec (.literal k x)).f o (k.prism.into x)).isSome = true) hh ?_ o
  rw [← h1]; exact hh

/-- One datum of each base. -/
def baseWit : GroundKind → Value
  | .string => .str ""
  | .number => .num (WFNumeral.of "1")
  | .boolean => .bool true
  | .binary => .bin []
  | .null => .null

/-- The witness of a base is a datum of the member of the base. -/
theorem baseWit_member (k : GroundKind) : Attr.member (baseWit k) = k.member := by
  cases k <;> rfl

/-- **The primitive witness law holds at DynamoDB**, at each orientation. -/
theorem dynPWit (o : Orient) (g g' : Ground) (h : Leaf.primsApart (B := dynSig) g g' = false) :
    ∃ v, ((Mean.ground (B := dynSig) g).f o v).isSome = true ∧
      ((Mean.ground (B := dynSig) g').f o v).isSome = true := by
  change Ground.apart g g' = false at h
  match g, g', h with
  | .base k, .base k', h =>
    simp only [Ground.apart, Bool.not_eq_false', decide_eq_true_eq] at h
    subst h
    exact ⟨baseWit k', by rw [base_acc, baseWit_member]; simp,
      by rw [base_acc, baseWit_member]; simp⟩
  | .base k, .literal k' x, h =>
    simp only [Ground.apart, Bool.not_eq_false', decide_eq_true_eq] at h
    subst h
    exact ⟨k'.prism.into x, by rw [base_acc]; exact decide_eq_true (k'.summand.hμ x), lit_acc o k' x⟩
  | .literal k x, .base k', h =>
    simp only [Ground.apart, Bool.not_eq_false', decide_eq_true_eq] at h
    subst h
    exact ⟨k'.prism.into x, lit_acc o k' x, by rw [base_acc]; exact decide_eq_true (k'.summand.hμ x)⟩
  | .literal k x, .literal k' x', h =>
    simp only [Ground.apart] at h
    rcases (inferInstance : Decidable (k' = k)) with hk | hk
    · rw [dif_neg hk] at h; exact nomatch h
    · rw [dif_pos hk] at h
      subst hk
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      subst h
      exact ⟨_, lit_acc o _ x, lit_acc o _ x⟩

/-- **The witness laws hold at DynamoDB**, at each orientation. -/
theorem dynWLaws (o : Orient) : Scoped.WLaws dynSyn o dynSetOk where
  prim := dynPWit o
  setPrim L hL _ hg _ h := by
    obtain rfl : dSet = L := Option.some.inj hL
    exact ground_set_id o hg h


/-- **The decision is exact over the fragment at DynamoDB.** Two closed codecs whose entries are
    in the fragment share no datum, at one orientation and one table, exactly where the decision
    separates them. A fragment term is a primitive, a union, the bottom, a list, an object with no
    fill, or a set over primitives that a wire set holds. -/
theorem Closed.disjoint_exact {x y : Closed} (hx : ∀ i, Scoped.Frag (S := dynSyn) dynSetOk (x.scope.graph i) = true)
    (hy : ∀ j, Scoped.Frag (S := dynSyn) dynSetOk (y.scope.graph j) = true) (α : Table) (o : Orient) :
    x.disjoint y = true ↔ ∀ v : Value,
      (((x.meaning α).f o v).isSome && ((y.meaning α).f o v).isSome) = false :=
  Scoped.disjoint_exact (S := dynSyn) (dynLaws o) (dynWLaws o) hx hy

/-- **Inhabitation at DynamoDB.** A closed codec whose entries are in the fragment accepts a datum,
    at one orientation and one table, exactly where `disjoint` answers `false` at the pair of the
    codec with itself. -/
theorem Closed.inhabited_iff {x : Closed} (hx : ∀ i, Scoped.Frag (S := dynSyn) dynSetOk (x.scope.graph i) = true)
    (α : Table) (o : Orient) :
    (∃ v : Value, ((x.meaning α).f o v).isSome = true) ↔ x.disjoint x = false :=
  Scoped.inhabited_iff (S := dynSyn) (dynLaws o) (dynWLaws o) hx

end Calculus
