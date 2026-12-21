import Calculus.Dynamo.Lang.Term
import Calculus.Lang.Universe
import Calculus.Dynamo.Alg.Frontier
import Calculus.Dynamo.Alg.Opaque

/-!
# DynamoDB is a universe

DynamoDB supplies the facts of a universe that read no term: its primitive rows (`dynPrimAdm`),
its leaf (`dynLeaf`), its shape classes (`dynShapes`) and the laws of `Ω`
(`Ω_topLaws`). Each primitive is one map at both orientations (`ground_selfdual`). The lemmas
here read the codecs and the literals of DynamoDB, and no term.
-/

namespace Calculus

open Alg (Orient)

/-- The DynamoDB primitive rows: `inBase` at a base and `inL` at a literal.

    The literal row is `inL`, with no `Numeral.WF` conjunct. `GroundKind.number.Carrier` is
    `WFNumeral`, so an alternative outside `D` has no representation. So membership is exact
    at every base, and at every literal with nothing added. -/
instance dynPrimAdm : Alg.PrimAdm dynSyn where
  admV
    | .base k => inBase k
    | .literal k x => inL k x
  admV_exact
    | .base k, v => by
        show decide (v.member = k.member) = true ↔
          ((Alg.fiberCodec Attr.member k.member).f .host v).isSome = true
        rw [Alg.fiberCodec_isSome]
    | .literal k x, v => by
        show inL k x v = true ↔ ((groundCodec (.literal k x)).e v).isSome = true
        cases k <;> cases v <;>
          simp [literalCodec, inL, prism_rows, orient_rows]

/-- **Each DynamoDB primitive is one map at both orientations.** A primitive accepts a datum and
    changes nothing, so its read is its write. -/
theorem ground_selfdual : ∀ g, (groundCodec g).e = (groundCodec g).p := by
  intro g
  funext v
  cases g with
  | base k => cases k <;> cases v <;> rfl
  | literal k x => cases k <;> cases v <;> rfl

/-! ## Reading a field and a term -/

/-- An alternative that `inL` holds at a value names the value's base. -/
theorem inBase_of_inL {k : GroundKind} {x : k.Carrier} {v : Value} (h : inL k x v = true) :
    inBase k v = true := by
  rw [inL_iff.mp h]; exact decide_eq_true (k.summand.hμ x)

/-- Two different bases hold no common value. -/
theorem inBase_disj {k k' : GroundKind} (h : k ≠ k') (v : Value) :
    (inBase k v && inBase k' v) = false :=
  Bool.eq_false_iff.mpr fun hv => h <| GroundKind.member_inj <|
    (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hv).1).symm.trans
      (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hv).2)

/-- A literal and a base share the literal's values where the two bases agree, and no value
    elsewhere. -/
theorem inL_and_inBase {k k' : GroundKind} (x : k.Carrier) (v : Value) :
    (inL k x v && inBase k' v) = if k = k' then inL k x v else false := by
  split
  · next hk => subst hk; cases hl : inL k x v; rfl; rw [inBase_of_inL hl]; rfl
  · next hk =>
    cases hl : inL k x v; rfl
    have := inBase_disj hk v; rw [inBase_of_inL hl] at this; exact this

/-! ## The leaf of DynamoDB

The test is `Alg.Scoped.disjoint`, the structural decision over a universe signature. DynamoDB supplies
the leaf `dynLeaf`: two primitives apart. -/

/-- **Two primitives apart.** A base shares its values with its own base and its own literals, and
    two literals share a value where they are one value. Every other pair is apart. -/
def Ground.apart : Ground → Ground → Bool
  | .base k, .base k' => !decide (k' = k)
  | .base k, .literal k' _ => !decide (k' = k)
  | .literal k _, .base k' => !decide (k' = k)
  | .literal k v, .literal k' v' => if h : k' = k then !decide (v = h ▸ v') else true

/-- **The leaf of DynamoDB.** -/
instance dynLeaf : Alg.Leaf dynSig where
  primsApart := Ground.apart

/-- **Two primitives apart share no value**, at the primitive rows. -/
theorem admV_prim_apart : ∀ g g' : Ground, Ground.apart g g' = true →
    ∀ v, (Alg.PrimAdm.admV (S := dynSyn) g v && Alg.PrimAdm.admV (S := dynSyn) g' v) = false
  | .base k, .base k', hp, v => by
      simp only [Ground.apart, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      exact inBase_disj (Ne.symm hp) v
  | .base k, .literal k' x, hp, v => by
      simp only [Ground.apart, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rw [Bool.and_comm]; exact (inL_and_inBase x v).trans (if_neg hp)
  | .literal k x, .base k', hp, v => by
      simp only [Ground.apart, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      exact (inL_and_inBase x v).trans (if_neg (Ne.symm hp))
  | .literal k x, .literal k' x', hp, v => by
      refine Bool.eq_false_iff.mpr fun hv => ?_
      rw [Bool.and_eq_true] at hv
      have e := (inL_iff.mp (hv.1 : inL k x v = true)).symm.trans
        (inL_iff.mp (hv.2 : inL k' x' v = true))
      obtain rfl := GroundKind.member_inj ((k.summand.hμ x).symm.trans (e ▸ k'.summand.hμ x'))
      obtain rfl := Option.some_injective _
        ((k.prism.out_into x).symm.trans (e ▸ k.prism.out_into x'))
      simp [Ground.apart] at hp

/-- The former class of a kind: the five scalar kinds are one class. -/
def Kind.former : Kind → Alg.Former
  | .string | .number | .boolean | .binary | .null => .prim
  | .set => .set
  | .array => .list
  | .map => .object

/-- The former class of an attribute: the class of its kind. -/
abbrev Attr.former (a : Attr) : Alg.Former := a.kind.former

/-- A primitive writes only scalar data. -/
theorem ground_former (g : Ground) (v : Value) (h : ((groundCodec g).e v).isSome = true) :
    Attr.former v = .prim := by
  have h' := (Alg.PrimAdm.admV_exact (S := dynSyn) g v).mpr h
  obtain ⟨k, hk⟩ : ∃ k : GroundKind, v.member = k.member := by
    cases g with
    | base k => exact ⟨k, of_decide_eq_true (h' : inBase k v = true)⟩
    | literal k x => exact ⟨k, inL_iff.mp (h' : inL k x v = true) ▸ k.summand.hμ x⟩
  exact (congrArg (fun m : Member => m.kind.former) hk).trans (by cases k <;> rfl)

/-- **The shape classes of DynamoDB.** A base or a literal writes and reads a scalar, `setCodec`
    writes and reads one of the three sets, and the prisms build `arr`, `l`, `map` and `m`. -/
instance dynShapes : Alg.Shapes dynSyn where
  former := Attr.former
  prim := Alg.Orient.both
    (P := fun o => ∀ g v, ((Alg.Syn.ground (S := dynSyn) g).f o v).isSome = true → Attr.former v = .prim)
    ground_former fun g a h => ground_former g a (by rw [ground_selfdual]; exact h)
  set L hL c o v h := by
    cases hL
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨k, S, rfl, -⟩ := setCodec_f_eq.mp ha
    cases k <;> rfl
  list L hL _ := by cases hL; rfl
  map F hF _ := by cases hF; rfl

/-! ## Inclusion lemmas, one per combinator -/

/-- A restriction of a restriction of `Ω` is a restriction of `Ω`. -/
theorem sub_restrict {c : Codec} (h : Sub c Ω) (q : Value → Bool) : Sub (c.restrict q) Ω :=
  Alg.sub_trans (sub_restrict_self c q) h

/-- **Each ground base is a restriction of `Ω`**: the identity on one fiber sends a datum only
    to itself. -/
theorem sub_baseCodec (k : GroundKind) : Sub (baseCodec k) Ω :=
  Alg.sub_fiberCodec Attr.member k.member

/-- A literal is a restriction of `Ω`, because a literal restricts its base. -/
theorem sub_literal (k : GroundKind) (x : k.Carrier) : Sub (literalCodec k x) Ω :=
  sub_restrict (sub_baseCodec k) (inL k x)

/-! ## `opaque` is the identity, and the held-free fragment is self-dual

With one carrier, `Ω` sends each datum to itself, at both orientations. A lawful codec below `Ω`
can then only send a datum to itself, so it is a partial identity: an idempotent of the inverse
monoid of the carrier. Its write and its read are one map, and a fact of such a codec needs no
orientation. The direction of a codec lives in its adapters (`held`) and in its one-sided
decorations, not in its domain. -/

/-- **`opaque` is the identity at every orientation**: the read inverts the write. -/
theorem Ω_f (o : Alg.Orient) (x : Attr) : Ω.f o x = some x := rfl

/-- The law of `Ω` that the held-free theory reads: each primitive is below `Ω`. The law reads no
    orientation, so one instance serves both. -/
instance Ω_topLaws (o : Alg.Orient) : Alg.TopLaws ⟨dynSig, o⟩ where
  ground
    | .base k => sub_baseCodec k
    | .literal k x => sub_literal k x

end Calculus
