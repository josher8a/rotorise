import Calculus.Lang.ScopeBelow
import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Dynamo.Lang.ScopeSound

/-!
# Containment of closed codecs at DynamoDB

`Closed.below` is the scoped decision of containment over the graph at DynamoDB. DynamoDB supplies
the order of two primitives (`dynLeafLe`, through `Ground.le`). The law that the decision reads
holds at each orientation (`dynSLaws`), so each datum that the left meaning accepts, the right
meaning accepts too (`Closed.below_sound`).

The kernel checks the verdict of `Closed.below` on concrete pairs at the end of this file. The row
of an object is the top only: an object is below `opaq`, and below no other term. So an object is
not below the same object.
-/

namespace Calculus

/-- **The order of two primitives.** A base is below its own base. A literal is below its own base,
    and below the literal of the same value. A base is below no literal. -/
def Ground.le : Ground → Ground → Bool
  | .base k, .base k' => decide (k' = k)
  | .base _, .literal _ _ => false
  | .literal k _, .base k' => decide (k' = k)
  | .literal k v, .literal k' v' => if h : k' = k then decide (v = h ▸ v') else false

/-- **The order of DynamoDB primitives**: `Ground.le`. -/
instance dynLeafLe : Alg.Scoped.LeafLe dynSig where
  primLe := Ground.le

/-- **A primitive below another writes no value outside the other**, at the primitive rows. -/
theorem admV_prim_le : ∀ g g' : Ground, Ground.le g g' = true →
    ∀ v, Alg.PrimAdm.admV (S := dynSyn) g v = true → Alg.PrimAdm.admV (S := dynSyn) g' v = true
  | .base _, .base _, hp, _, h => by
      obtain rfl := of_decide_eq_true hp; exact h
  | .base _, .literal _ _, hp, _, _ => nomatch hp
  | .literal _ x, .base _, hp, v, h => by
      obtain rfl := of_decide_eq_true hp; exact inBase_of_inL (h : inL _ x v = true)
  | .literal k x, .literal k' x', hp, _, h => by
      simp only [Ground.le] at hp
      split at hp
      · next he =>
        subst he
        obtain rfl := of_decide_eq_true hp
        exact h
      · exact nomatch hp

open Alg in
/-- **The law that containment reads holds at DynamoDB**, at each orientation. -/
theorem dynSLaws (o : Orient) : Alg.Scoped.SLaws dynSyn o where
  prim g g' hp v := by
    have e : ∀ g'' : Ground, PrimAdm.admV (S := dynSyn) g'' v =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Bool.eq_iff_iff.mpr (PrimAdm.admV_exact (S := dynSyn) g'' v)
    have h := admV_prim_le g g' hp v
    rw [e, e] at h
    clear e
    revert v
    refine Orient.both (P := fun o => ∀ v, (((Mean.ground (B := dynSig) g).f .host v).isSome = true →
      ((Mean.ground (B := dynSig) g').f .host v).isSome = true) →
        ((Mean.ground (B := dynSig) g).f o v).isSome = true →
          ((Mean.ground (B := dynSig) g').f o v).isSome = true)
      (fun _ h => h) (fun v h => ?_) o
    have h1 : (Mean.ground (B := dynSig) g).f .host v = (Mean.ground (B := dynSig) g).f .dual v :=
      congrFun (ground_selfdual g) v
    have h2 : (Mean.ground (B := dynSig) g').f .host v = (Mean.ground (B := dynSig) g').f .dual v :=
      congrFun (ground_selfdual g') v
    rw [← h1, ← h2]; exact h

/-- **Whether each datum of a closed codec is a datum of another**: the decision over the graphs. -/
def Closed.below (x y : Closed) : Bool := Alg.Scoped.below x.scope x.root y.scope y.root

/-- **The decision is sound**: where it answers `true`, each datum that the left meaning accepts at
    an orientation, the right meaning accepts too. -/
theorem Closed.below_sound {x y : Closed} (h : x.below y = true) (α : Table) (o : Alg.Orient)
    (v : Value) : ((x.meaning α).f o v).isSome = true → ((y.meaning α).f o v).isSome = true :=
  Alg.Scoped.below_sound (S := dynSyn) (dynSLaws o) h v

/-! ## Worked pairs -/

/-- An object with one required name `"k"` that holds the literal `"a"`. -/
def objKA : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .req 1) none)) (.literal .string "a")

/-- **A literal text is below the text base.** -/
theorem Closed.below_literal_base :
    (Closed.one (.literal .string "a")).below (Closed.one .string) = true := by
  decide

/-- **The text base is not below a literal text**: the base writes texts that the literal does not
    write. -/
theorem Closed.not_below_base_literal :
    (Closed.one .string).below (Closed.one (.literal .string "a")) = false := by
  decide

/-- **A union of two literal texts is below the text base**: each option is below the base. -/
theorem Closed.below_unionLiterals_base :
    (Closed.one (.union [.literal .string "a", .literal .string "b"])).below
      (Closed.one .string) = true := by
  decide

/-- **An object is below `opaq`**, the top. -/
theorem Closed.below_object_opaq : objKA.below (Closed.one .opaq) = true := by
  decide

/-- **The decision does not place an object below the same object.** The row of an object reads
    the top only. The answer is a gap of the decision, not a fact of the meanings. -/
theorem Closed.not_below_object_self : objKA.below objKA = false := by
  decide

end Calculus
