import Calculus.Lang.ScopeExact
import Calculus.Lang.ScopeBelow
import Calculus.JSON.Disjoint

/-!
# The laws of JSON that the deciders read

The disjointness reads `Laws`, its exactness reads `WLaws`, and the containment reads `LeafLe` and
`SLaws`. JSON supplies each as a value with its law. The order of two grounds is the identity, and no
ground splits. The law of the primitives that a set holds is empty, because JSON has no set former.
-/

namespace Calculus.JSON

open Alg Alg.Scoped

/-- The acceptance of a ground at any orientation is the kind test. -/
theorem ground_f (o : Orient) (g : JGround) (v : Json) :
    ((Mean.ground (B := jsonSig) g).f o v).isSome = decide (v.member = g.member) :=
  fiberCodec_isSome Json.member g.member o v

/-- **The laws that the disjointness reads hold at JSON**, at each orientation: two distinct
    grounds share no value. -/
theorem jsonLaws (o : Orient) : Laws jsonSyn o where
  prim g g' h v := by
    rw [ground_f, ground_f]
    have hne : g ≠ g' := by simpa [Leaf.primsApart] using h
    cases hv : decide (v.member = g.member) <;> cases hv' : decide (v.member = g'.member) <;> try rfl
    exact absurd (JGround.member_inj ((of_decide_eq_true hv).symm.trans (of_decide_eq_true hv'))) hne

/-- **The order of two grounds**: the identity. No ground splits. -/
instance jsonLeafLe : LeafLe jsonSig where
  primLe g g' := decide (g = g')
  split _ := none

/-- **The law that the containment reads holds at JSON**, at each orientation. -/
theorem jsonSLaws (o : Orient) : SLaws jsonSyn o where
  prim g g' h v hv := by
    have : g = g' := of_decide_eq_true h
    subst this; exact hv
  top := id_topLaws
  primEq g g' h _ := by
    have : g = g' := of_decide_eq_true h
    rw [this]
  split _ _ h := nomatch h

/-- A value of each ground. -/
def JGround.wit : JGround → Json
  | .null => .null
  | .bool => .bool true
  | .num => .num 0
  | .str => .str ""

/-- **The witness laws hold at JSON**: two grounds that the leaf does not keep apart are one
    ground, so the value of the ground lies in both. -/
theorem jsonWLaws (o : Orient) (setOk : JGround → Bool) : WLaws jsonSyn o setOk where
  prim g g' h := by
    have : g = g' := by simpa [Leaf.primsApart] using h
    subst this
    refine ⟨g.wit, ?_, ?_⟩ <;> (rw [ground_f]; cases g <;> rfl)
  setPrim _ h := nomatch h

end Calculus.JSON
