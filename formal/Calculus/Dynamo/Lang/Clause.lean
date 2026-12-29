import Calculus.Dynamo.Lang.Term
import Calculus.Lang.CodecPath
import Calculus.Alg.Guard

/-!
# The precondition as data

A precondition is a list of conditions (`Cond`), or the Boolean algebra over the conditions (`Pre`).
Each condition is a test at a path into the item (`readPath`). Each declaration here reads data, and
no term. The clause that a precondition states is a closed codec.
-/

namespace Calculus

open Alg (Seg)

/-- A test that the store evaluates on one stored attribute. -/
inductive Test where
  /-- The attribute is one of the literals, at one base. The list holds at least one literal. -/
  | «in» (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier)
  /-- The attribute has the member. -/
  | type (m : Member)
  /-- The attribute exists. -/
  | «exists»

/-- A condition: a test at a path into the item. A precondition is a list of conditions, and the
    precondition holds where each condition holds. -/
abbrev Cond : Type := Alg.Cnd Test

/-- **The attribute at a path into an item**, read with the segment read of the store
    (`Alg.getSeg`), which the write at a path (`Alg.putPath`) also reads. -/
abbrev readPath : List Seg → Attr → Option Attr := Alg.readPath (S := dynSyn)

/-- The test on an attribute. -/
def Test.eval : Test → Attr → Bool
  | .in k x xs, a => (x :: xs).any fun y => inL k y a
  | .type m, a => decide (a.member = m)
  | .exists, _ => true

/-- The tests are the atoms of the conditions of DynamoDB. -/
instance : Alg.Atoms dynSyn Test := ⟨Test.eval⟩

/-- **A condition on an item**: the attribute at the path exists, and the test holds on the
    attribute. -/
abbrev Cond.eval (c : Cond) (R : Attr) : Bool := Alg.Cnd.eval dynSyn c R

/-- **A precondition**: a condition, or the Boolean algebra over the conditions that a condition
    expression of DynamoDB evaluates: NOT, OR and AND. A condition at a path that the item does not
    hold is false, so `not` of `exists` is the function attribute_not_exists of DynamoDB. `bot` holds
    on no item. -/
abbrev Pre : Type := Alg.F Cond

/-- **A precondition on an item**: the evaluation is a homomorphism of Boolean algebras into
    `Bool`, by definition. -/
abbrev Pre.eval (p : Pre) (R : Attr) : Bool := Alg.F.eval Cond.eval p R

end Calculus
