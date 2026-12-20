import Calculus.Dynamo.Analysis.ScopeUniversal
import Calculus.Dynamo.Analysis.ScopeDisjoint

/-!
# A constant adapter beside `string`

`oneHeldClosed` writes `"1"` as the number `1`. Its caller side is `string`, so the views do not
certify it beside `string`.
-/

namespace Calculus

/-- The table that gives each generator the constant adapter of `oneHeldClosed`. -/
def oneTable : Table := fun _ => (fun _ => Value.num (WFNumeral.of "1"), fun _ => Value.str "1")

/-- The numeric base under a constant adapter, with the caller side restricted to text, as a
    closed codec of one entry. The adapter writes each text as the number `1`, and reads each
    number as the text `"1"`. -/
def oneHeldClosed : Closed :=
  Closed.one (Scoped.Term.held false Scoped.Graph.Term.number Scoped.Graph.Term.string (.caller 0, false) [])

/-- **The views do not certify the constant adapter beside `string`.** Its caller side is
    `string`, so the caller-side views overlap. -/
theorem Closed.viewsDisjoint_oneHeld_string :
    oneHeldClosed.viewsDisjoint (Closed.one .string) = false := by
  decide

end Calculus
