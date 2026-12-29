import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Dynamo.Analysis.ScopeOrthogonality

/-!
# Worked pairs of the disjointness decision over closed codecs

Each pair below is a pair of closed codecs, and the kernel checks the verdict of `Closed.disjoint`
or of `certAllC`.
-/

namespace Calculus

/-! ## Arrays told apart by a literal position

The owner's witness. Each list starts with a literal, and the empty list is an option of its own. -/

/-- The three options: a nonempty list of `"A"`, a nonempty list of `"B"`, and the empty list. -/
def literalListOptionsC : List Closed :=
  [Closed.two (.list [1] (some 1) []) (.literal .string "A"),
   Closed.two (.list [1] (some 1) []) (.literal .string "B"),
   Closed.one (.list [] none [])]

/-- **The certificate certifies the union**: each pair of options is disjoint. -/
theorem Closed.certAllC_literalListOptions : certAllC literalListOptionsC = true := by decide

/-- **The crossing control is not certified.** `array (literal "A")` and `array (literal "B")`
    both hold `[]`. -/
theorem Closed.not_certAllC_literalArrays :
    certAllC [Closed.two (.array 1) (.literal .string "A"),
      Closed.two (.array 1) (.literal .string "B")] = false := by
  decide

/-! ## Two restricted sets, apart at their elements -/

/-- **Two string sets with disjoint members are disjoint.** No set is empty. Each element is a
    union of literals. -/
theorem Closed.disjoint_disjointStringSets :
    (Closed.two (.set 1) (.union [.literal .string "a", .literal .string "b"])).disjoint
      (Closed.two (.set 1) (.literal .string "c")) = true := by
  decide

/-- **Two string sets that share a member are not disjoint.** -/
theorem Closed.not_disjoint_stringSets_shared :
    (Closed.two (.set 1) (.union [.literal .string "a", .literal .string "b"])).disjoint
      (Closed.two (.set 1) (.union [.literal .string "b", .literal .string "c"])) = false := by
  decide

/-! ## A certified union is separated -/

variable {α : Table}

end Calculus
