import Calculus.Lang.ScopeRetract
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The core of the meaning of a scope

* `Closed.meaning_core`: the maps of the core of the meaning are the maps of the meaning: the
  generic `Alg.Scoped.Closed.meaning_core` at DynamoDB.
-/

namespace Calculus

open Alg

/-! ## The core of the meaning -/

/-- **The maps of the core of the meaning are the maps of the meaning**, for a typed closed codec
    that meets its core obligations, at the caller table. -/
theorem Closed.meaning_core {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.ObligationsCore α) :
    ((Retract.core (t.meaning α)).codec (M := Member)).f = (t.meaning α).f :=
  @Alg.Scoped.Closed.meaning_core dynSig _ instDecidableEqAttr _ _ t.scope hty hob t.root

/-! ## The instances -/

end Calculus
