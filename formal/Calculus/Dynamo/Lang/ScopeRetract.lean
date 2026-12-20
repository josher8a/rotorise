import Calculus.Alg.Retract.Basic
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The core of the meaning of a scope

* `Closed.meaning_core`: the maps of the core of the meaning are the maps of the meaning, from
  `Closed.soundCore` and `Retract.core_maps_iff`.
-/

namespace Calculus

open Alg

/-! ## The core of the meaning -/

/-- **The maps of the core of the meaning are the maps of the meaning**, for a typed closed codec
    that meets its core obligations, at the caller table. -/
theorem Closed.meaning_core {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.ObligationsCore α) :
    ((Retract.core (t.meaning α)).codec (M := Member)).f = (t.meaning α).f :=
  (Retract.core_maps_iff _).mpr ⟨(Closed.soundCore hty hob).retract, (Closed.soundCore hty hob).canon⟩

/-! ## The instances -/

end Calculus
