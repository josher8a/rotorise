import Calculus.Alg.Retract.Basic
import Calculus.Lang.ScopeSound

/-!
# The core of the meaning of a scope

* `Closed.meaning_core`: the maps of the core of the meaning are the maps of the meaning, over any
  signature whose carrier has a decidable equality, from `Closed.soundCore` and
  `Retract.core_maps_iff`.
-/

namespace Calculus.Alg.Scoped

variable {B : Sig} [Mean B] [DecidableEq (Mean.V (B := B))] (τ : (s : Bool) → TableAt B s)

/-- **The maps of the core of the meaning are the maps of the meaning**, for a typed closed codec
    that meets its core obligations, at each entry. -/
theorem Closed.meaning_core {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.ObligationsCore τ d) (i : Fin N) :
    ((Retract.core (Closed.meaning τ d i)).codec (M := Mean.Mem (B := B))).f =
      (Closed.meaning τ d i).f :=
  (Retract.core_maps_iff _).mpr
    ⟨(Closed.soundCore τ d hty hob i).retract, (Closed.soundCore τ d hty hob i).canon⟩

end Calculus.Alg.Scoped
