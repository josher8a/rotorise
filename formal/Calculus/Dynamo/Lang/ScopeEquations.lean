import Calculus.Dynamo.Lang.Scope
import Calculus.Alg.Relations

/-!
# Equations, over the terms of a scope

The rows of `≡` that read a term, stated over the codec of a scope term at DynamoDB. Each row holds
at every table and at every environment. The inner term and the outer term of a
`held` sit below a wall, so the codec reads them at the empty environment. A `held` at the side
`false` is `through`, restricted by the write domain of the outer. A `refine` is
`restrict` of the meaning of its data predicate.
-/

namespace Calculus

namespace Scoped

variable {w k : Nat} (τ : (s : Bool) → Alg.TableAt dynSig s)

/-- A `refine` is `restrict` of the meaning of its data predicate. -/
theorem interp_refine (t : Term w k) (p : Pred) (ρw : Fin w → Codec) (ρk : Fin k → Codec) :
    Alg.SFlat.interp (Alg.Scoped.TStep τ) (Term.refine t p ()) ρw ρk =
      (Alg.SFlat.interp (Alg.Scoped.TStep τ) t ρw ρk).restrict p.eval :=
  rfl

end Scoped

end Calculus
