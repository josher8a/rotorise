import Calculus.Dynamo.Lang.ScopeHeldFree
import Calculus.Dynamo.Analysis.ScopeDisjoint

/-!
# `opaque` is the universal sum, over closed codecs

`opaque` is the top of the admission lattice. The normal form is one union over each base and
each container, as a closed codec of two entries:

    opaque = union [string, boolean, binary, null, number,
                    array opaque, record opaque, set opaque]

Each container of the union holds the second entry, `opaque`, so the scope is finite.

`set opaque` does not meet the DynamoDB set obligation (`SetElem`), because `opaque` names no
member. The unfolding is a statement of the algebra, and the obligation is the store's.

-/

namespace Calculus

/-- The options of `opaque` unfolded one time: each base, and each container over the entry
    `1`, which is `opaque`. -/
def opaqOptions : List (Scoped.Term 2 0) :=
  [.string, .boolean, .binary, .null, .number, Scoped.Term.array 1,
    Scoped.Term.object ⟨∅, fun k => absurd k.2 (Finset.notMem_empty k.1), some 1⟩, .set 1]

/-- `opaque` unfolded one time, as a closed codec of two entries. -/
def opaqUnfoldClosed : Closed := Closed.two (.union opaqOptions) .opaq

/-- **The options of the unfolding are pairwise orthogonal**, as closed codecs. -/
theorem Closed.opaqUnfold_ok : certAllC (opaqOptions.map (Closed.two · .opaq)) = true := by
  decide

/-- **The unfolding is held-free.** -/
theorem Closed.opaqUnfold_HF : opaqUnfoldClosed.HF := rfl

end Calculus
