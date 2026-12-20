import Calculus.Dynamo.Lang.ScopeSound

/-!
# A recursive schema, as a closed codec

The host's recursive schema for JSON as a closed codec (`jsonClosed`), carried through
`Closed.sound`, and the shapes that have no closed codec.

A stratified system names an entry above every guard only below its own position, and below a
wall it names no entry: the type of a stratified term holds no other leaf.
-/

namespace Calculus

variable {α : Table}

/-- The term of the one entry of the host's schema for JSON: a string, or an array of the entry. -/
def jsonBody : Scoped.Term 1 0 :=
  Scoped.Term.union [Scoped.Term.string, Scoped.Term.array 0]

/-- The host's schema for JSON, as a closed codec of one entry. -/
def jsonClosed : Closed := Closed.one jsonBody

/-- **`jsonClosed` is a fixed point**: it writes what its entry writes over `jsonClosed`. -/
theorem Closed.json_e_fix (v : Value) :
    (jsonClosed.meaning α).e v =
      (Alg.SFlat.interp (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA))
        jsonBody (fun _ => jsonClosed.meaning α) Fin.elim0).e v :=
  Closed.one_fix α jsonBody .host v

/-- `jsonClosed` writes a nested array through itself, and refuses an element it does not hold. -/
theorem Closed.json_vectors :
    (jsonClosed.meaning α).e (.arr [.str "a", .arr [.str "b"]]) = some (.l [.s "a", .l [.s "b"]])
    ∧ (jsonClosed.meaning α).e (.arr [.bool true]) = none
    ∧ (jsonClosed.meaning α).p (.l [.s "a", .l []]) = some (.arr [.str "a", .arr []]) :=
  ⟨rfl, rfl, rfl⟩

/-! ## The shapes that have no stratified form

Each shape is a flat graph. A stratified term names an entry above every guard only below its own
position, and below a wall it names no entry: the type of a stratified term holds no other leaf. A
graph that `graphGuard` refuses has no stratified form. -/

end Calculus
