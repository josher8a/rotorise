import Calculus.Alg.Retract.Fix
import Calculus.Dynamo.Alg.Retract.Bound
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The meaning of a recursive scope is the encoding of the limit of its frame

`kidsClosed` is a closed codec of two entries: an object with one fill field `kids`, and the array
of the object. Its frame is the one operator `kidsScope` on retracts. `kidsClosed_meaning` proves
that the meaning of the scope at its root is the solution of the frame, as a codec, at each caller
table.

The proof reads the maps only, and matches no grading of the tree against a grading of the frame:

* `kidsEntries` builds the two entries from the one limit `kidsLimit`: the object entry is the limit,
  and the array entry is the list of the limit.
* `kidsEntries_fix`: the entries are a fixed point of the body of the scope, at the maps. The limit
  is a fixed point of `kidsScope` (`Retract.limit_fix`), and the squares of the object and of the
  list (`objectRetract_square`, `listRetract_square`) carry the frame to the formers of the tree.
* `scope_solution` gives each fixed point the maps of the solution of the scope, and
  `SSys.sol_eq` recovers the held set and the member from the maps.
-/

namespace Calculus

open Alg

/-- **The recursive scope**: entry `0` is an object with one fill field `kids` over entry `1`, with
    the empty list as its constant, and entry `1` is the array of entry `0`. -/
def kidsClosed : Closed :=
  Closed.two (.object (Scoped.Body.mk {"kids"} (fun _ => .fill 1 (.l [])) none)) (.array 0)

/-- **The frame of the scope is in the class**: the object guards the list, and the list guards the
    one entry. -/
theorem kidsScope_cls : Retract.Cls Attr.depth 2 (κ := Unit) true fun s => kidsScope (s ()) :=
  Retract.Cls.guard (ι := Unit)
    (fun rs => objectRetract (kidsTable.map (Field.map rs)) ((none : Option Unit).map rs))
    (Retract.contractive_of_guarded (objectRetract_guarded kidsTable none 2 kidsTable_fill))
    (objectRetract_monoFormer kidsTable none) (g := fun _ => true)
    (E := fun _ s => listRetract [] (some (s ())) [])
    (fun _ => Retract.Cls.guard (ι := Unit)
      (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
      (Retract.contractive_of_guarded (listRetract_guarded [] [] (some ()) 2))
      (listRetract_monoFormer [] [] (some ())) (g := fun _ => false)
      (fun _ => Retract.Cls.ref ()))

/-- **The limit of the frame**: the solution of `kidsScope` at its bound, read as a retract. -/
def kidsLimit : Retract Attr :=
  Retract.limit kidsScope_bounded.1 kidsScope_bounded.2 (fun _ => Member.L) ()

/-- **The entries of the scope, from the one limit**: the object entry is the limit, and the array
    entry is the list of the limit. -/
def kidsEntries : Fin 2 → Codec
  | ⟨0, _⟩ => kidsLimit.codec
  | ⟨1, _⟩ => (listRetract [] (some kidsLimit) []).codec

/-- The limit has the maps of the frame at the limit. -/
theorem kidsLimit_f :
    (kidsLimit.codec (M := Member)).f = ((kidsScope kidsLimit).codec (M := Member)).f :=
  (Retract.limit_codec_f _ _ _ ()).trans (Retract.limit_fix (fun _ => kidsScope_cls) _ _ _ ()).symm

/-- **The fill typing of the frame at the limit**: the array writes the empty list, the constant of
    the fill. -/
theorem kidsLimit_fill : FillWrites
    (objectRetract.semT (kidsTable.map (Field.map fun _ => listRetract [] (some kidsLimit) []))) := by
  intro k c v h
  obtain ⟨_, hg⟩ := MapOf.at_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := FieldSem.fill.inj hg
  exact (congrArg Option.isSome (congrFun (congrFun
    (listRetract_square [] [] (some kidsLimit)) Orient.host) (.l []))).trans rfl

/-- **The entries are a fixed point of the body of the scope**, at the maps: the object entry by
    the fixed point of the frame and the square of the object, the array entry by the square of the
    list. -/
theorem kidsEntries_fix (α : Table) :
    SIsFix (Scoped.TStep (tables dynSyn.o α dynTableA)) kidsClosed.scope kidsEntries := by
  intro i
  match i with
  | ⟨0, _⟩ => exact kidsLimit_f.trans ((objectRetract_square _ none kidsLimit_fill).trans rfl)
  | ⟨1, _⟩ => exact (listRetract_square [] [] (some kidsLimit)).trans rfl

/-- **The meaning of the recursive scope is the solution of its frame**, as a codec: each field,
    at each caller table. -/
theorem kidsClosed_meaning (α : Table) :
    kidsClosed.meaning α =
      Retract.solve (fun s (_ : Unit) => kidsScope (s ())) (fun v => Attr.depth v + 2 + 1) () := by
  have hfix := (sisFix_iff_graph kidsClosed.scope kidsEntries).mp (kidsEntries_fix α)
  have h0 := (scope_solution Mean.d_pos (Scoped.TStep_lawful (tables dynSyn.o α dynTableA))
    kidsClosed.scope).2 kidsEntries hfix ⟨0, by decide⟩
  exact SSys.sol_eq kidsClosed.scope ⟨0, by decide⟩
    (fun v => congrArg (· = true) (Retract.codec_e_isSome (M := Member)
      (r := Retract.stage (fun s (_ : Unit) => kidsScope (s ())) (Attr.depth v + 2 + 1) ())
      (v := v)).symm)
    rfl (h0.symm.trans (Retract.limit_codec_f _ _ _ ()))

/-- A map with the one name `kids`. -/
def kidsOf (x : Attr) : Attr := .m {"kids"} fun _ => x

/-- **The meaning writes a map of the empty list of kids**: the control of `kidsClosed_meaning`. The
    kernel decides the write of the frame. -/
theorem kidsClosed_writes (α : Table) :
    ((kidsClosed.meaning α).e (kidsOf (.l []))).isSome = true := by
  rw [kidsClosed_meaning]; decide

end Calculus
