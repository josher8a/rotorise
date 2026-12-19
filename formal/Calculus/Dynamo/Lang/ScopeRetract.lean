import Calculus.Alg.Retract.Basic
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The core of the meaning of a scope

* `Closed.meaning_core`: the maps of the core of the meaning are the maps of the meaning, from
  `Closed.soundCore` and `Retract.core_maps_iff`. `kidsClosed_core`, `petStore_core` and
  `aliasClosed_core` are its instances: one recursive entry, two names that reach each other, and
  an alias above every guard.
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

/-- **The recursive scope**: entry `0` is an object with one fill field `kids` over entry `1`, with
    the empty list as its constant, and entry `1` is the array of entry `0`. -/
def kidsClosed : Closed :=
  Closed.two (.object (Scoped.Body.mk {"kids"} (fun _ => .fill 1 (.l [])) none)) (.array 0)

/-- A map with the one name `kids`. -/
def kidsOf (x : Attr) : Attr := .m {"kids"} fun _ => x

/-- **The core of the meaning of the recursive scope has the maps of the meaning**, at each caller
    table. -/
theorem kidsClosed_core (α : Table) :
    ((Retract.core (kidsClosed.meaning α)).codec (M := Member)).f = (kidsClosed.meaning α).f :=
  Closed.meaning_core (fun | ⟨0, _⟩ | ⟨1, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩)
    ⟨rfl, fun _ _ i => match i with | ⟨0, _⟩ | ⟨1, _⟩ => trivial⟩

/-- **The meaning writes a map of the empty list of kids**: the control of `kidsClosed_core`. The
    kernel decides the write of the meaning. -/
theorem kidsClosed_writes (α : Table) :
    ((kidsClosed.meaning α).e (kidsOf (.l []))).isSome = true := rfl

/-- Entry `0` of `petStore`: a pet with a fill field `owners`, the list of entry `1`, with the empty
    list as its constant. -/
def petScope0 : Scoped.Term 4 0 := .object (Scoped.Body.mk {"owners"} (fun _ => .fill 1 (.l [])) none)

/-- Entry `2` of `petStore`: an owner with a required field `pets`, the list of entry `3`. -/
def petScope2 : Scoped.Term 4 2 := .object (Scoped.Body.mk {"pets"} (fun _ => .req 3) none)

/-- **A scope with two names that reach each other**: a pet, the list of its owners, an owner, and
    the list of the pets of the owner. -/
def petScope : SSys (Scoped.TSig dynSig) 4 := fun i => match i with
  | ⟨0, _⟩ => petScope0
  | ⟨1, _⟩ => (.array 2 : Scoped.Term 4 1)
  | ⟨2, _⟩ => petScope2
  | ⟨3, _⟩ => (.array 0 : Scoped.Term 4 3)

/-- The PetStore codec: the pet at its root. -/
def petStore : Closed := ⟨4, petScope, 0⟩

/-- A pet with the list `x` of owners. -/
def petOf (x : Attr) : Attr := .m {"owners"} fun _ => x

/-- An owner with the list `x` of pets. -/
def ownerOf (x : Attr) : Attr := .m {"pets"} fun _ => x

/-- **The core of the meaning of the PetStore scope has the maps of the meaning** at the pet, at
    each caller table. -/
theorem petStore_core (α : Table) :
    ((Retract.core (petStore.meaning α)).codec (M := Member)).f = (petStore.meaning α).f :=
  Closed.meaning_core
    (fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩)
    ⟨rfl, fun _ _ i => match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => trivial⟩

/-- **The controls of `petStore_core`**, decided by the kernel on the meaning: a pet with an empty
    list of owners, and a pet with one owner who has no pet, are written; a pet whose list of
    owners holds a string is not. -/
theorem petStore_writes (α : Table) :
    ((petStore.meaning α).e (petOf (.l []))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [ownerOf (.l [])]))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [.s "x"]))).isSome = false := ⟨rfl, rfl, rfl⟩

/-- **A scope with an alias**: entry `0` is the array of entry `1`, and entry `1` names entry `0`
    above every guard. -/
def aliasScope : SSys (Scoped.TSig dynSig) 2 := fun i => match i with
  | ⟨0, _⟩ => (.array 1 : Scoped.Term 2 0)
  | ⟨1, _⟩ => (.ref 0 : Scoped.Term 2 1)

/-- The alias codec: the alias entry at its root. -/
def aliasClosed : Closed := ⟨2, aliasScope, 1⟩

/-- **The core of the meaning of the alias entry has the maps of the meaning**, at each caller
    table. -/
theorem aliasClosed_core (α : Table) :
    ((Retract.core (aliasClosed.meaning α)).codec (M := Member)).f = (aliasClosed.meaning α).f :=
  Closed.meaning_core (fun
      | ⟨0, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨1, _⟩ => ⟨_, _, Alg.Scoped.Typed.ref (B := dynSig) _⟩)
    ⟨rfl, fun _ _ i => match i with | ⟨0, _⟩ | ⟨1, _⟩ => trivial⟩

/-- **The controls of `aliasClosed_core`**: the alias writes a list of lists, and refuses a list
    of a string. -/
theorem aliasClosed_writes (α : Table) :
    ((aliasClosed.meaning α).e (.l [.l [], .l [.l []]])).isSome = true ∧
      ((aliasClosed.meaning α).e (.l [.s "x"])).isSome = false := ⟨rfl, rfl⟩

end Calculus
