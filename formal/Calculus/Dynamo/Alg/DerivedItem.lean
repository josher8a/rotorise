import Calculus.Alg.Agree
import Calculus.Alg.Combinators
import Calculus.Dynamo.Alg.Frontier

/-!
# The item with derived keys, at the DynamoDB row

A row of an item is the top-level map that an object codec writes: an attribute `M`. The key names
are a finite set `KS`. A key attribute of DynamoDB is `S`, `N` or `B`. The member of a key is a fact
of the key name, so the model takes the member as data: a function `mem` from a key name to `S`, `N`
or `B`. The key part of a row is the value at each key name, or no value where the row lacks the
name. The value is a string at an `S` key, a numeral at an `N` key, and bytes at a `B` key, so a key
part holds no value that the member refuses. A row that holds another member at a key name has no
key part, so `keep` gives `none` there, and the strict read of the graph refuses the row. The read
that deletes the keys still reads the row, because `drop` removes each key name whatever attribute
the name holds. A stale row has the member of its key name and the value of another item, and the
strict read accepts it.

The key part has decidable equality, because `KS` is finite and each carrier has decidable equality.
The carrier `Attr` has none, because `.m` holds a function. So the lens needs no equality on `Attr`.
-/

namespace Calculus

namespace DerivedItem

open Alg

/-- The member of a key attribute: a string, a number, or bytes. -/
inductive Member where
  | s
  | n
  | b
  deriving DecidableEq

/-- The value of a key at a member: a string at `S`, a well-formed numeral at `N`, and bytes at
    `B`. -/
abbrev Member.Carrier : Member → Type
  | .s => String
  | .n => WFNumeral
  | .b => Bytes

instance (m : Member) : DecidableEq m.Carrier :=
  match m with
  | .s => inferInstanceAs (DecidableEq String)
  | .n => inferInstanceAs (DecidableEq WFNumeral)
  | .b => inferInstanceAs (DecidableEq Bytes)

/-- The attribute that carries a key value at its member. -/
def Member.attr : (m : Member) → m.Carrier → Attr
  | .s, v => .s v
  | .n, v => .n v
  | .b, v => .b v

variable (KS : Finset String) (mem : {k // k ∈ KS} → Member)

/-- The key part of a row: at each key name, the value at the member of the name, or no value where
    the row lacks the name. -/
abbrev KeyPart := (k : {k // k ∈ KS}) → Option (mem k).Carrier

/-- **Two key parts are equal where they agree at each key name.** The decision runs over the finite
    key names, with a route that the classical gateways already list. -/
instance : DecidableEq (KeyPart KS mem) := fun y y' =>
  decidable_of_iff (∀ k, y k = y' k) ⟨funext, fun h _ => h ▸ rfl⟩

variable {KS} {mem}

variable (KS) (mem)

variable {KS} {mem}

end DerivedItem

end Calculus
