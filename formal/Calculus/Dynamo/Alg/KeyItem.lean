import Calculus.Alg.KeyMatch
import Calculus.Dynamo.Alg.DerivedKey
import Calculus.Dynamo.Alg.DerivedItem

/-!
# The row of an item, built from the keys

The graph of an item joins a key part to the row that the codec writes. Its key
function is free and total. The host key function is `keyOf`, which refuses: an absent part, a
segment that holds the separator, a spec that selects nothing, an empty value. This file builds the
key part from `keyOf`, at the member of each key name, and states the row that results.

The key of a name is read at the item as printed text: a string is its text, and a number is its
numeral. `carrierOf` gives that text the carrier of the member of the name. A string key is the text,
and a composite key is the join of its segments. A number key is the numeral of the text, and the text
that is no numeral is a refusal. A composite key is a string, so a composite key at a number key name
is a refusal. A refused key is a refusal of the whole key part.

**The member `B` is outside the model.** An item of strings carries no bytes, so the key part of a
name at `B` has no value to build. Each definition takes `mem k ≠ .b` for each key name, and that
premise is the narrowing: the row of an item with a bytes key is no statement of the model.

**The row restricts the refused points away.** A key part is built or refused. Where a key is refused,
the graph needs a key part to join, so it takes the empty key part, and the restriction then removes
the item from the codec. The empty key part is never a value of
the row.
-/

namespace Calculus

namespace DerivedItem

open Alg

variable (KS : Finset String) (mem : {k // k ∈ KS} → Member)

/-- **The carrier that the text of a key takes at a member.** A refusal is `none`, and no key is
    `some none`. A string key at `S` is the text. The segments of a composite key at `S` are the
    write of the key codec (`keyWrite`): their join with the separator where the segments are good,
    and a refusal where they are not. A number key at
    `N` is the numeral of the text, where the text is a numeral. -/
def carrierOf (V : DerivedKey.StringView) (c : Char) :
    (m : Member) → m ≠ .b → DerivedKey.Out → Option (Option m.Carrier)
  | .b, h, _ => absurd rfl h
  | _, _, .nothing => some none
  | _, _, .refused => none
  | .s, _, .raw v => some (some v)
  | .s, _, .segs ss =>
      match DerivedKey.keyWrite V c (DerivedKey.segsAttr ss) with
      | some (.s k) => some (some k)
      | _ => none
  | .n, _, .raw v => if h : Numeral.WF v = true then some (some ⟨v, h⟩) else none
  | .n, _, .segs _ => none

/-- The printed text of an attribute: a string is its text, and a number is its numeral. -/
def printedAttr : Attr → Option String
  | .s v => some v
  | .n v => some v.1
  | _ => none

/-- The attribute at a path of names, through the maps of an item. Each name is one lookup in the map
    that the previous name gave. -/
def readPath : Attr → List String → Option Attr
  | v, [] => some v
  | v, s :: r => (mA.out v).bind fun m => (m.at s).bind fun w => readPath w r

/-- **The item as the key spec reads it**: the printed text at each name. A name is a path, a list of
    names that reads into the maps of the item, one own property for each name. A name may hold a `.`,
    which is an ordinary character, so the path `["a.b"]` and the path `["a", "b"]` are two paths. -/
def itemOf (t : Value) : DerivedKey.Item (List String) :=
  fun p => (readPath t p).bind printedAttr

variable {KS} {mem}
variable (V : DerivedKey.StringView) (hb : ∀ k, mem k ≠ .b) (c : Char) (specs : {k // k ∈ KS} → DerivedKey.KeySpec (List String))

/-- **The key part that the keys build at an item, or a refusal.** Each key name reads its spec at the
    item with `keyOf`, and gives the carrier of its member. One refused key refuses the key part. -/
def keyPartOf (item : DerivedKey.Item (List String)) : Option (KeyPart KS mem) :=
  if h : ∀ k, (carrierOf V c (mem k) (hb k) (DerivedKey.keyOf false false item (specs k))).isSome then
    some fun k => (carrierOf V c (mem k) (hb k) (DerivedKey.keyOf false false item (specs k))).get (h k)
  else none

variable {c0 : Codec} {t a : Value}

end DerivedItem

end Calculus
