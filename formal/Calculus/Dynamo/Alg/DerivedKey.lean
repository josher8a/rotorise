import Calculus.Dynamo.Alg.Codec
import Calculus.Alg.DerivedKey

/-!
# The derived key as a codec of the store

The word of the key, its prefix law and the key of the host hold for any string, so they live in
`Alg/DerivedKey.lean`. This file states the key as a codec of the store: a segment list is a list
attribute of strings, and the write of the key prints one `S` attribute where the segment list is
good.
-/

namespace Calculus

namespace DerivedKey

variable (V : StringView)

/-- A segment list as an attribute: a list of strings. -/
def segsAttr (segs : List String) : Value := Attr.l (segs.map Attr.s)

/-- The strings of a list of attributes, or nothing where one is no string. -/
def strs : List Value → Option (List String)
  | [] => some []
  | Attr.s s :: r => (strs r).map (s :: ·)
  | _ :: _ => none

/-- The write of the key: a list of strings that is good prints one string. -/
def keyWrite (c : Char) : Value → Option Value
  | Attr.l vs =>
      match strs vs with
      | some segs => if Good V c segs then some (Attr.s (joinS V c segs)) else none
      | none => none
  | _ => none

/-! ## The write without the premise -/

/-! ## The null arm -/

/-- The null arm is lawful, vacuously. -/
theorem nullArm_lawful : Lawful (Codec.empty : Codec) := Alg.Lawful.empty

end DerivedKey

end Calculus
