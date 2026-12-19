import Calculus.Alg.Retract.Lists
import Calculus.Dynamo.Alg.Products

/-!
# The list on retracts at the DynamoDB carrier

`listRetract pre sp suf` is the pull of the list lift `Retract.listLift` along the list summand
`lS`: the positional list over a prefix, at most one spread, and a suffix, each position a retract
of `Attr`. The list is total, and monotone in each position with no premise. It keeps the bijection
where each position is a bijection.

`listRetract_square` is the square to `listCodec` with a prefix and a suffix: an equation of the
maps `f`, with no premise.
-/

namespace Calculus

open Alg Retract

/-- **The positional list** of retracts: a prefix, at most one spread, and a suffix. -/
def listRetract (pre : List (Retract Attr)) (sp : Option (Retract Attr))
    (suf : List (Retract Attr)) : Retract Attr :=
  pull lS.p.piso (listLift pre sp suf)

/-- **The list is monotone** in each position, with no premise. -/
theorem listRetract_mono {pre pre' suf suf' : List (Retract Attr)} {sp sp' : Option (Retract Attr)}
    (hp : List.Forall₂ Retract.Le pre pre') (hs : Option.Rel Retract.Le sp sp')
    (hf : List.Forall₂ Retract.Le suf suf') :
    (listRetract pre sp suf).Le (listRetract pre' sp' suf') :=
  pull_mono _ (listLift_mono hp hs hf)

/-- **The list keeps the bijection**: each position is a bijection. -/
theorem listRetract_bij {pre suf : List (Retract Attr)} {sp : Option (Retract Attr)}
    (h : ∀ b, (b ∈ pre ∨ sp = some b ∨ b ∈ suf) → b.Bij) : (listRetract pre sp suf).Bij :=
  pull_bij _ (listLift_bij h)

/-- **The square of the list**: `listCodec` with a prefix, a spread and a suffix, at each
    orientation, with no premise. -/
theorem listRetract_square (pre suf : List (Retract Attr)) (sp : Option (Retract Attr)) :
    ((listRetract pre sp suf).codec (M := Member)).f =
      (listCodec (pre.map Retract.codec) (sp.map Retract.codec) (suf.map Retract.codec)).f :=
  pullList_square lS pre suf sp

end Calculus
