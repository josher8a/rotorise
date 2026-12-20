import Calculus.Dynamo.Lang.ScopeSound
import Calculus.Dynamo.Lang.Store

/-!
# The nesting bound, over a closed codec

The calculus states no bound on the nesting of an attribute. The port gates each write at the bound
(`storeCodec`).
-/

namespace Calculus

variable {α : Table}

end Calculus

namespace Calculus.DynamoDB

variable {α : Table}

/-- The port gates every typed closed codec: `storeCodec` keeps the laws of `Closed.sound`. -/
theorem Closed.lawful_storeCodec {t : Calculus.Closed} (hty : t.Typed α) (hob : t.Obligations α) :
    Lawful (storeCodec (t.meaning α)) :=
  Calculus.lawful_storeCodec (Calculus.Closed.sound hty hob)

end Calculus.DynamoDB
