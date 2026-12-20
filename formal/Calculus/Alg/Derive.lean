import Calculus.Alg.Agree
import Calculus.Alg.Combinators

/-!
# The item with derived keys

A derived key lives only in the stored universe. Encode writes the key of the item. Decode never
reads a key, and a row may lack the key. The key adds no information to the item, so decode
deletes the key.

The key part of a row has its own carrier `κ`. A `Split` is a lens from the row onto its key part:
`keep` reads the key part, `join` puts a key part into a row, and `drop` is the complement, the row
without its key part. The key part is absent where the row holds no `κ` at the key names, so `keep`
gives an option. No law reads a name, so the generic layer states the lens, and a universe gives an
instance.

`graph` writes the item with its codec and writes the key part of the item. It reads a row only
where the key part of the row equals the key part of the item that the codec reads from the part
outside the keys. The graph is a prism, so `Lawful` holds in both orientations.
-/

namespace Calculus.Alg

variable {V M : Type}

/-- **A split of the row at the key names, as a lens onto the key part `κ`.** `rows` holds the values
    that the split cuts. `keep a` is the key part of the row `a`, and `none` where the row holds no
    key part. `join x y` is the row `x` with the key part `y`. `drop a` is the complement: the row
    without its key part. `keep_join` is PutGet, `join_keep` is GetPut, and `drop_join` states that
    `join` leaves the complement alone. -/
structure Split (V κ : Type) where
  /-- The values that the split cuts: the rows. -/
  rows : V → Prop
  /-- The row without its key part. -/
  drop : V → V
  /-- The key part of a row, or none where the row holds no key part. -/
  keep : V → Option κ
  /-- The row with the key part. -/
  join : V → κ → V
  /-- PutGet: the key part of a joined row is the part that the join put. -/
  keep_join : ∀ {x}, rows x → ∀ y, keep (join x y) = some y
  /-- A joined row has the complement of the first row. -/
  drop_join : ∀ {x}, rows x → ∀ y, drop (join x y) = drop x
  /-- GetPut: a row is its complement joined to its key part. -/
  join_keep : ∀ {a y}, keep a = some y → join (drop a) y = a

variable {κ : Type} (s : Split V κ) [DecidableEq κ]



variable (c : Codec V M) (k : V → κ)

variable {member : V → M} {c k}

end Calculus.Alg
