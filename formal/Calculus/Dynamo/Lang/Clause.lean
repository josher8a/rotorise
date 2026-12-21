import Calculus.Dynamo.Lang.Term
import Calculus.Lang.CodecPath
import Calculus.Alg.Guard

/-!
# The data of a clause

A clause at a union names keys and the pin of each key (`AltClause`). An option answers a clause
through the spec of each declared name (`NameSpec`): whether the caller must write the name, and the
pin of its field (`Pin`). A precondition is a list of conditions (`Cond`), each a test at a path
into the item (`readPath`). Each declaration here reads data, and no term.
-/

namespace Calculus

open Alg (Seg)

/-- **What a name is pinned to**: the adapter word, and the alternatives under the word. The word
    is the generators of a `held` in order. The empty word is the native form, so `decimal` pins
    under `[(.decimalText, false)]` and a literal under `[]`. The word is part of the pin because a
    `held` admits the caller's value and not the literal beneath it: a clause at the same literal
    under another word describes other values. -/
abbrev Pin := Word × Alts

/-- One declared name, as a slice reads it: whether the caller must write the name, and the pin
    of its field.

    `required` is the presence at the caller side, `isReqAt .host`. A fill is required there,
    because a fill is optional on the read alone. -/
structure NameSpec where
  required : Bool
  pin : Option Pin

/-- A declared name's pin lies inside the clause's: the same adapter word, the same base, and
    alternatives that are a subset of the clause's.

    **Containment, not membership.** A name pinned to `a | b` admits values at both, so a clause
    at `a` alone does not describe it.

    Four rows, one per base whose carrier has more than one value. `null` has no row because its
    carrier has one inhabitant, so a clause there would keep every member rather than select
    among them. A name pinned at one base against a clause at another is no match, which is the
    `_` row. -/
def altsSub : Option Pin → Pin → Bool
  | some (w, ⟨.string, x⟩),  (w', ⟨.string, c⟩)  => decide (w = w') && decide (∀ a ∈ x.1.val, a ∈ c.1.val)
  | some (w, ⟨.number, x⟩),  (w', ⟨.number, c⟩)  => decide (w = w') && decide (∀ a ∈ x.1.val, a ∈ c.1.val)
  | some (w, ⟨.boolean, x⟩), (w', ⟨.boolean, c⟩) => decide (w = w') && decide (∀ a ∈ x.1.val, a ∈ c.1.val)
  | some (w, ⟨.binary, x⟩),  (w', ⟨.binary, c⟩)  => decide (w = w') && decide (∀ a ∈ x.1.val, a ∈ c.1.val)
  | _, _ => false

/-- **A clause at union level**: the names it speaks about, and the pin it admits at each.

    No index: a union declares no key set, so the clause carries no proof that the options pin its
    names. A clause that names a key no option pins admits no option, and extracts nothing. -/
structure AltClause where
  keys : Finset Name
  pin : {k // k ∈ keys} → Pin

/-- One clause key, answered against one option's spec: the name is declared, the caller must
    write it, and its pin lies inside the clause's.

    Required presence is read because an optional literal name admits the map that omits the
    name, so the option holds values outside every fibre the clause describes, and
    the clause does not describe the option. A fill is required at the caller side, so a fill is
    kept. -/
def litSubAt (s : MapOf NameSpec) (c : AltClause) (k : {k // k ∈ c.keys}) : Bool :=
  match s.at k.1 with
  | some ns => ns.required && altsSub ns.pin (c.pin k)
  | none => false

/-! ## The precondition as data -/

/-- A test that the store evaluates on one stored attribute. -/
inductive Test where
  /-- The attribute is one of the literals, at one base. The list holds at least one literal. -/
  | «in» (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier)
  /-- The attribute has the member. -/
  | type (m : Member)
  /-- The attribute exists. -/
  | «exists»

/-- A condition: a test at a path into the item. A precondition is a list of conditions, and the
    precondition holds where each condition holds. -/
abbrev Cond : Type := Alg.Cnd Test

/-- **The attribute at a path into an item**, read with the segment read of the store
    (`Alg.getSeg`), which the write at a path (`Alg.putPath`) also reads. -/
abbrev readPath : List Seg → Attr → Option Attr := Alg.readPath (S := dynSyn)

/-- The test on an attribute. -/
def Test.eval : Test → Attr → Bool
  | .in k x xs, a => (x :: xs).any fun y => inL k y a
  | .type m, a => decide (a.member = m)
  | .exists, _ => true

/-- The tests are the atoms of the conditions of DynamoDB. -/
instance : Alg.Atoms dynSyn Test := ⟨Test.eval⟩

/-- **A condition on an item**: the attribute at the path exists, and the test holds on the
    attribute. -/
abbrev Cond.eval (c : Cond) (R : Attr) : Bool := Alg.Cnd.eval dynSyn c R

/-- **A precondition**: a condition, or the Boolean algebra over the conditions that a condition
    expression of DynamoDB evaluates: NOT, OR and AND. A condition at a path that the item does not
    hold is false, so `not` of `exists` is the function attribute_not_exists of DynamoDB. `bot` holds
    on no item. -/
abbrev Pre : Type := Alg.F Cond

/-- **A precondition on an item**: the evaluation is a homomorphism of Boolean algebras into
    `Bool`, by definition. -/
abbrev Pre.eval (p : Pre) (R : Attr) : Bool := Alg.F.eval Cond.eval p R

/-- The segment read of a name at DynamoDB: the entry of a map, and nothing on any other attribute. -/
theorem getSeg_name (k : String) (a : Attr) :
    Alg.getSeg (S := dynSyn) (.name k) a =
      match a with
      | .m keys g => (⟨keys, g⟩ : MapOf Attr).at k
      | _ => none := by
  cases a <;> rfl

/-- A path read with one more segment reads that segment after the path. -/
theorem readPath_append (π : List Seg) (s : Seg) (R : Attr) :
    readPath (π ++ [s]) R = (readPath π R).bind (Alg.getSeg (S := dynSyn) s) := by
  simp only [readPath]
  rw [Alg.readPath_append_all]
  congr 1; funext a
  simp only [Alg.readPath]
  cases Alg.getSeg (S := dynSyn) s a <;> rfl

end Calculus
