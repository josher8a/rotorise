-- `Finset.sup`, for `Json.depth` at `obj`: the names are a set, so the layer below is a supremum
-- over the key set and not a fold down a list.
import Mathlib.Data.Finset.Lattice.Fold
import Calculus.Alg.Maps

/-!
# The JSON carrier

A JSON value, its decidable equality, and its depth. An object is a finite set of names with one
value at each name: the canonical object. The map prism of the meaning inverts its build, and a
list of pairs admits a repeated name and two orders of one object, so the object is no list.
-/

namespace Calculus.JSON

/-- A JSON value. A number is an integer. An object is a finite set of names with one value at
    each name. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (keys : Finset String) (f : {k // k ∈ keys} → Json)

mutual
/-- **Equality of JSON values is decidable.** An object compares its key sets, then each value at
    a key. -/
def Json.decEq : (a b : Json) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool x, .bool y => if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Json.bool.inj e))
  | .num x, .num y => if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Json.num.inj e))
  | .str x, .str y => if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Json.str.inj e))
  | .arr xs, .arr ys =>
    match Json.decEqL xs ys with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => h (Json.arr.inj e))
  | .obj ks f, .obj ks' g =>
    match Alg.decFinset ks ks' with
    | isFalse h => isFalse (fun e => h (by cases e; rfl))
    | isTrue h => by
      subst h
      exact match @Fintype.decidableForallFintype _ (fun k => f k = g k)
          (fun k => Json.decEq (f k) (g k)) _ with
        | isTrue h => isTrue (by congr; funext k; exact h k)
        | isFalse h => isFalse (fun e => h (fun k => by cases e; rfl))
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _ _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _ _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _ _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _ _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _ _
  | .obj _ _, .null | .obj _ _, .bool _ | .obj _ _, .num _ | .obj _ _, .str _
  | .obj _ _, .arr _ => isFalse (fun e => by cases e)
/-- The list mirror at `arr`. -/
def Json.decEqL : (xs ys : List Json) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match Json.decEq x y, Json.decEqL xs ys with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (fun e => h (List.cons.inj e).1)
    | _, isFalse h => isFalse (fun e => h (List.cons.inj e).2)
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
end

instance : DecidableEq Json := Json.decEq

mutual
/-- **The depth of a JSON value**: the termination measure of the meaning. A container is one
    layer deeper than each of its values. -/
def Json.depth : Json → Nat
  | .null | .bool _ | .num _ | .str _ => 1
  | .arr xs => Json.depthL xs + 1
  | .obj keys f => (keys.attach.sup fun k => Json.depth (f k)) + 1
/-- The list mirror at `arr`. -/
def Json.depthL : List Json → Nat
  | [] => 1
  | x :: xs => max (Json.depth x) (Json.depthL xs)
end

/-- Each value has a positive depth. -/
theorem Json.depth_pos (a : Json) : 0 < Json.depth a := by
  cases a <;> simp [Json.depth]

/-- An element of a list is no deeper than the depth of the list. -/
theorem Json.depth_le_depthL : ∀ {xs : List Json} {a : Json}, a ∈ xs → Json.depth a ≤ Json.depthL xs
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => le_trans (Json.depth_le_depthL h) (Nat.le_max_right _ _)

/-- A value at a name of an object is one layer below the object. -/
theorem Json.depth_obj_entry {keys : Finset String} {f : {k // k ∈ keys} → Json}
    (k : {k // k ∈ keys}) : Json.depth (f k) + 1 ≤ Json.depth (.obj keys f) :=
  Nat.succ_le_succ (Finset.le_sup (f := fun k => Json.depth (f k)) (Finset.mem_attach _ k))

end Calculus.JSON
