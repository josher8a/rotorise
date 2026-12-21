import Calculus.JSON.Levels

/-!
# One example of each generic level at JSON, with a control

Each example is a fact that the kernel checks by `decide`, and each control fails where the
example holds. The examples show that each level at JSON states something about JSON values.

* L0: the scope `{a: array(num)}` reads `{a: [1, 2]}`, and refuses `{a: ["x"]}`.
* L1: a number and a string are disjoint, a number and a number-or-string are not; a number is
  below a number-or-string, and the converse fails.
* L2: the precondition of an open object `{k: num, ..}` at the name `m` is one condition that
  holds on `{m: {k: 1}}` and fails on `{m: {k: "x"}}`, as the admission row does. The guard
  `m.k is a number` keeps the number option of two, and the guard `m.k is a string` does not.
* L3: the path `a` of `{a: array(num)}` reaches one frame, which reads `[1]` and refuses `"x"`. The
  path `z` reaches one frame, which refuses each value.
-/

namespace Calculus.JSON.Examples

open Alg Alg.Scoped

/-- A term of a scope at JSON. -/
abbrev T (w k : Nat) := Alg.Scoped.Term jsonSig w k

/-- The tables of JSON: JSON has no generator. -/
def τ0 : (s : Bool) → TableAt jsonSig s := fun _ g => nomatch g

/-- The scope `{a: array(num)}`: entry 0 the object, entry 1 the array, entry 2 the number. -/
def sc : Alg.Scoped.Closed jsonSig 3 := fun i => match i with
  | ⟨0, _⟩ => (Alg.Scoped.Term.object {"a"} (fun _ => ObjectSlot.req 1) none : T 3 0)
  | ⟨1, _⟩ => (Alg.Scoped.Term.array 2 : T 3 1)
  | ⟨2, _⟩ => (Alg.Scoped.Term.prim .num : T 3 2)

/-- The value `{a: [1, 2]}`. -/
def aNums : Json := .obj {"a"} (fun _ => .arr [.num 1, .num 2])

/-- The value `{a: ["x"]}`. -/
def aStr : Json := .obj {"a"} (fun _ => .arr [.str "x"])

/-- A scope of one entry: a ground. -/
def one (g : JGround) : Alg.Scoped.Closed jsonSig 1 := fun i => match i with
  | ⟨0, _⟩ => (Alg.Scoped.Term.prim g : T 1 0)

/-- A scope of one entry: the union of two grounds. -/
def two (g g' : JGround) : Alg.Scoped.Closed jsonSig 1 := fun i => match i with
  | ⟨0, _⟩ => (Alg.Scoped.Term.union [Alg.Scoped.Term.prim g, Alg.Scoped.Term.prim g'] : T 1 0)

/-- The open object `{k: g, ..}`. -/
def clK (g : JGround) : Rooted jsonSig := ⟨3, fun i => match i with
  | ⟨0, _⟩ => (Alg.Scoped.Term.object {"k"} (fun _ => ObjectSlot.req 1) (some 2) : T 3 0)
  | ⟨1, _⟩ => (Alg.Scoped.Term.prim g : T 3 1)
  | ⟨2, _⟩ => (Alg.Scoped.Term.opaq : T 3 2), 0⟩

/-- The item `{m: {k: v}}`. -/
def itemM (v : Json) : Json := .obj {"m"} (fun _ => .obj {"k"} (fun _ => v))

/-- The options to keep: those that read `{k: 0}`. -/
def keepNum (x : Rooted jsonSig) : Bool :=
  ((Rooted.meaning (S := jsonSyn) τ0 x).p (Json.obj {"k"} fun _ => Json.num 0)).isSome

/-- The guard `m.k is a number`. -/
def gNum : List (F (Cnd JTest)) := [.cond ⟨[.name "m", .name "k"], .type [.num]⟩]

/-- The guard `m.k is a string`. -/
def gStr : List (F (Cnd JTest)) := [.cond ⟨[.name "m", .name "k"], .type [.str]⟩]

/-- The cover that covers no term. -/
def noCover : (x : Rooted jsonSig) → Alg.Scoped.Graph jsonSig x.N → Option (Rooted jsonSig) :=
  primFilter (S := jsonSyn) fun _ => false

/-- The evaluation of a guard on an item. -/
def evalF (gs : List (F (Cnd JTest))) (R : Json) : Bool := gs.all fun x => F.eval (Cnd.eval jsonSyn) x R

/-- Whether each frame that the path reaches in `{a: array(num)}` reads the value. -/
def frames (π : List Seg) (v : Json) : Option (List Bool) :=
  (Rooted.at (S := jsonSyn) ⟨3, sc, 0⟩ π).map fun fs => fs.map fun g => ((GFrame.sem τ0 g).p v).isSome

/-! ## L0: the meaning -/

example : ((Closed.meaning τ0 sc 0).p aNums).isSome = true := by decide
example : ((Closed.meaning τ0 sc 0).p aStr).isSome = false := by decide

/-! ## L1: the selection of options

The control of the disjointness shares the value `3`. -/

example : disjoint (B := jsonSig) (one .num) 0 (one .str) 0 = true := by decide
example : disjoint (B := jsonSig) (one .num) 0 (two .num .str) 0 = false := by decide
example : ((Closed.meaning τ0 (one .num) 0).p (.num 3)).isSome = true := by decide
example : ((Closed.meaning τ0 (two .num .str) 0).p (.num 3)).isSome = true := by decide
example : belowAt (B := jsonSig) .host (one .num) 0 (two .num .str) 0 = true := by decide
example : belowAt (B := jsonSig) .host (two .num .str) 0 (one .num) 0 = false := by decide

/-! ## L2: the guard -/

example : (Rooted.preconditionOf (S := jsonSyn) (A := JTest) (clK .num) [.name "m"]).map
    (fun gs => (gs.length, gs.all fun c => Cnd.eval jsonSyn c (itemM (.num 1)),
      gs.all fun c => Cnd.eval jsonSyn c (itemM (.str "x")))) = some (1, true, false) := by decide
example : Rooted.admAt (S := jsonSyn) τ0 (clK .num) [.name "m"] (itemM (.num 1)) = true := by decide
example : Rooted.admAt (S := jsonSyn) τ0 (clK .num) [.name "m"] (itemM (.str "x")) = false := by decide
example : certC (S := jsonSyn) noCover [clK .num, clK .str] keepNum [.name "m"] gNum = true := by decide
example : certC (S := jsonSyn) noCover [clK .num, clK .str] keepNum [.name "m"] gStr = false := by decide
example : (evalF gNum (itemM (.num 1)), evalF gNum (itemM (.str "x"))) = (true, false) := by decide

/-! ## L3: the paths -/

example : (frames [.name "a"] (.arr [.num 1]), frames [.name "a"] (.str "x"),
    frames [.name "z"] (.arr [.num 1])) = (some [true], some [false], some [false]) := by decide

end Calculus.JSON.Examples
