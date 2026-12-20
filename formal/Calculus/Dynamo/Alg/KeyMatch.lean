import Calculus.Dynamo.Alg.DerivedKey

/-!
# The key match

A key spec chooses the parts of a key from the item. The spec is one of four arms, or a match: a
discriminator names one attribute of the item, and the value of that attribute selects the spec that
continues. A match is the dual of `extract(codec, pattern)`: the arms of the match are the cases of
a coproduct, and the discriminator value is the tag.

The arms of a match are a function from the literal to the spec. A function has one value at a
literal, so two arms with one literal have no representation, and no theorem needs a premise that
the literals differ. The host writes the arms as the keys of one object, which cannot repeat a key
either, or as cases, and construction refuses a literal that two cases name. A literal that the
function does not list maps to the arm `missing`.

The model is parametric in the name of an attribute. A name is opaque: the item is a function
from a name to the printed value, and no definition or theorem reads a name as a top-level
attribute. A later pass can instantiate the name with a path and change no law.

A leaf holds its parts, the tag of each component, and the length of the spec. A part holds the name of the attribute that it
reads and the print of the value at that name, because the host gives a transform the value at the
path of its component and nothing else. So the parts of an item are the prints at the names, and two
items that agree on the names that a spec reads give one key. The selection of the
leaf reads only the discriminator values. The key of a match is the key
of the arm that the selection reaches (`keyOf_match`), and the key of a leaf is `build`.
-/

namespace Calculus

namespace DerivedKey

/-! ## The spec -/

/-- The item as the match reads it: the printed value of an attribute, or none where the attribute
    is absent. A name is opaque. -/
abbrev Item (N : Type) := N → Option String

/-- A part of a leaf: the name of the attribute that the part reads, and the print of the value at
    that name. A part with no name reads no attribute. -/
structure Part (N : Type) where
  name : Option N
  print : Option String → Option Comp

/-- The part of an item: the print of the value at the name of the part. -/
def Part.eval {N : Type} (p : Part N) (i : Item N) : Option Comp := p.print (p.name.bind i)

/-- A leaf: the length of the spec, the parts, and the tag of each component. The tag is data of
    the schema, so it does not depend on the item. -/
structure Leaf (N : Type) where
  full : Nat
  comps : List (Part N)
  tags : List (Option String)

/-- The parts of a leaf for an item. -/
def Leaf.parts {N : Type} (l : Leaf N) (i : Item N) : List (Option Comp) :=
  l.comps.map (·.eval i)

/-- The names that a leaf reads. -/
def Leaf.reads {N : Type} (l : Leaf N) : List N := l.comps.flatMap fun p => p.name.toList

/-- A leaf whose parts read no attribute. A row of the vectors holds one item, so its leaves are
    constant. -/
def Leaf.const {N : Type} (full : Nat) (tags : List (Option String)) (ps : List (Option Comp)) :
    Leaf N :=
  ⟨full, ps.map fun p => ⟨none, fun _ => p⟩, tags⟩

/-- An arm that does not match. A leaf prints parts. `null` gives no key. `attr` gives the printed
    value of one attribute as the key, with no join, and refuses the empty value, because a full key
    is not empty. `missing` is the arm that the host lacks: the
    host throws there. -/
inductive Arm (N : Type) where
  | leaf (l : Leaf N)
  | null
  | attr (name : N)
  | missing

/-- The names that an arm reads. -/
def Arm.reads {N : Type} : Arm N → List N
  | .leaf l => l.reads
  | .null => []
  | .attr name => [name]
  | .missing => []

/-- A key spec: an arm, or a match on one discriminator with an arm for each literal. -/
inductive KeySpec (N : Type) where
  | arm (a : Arm N)
  | match_ (disc : N) (arms : String → KeySpec N)

/-- **The names that a spec reads**: the names of the arm, or the discriminator and the names of
    each arm of a match. The arms are a function of the literal, so the names are a predicate and
    not a list. -/
inductive KeySpec.Reads {N : Type} : KeySpec N → N → Prop
  | arm {a : Arm N} {n : N} : n ∈ a.reads → KeySpec.Reads (.arm a) n
  | disc {d : N} {arms : String → KeySpec N} : KeySpec.Reads (.match_ d arms) d
  | under {d : N} {arms : String → KeySpec N} {n : N} (v : String) :
      KeySpec.Reads (arms v) n → KeySpec.Reads (.match_ d arms) n

/-- The arms of a match from a list of literals. A literal that the list does not name is
    `missing`. The first entry of a literal wins, but the result is a function, so the match holds
    one arm for each literal. -/
def KeySpec.ofList {N : Type} (xs : List (String × KeySpec N)) : String → KeySpec N :=
  fun l => (xs.lookup l).getD (.arm .missing)

/-- The arms of a match from cases: a case names a list of literals and one arm, and each literal of
    the case selects the arm. A literal that no case names is `missing`. The host refuses two cases that
    name one literal, so a row has none. Where two cases name one, the first case wins here. -/
def KeySpec.ofCases {N : Type} : List (List String × KeySpec N) → String → KeySpec N
  | [], _ => .arm .missing
  | (ls, a) :: rest, l => if ls.contains l then a else KeySpec.ofCases rest l

/-- **A literal of a case selects the arm of the case**, where no other case names the literal. -/
theorem KeySpec.ofCases_of_mem {N : Type} {xs : List (List String × KeySpec N)} {ls : List String}
    {a : KeySpec N} {l : String} (hm : (ls, a) ∈ xs) (hl : ls.contains l = true)
    (hone : ∀ c ∈ xs, c.1.contains l = true → c = (ls, a)) : KeySpec.ofCases xs l = a := by
  induction xs with
  | nil => cases hm
  | cons c rest ih =>
    obtain ⟨ls', a'⟩ := c
    simp only [KeySpec.ofCases]
    cases h : ls'.contains l
    · have hne : (ls, a) ≠ (ls', a') := by
        intro he
        have : ls = ls' := (Prod.mk.inj he).1
        rw [← this, hl] at h
        exact Bool.noConfusion h
      have hm' : (ls, a) ∈ rest := by
        rcases List.mem_cons.mp hm with h' | h'
        · exact absurd h' hne
        · exact h'
      simp only [Bool.false_eq_true, if_false]
      exact ih hm' fun c hc hcl => hone c (List.mem_cons_of_mem _ hc) hcl
    · have := hone (ls', a') List.mem_cons_self h
      simp only [if_true]
      exact (Prod.mk.inj this).2

/-- **A literal that no case names selects `missing`.** -/
theorem KeySpec.ofCases_of_none {N : Type} {xs : List (List String × KeySpec N)} {l : String}
    (h : ∀ c ∈ xs, c.1.contains l = false) : KeySpec.ofCases xs l = .arm .missing := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨ls', a'⟩ := c
    simp only [KeySpec.ofCases]
    have h1 := h (ls', a') List.mem_cons_self
    simp only [h1, Bool.false_eq_true, if_false]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

/-! ## The selection -/

/-- The arm that an item reaches. An absent discriminator reaches `missing`, as does a literal that
    names no arm. -/
def select {N : Type} (i : Item N) : KeySpec N → Arm N
  | .arm a => a
  | .match_ d arms =>
      match i d with
      | none => .missing
      | some v => select i (arms v)

/-- What the host gave: a throw, no key, the printed attribute as the key, or the segments. The
    printed attribute is never the empty string, and the segments of a full key are never the empty
    text: a full key that prints the empty text is a refusal. -/
inductive Out where
  | refused
  | nothing
  | raw (k : String)
  | segs (ss : List String)
  deriving DecidableEq

/-- The key of an arm for an item. -/
def Arm.key {N : Type} (allowPartial enforce : Bool) (i : Item N) : Arm N → Out
  | .leaf l =>
      match build l.full allowPartial enforce l.tags (l.parts i) with
      | none => .refused
      | some ss => .segs ss
  | .null => .nothing
  | .attr n =>
      match i n with
      | none => .nothing
      | some v => if v = "" then .refused else .raw v
  | .missing => .refused

/-- The key of a spec for an item: the key of the arm that the item reaches. -/
def keyOf {N : Type} (allowPartial enforce : Bool) (i : Item N) (s : KeySpec N) : Out :=
  (select i s).key allowPartial enforce i

/-! ## The laws of the selection -/

variable {N : Type} {allowPartial enforce : Bool} {i i' : Item N}

/-- **The key of a match is the key of the arm that the item selects.** -/
theorem keyOf_match {d : N} {arms : String → KeySpec N} {v : String} (h : i d = some v) :
    keyOf allowPartial enforce i (.match_ d arms) = keyOf allowPartial enforce i (arms v) := by
  simp [keyOf, select, h]

/-- **An absent discriminator selects nothing.** The host throws. -/
theorem select_absent {d : N} {arms : String → KeySpec N} (h : i d = none) :
    select i (.match_ d arms) = .missing := by
  simp [select, h]

/-- **A literal that names no arm selects nothing.** The host throws. -/
theorem select_unknown {d : N} {arms : String → KeySpec N} {v : String} (h : i d = some v)
    (hv : arms v = .arm .missing) : select i (.match_ d arms) = .missing := by
  simp [select, h, hv]

/-- The key of an item that selects nothing is a refusal. -/
theorem keyOf_refused {s : KeySpec N} (h : select i s = .missing) :
    keyOf allowPartial enforce i s = .refused := by
  simp [keyOf, h, Arm.key]

/-- A match whose arm is `null` gives no key. -/
theorem keyOf_null {s : KeySpec N} (h : select i s = .null) :
    keyOf allowPartial enforce i s = .nothing := by
  simp [keyOf, h, Arm.key]

/-- **A key of an attribute that the host gives has a character.** Where the arm is an attribute
    and the key is the printed value, the value is not empty. -/
theorem Arm.key_attr_raw_ne_empty {n : N} {k : String}
    (h : (Arm.attr n).key allowPartial enforce i = .raw k) : k ≠ "" := by
  intro hk
  subst hk
  simp only [Arm.key] at h
  cases hi : i n with
  | none => simp [hi] at h
  | some v =>
      by_cases hv : v = "" <;> simp [hi, hv] at h

/-! ## The support of a key -/

/-- **Two items that agree on the names of a leaf give one list of parts.** -/
theorem Leaf.parts_congr {l : Leaf N} (h : ∀ n ∈ l.reads, i n = i' n) : l.parts i = l.parts i' := by
  refine List.map_congr_left fun p hp => ?_
  cases hn : p.name with
  | none => simp [Part.eval, hn]
  | some n =>
      have : i n = i' n := h n (by
        simp only [Leaf.reads, List.mem_flatMap]
        exact ⟨p, hp, by simp [hn]⟩)
      simp [Part.eval, hn, this]

/-- Two items that agree on the names of an arm give one key at the arm. -/
theorem Arm.key_congr {a : Arm N} (h : ∀ n ∈ a.reads, i n = i' n) :
    a.key allowPartial enforce i = a.key allowPartial enforce i' := by
  cases a with
  | leaf l => simp [Arm.key, Leaf.parts_congr h]
  | null => rfl
  | attr n => simp [Arm.key, h n (by simp [Arm.reads])]
  | missing => rfl

/-! ## Flattening -/

/-! ## The key inside one arm -/

/-- The segments of a leaf as characters. -/
def charSegs (ss : List String) : List (List Char) := ss.map String.toList

/-! ## The collision of two arms -/

/-! ## The case of the owner -/

/-- The two items of a collision: two literals, one arm. -/
def twin : KeySpec String :=
  .match_ "K" (KeySpec.ofList
    [("x", .arm (.leaf (.const 1 [some "A"] [some (.named "A" "1")]))),
     ("y", .arm (.leaf (.const 1 [some "A"] [some (.named "A" "1")])))])

/-- **The collision has an instance.** Two items with different literals print one key. -/
theorem twin_collides :
    keyOf false false (fun n => if n = "K" then some "x" else none) twin =
      keyOf false false (fun n => if n = "K" then some "y" else none) twin ∧
    keyOf false false (fun n => if n = "K" then some "x" else none) twin = .segs ["A", "1"] := by
  decide

end DerivedKey

end Calculus
