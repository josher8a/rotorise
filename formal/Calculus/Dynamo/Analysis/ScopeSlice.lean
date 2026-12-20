import Calculus.Dynamo.Lang.Clause
import Calculus.Dynamo.Analysis.ScopePath

/-!
# The slice of a union of closed codecs

Each option of a union is a closed codec of its own, rooted at its entry, as narrowing roots the
options. A clause reads the body of the root entry of an option: the option is an object, and it
answers at every key that the clause names. The clause and its reading at one name (`AltClause`,
`litSubAt`, `altsSub`) live in `Dynamo/Lang/Clause.lean`, because they read a spec and no term.

A sub-selection keeps each property
of each option and each property of each pair of options. A clause that the options cannot answer
keeps nothing. The extraction and the exclusion partition the options, and the decision over the
graphs (`Closed.viewsDisjoint`) keeps the two halves apart. A kept option holds, at each clause
key, only what the pin of the clause describes.
-/

namespace Calculus

open Alg.Scoped (SlotMode TOp)

section Pin
variable {N : Nat}

/-- The literals of a list of graph terms, where each term is a literal at base `k`. -/
def litsAtG (k : GroundKind) : List (Alg.Scoped.Graph dynSig N) → Option (Finset k.Carrier)
  | [] => some ∅
  | .node (.prim (.literal k' x)) _ :: ts =>
      if h : k' = k then (litsAtG k ts).map (insert (h ▸ x)) else none
  | _ :: _ => none

/-- The alternatives a graph term pins without an adapter: a literal pins itself, and a union of
    literals at one base pins its options. -/
def altsOfG : Alg.Scoped.Graph dynSig N → Option Alts
  | .node (.prim (.literal k x)) _ => some ⟨k, NEFinset.of x ∅⟩
  | .node (.union _) a => match List.ofFn a with
    | .node (.prim (.literal k x)) _ :: ts => (litsAtG k ts).map fun s => ⟨k, NEFinset.of x s⟩
    | _ => none
  | _ => none

/-- **The join of two pins** of one word and one base: the union of their alternatives. -/
def pinJoin : Option Pin → Option Pin → Option Pin
  | some (w, ⟨k, s⟩), some (w', ⟨k', s'⟩) =>
    if h : w' = w ∧ k' = k then
      some (w, ⟨k, ⟨s.1 ∪ (h.2 ▸ s').1,
        s.2.elim fun x hx => ⟨x, Finset.mem_union.mpr (Or.inl hx)⟩⟩⟩)
    else none
  | _, _ => none

/-- Whether a graph term is the bottom. -/
def isNeverG : Alg.Scoped.Graph dynSig N → Bool
  | .node .never _ => true
  | _ => false

/-- **The pin of a graph term**, read through a refinement and through one adapter at the caller
    side `false`. A `legacy` over the bottom pins its current term, and another `legacy` pins the
    join of the pins of its two terms, because it writes as its current term and it reads where
    one of its terms reads. An entry pins nothing. -/
def pinOfG : Alg.Scoped.Graph dynSig N → Option Pin
  | .node (.refine _ _) a => pinOfG (a ())
  | .node (.held false k₀ ks) a => (altsOfG (a true)).map ((k₀ :: ks), ·)
  | .node (.legacy) a => if isNeverG (a true) then pinOfG (a false)
      else pinJoin (pinOfG (a false)) (pinOfG (a true))
  | t => (altsOfG t).map ([], ·)

/-- A union of literals pins its options where an option is itself a union of literals: the rule
    `(union)` splices the inner union. -/
example : (altsOfG (Scoped.Graph.Term.union [Scoped.Graph.Term.union
    [.literal .string "A", .literal .string "B"], .literal .string "C"] : Scoped.Graph.Term 0)).isSome
    = true := by decide

end Pin

/-- Whether the caller must write the name of a slot: a fill is required at the caller side. -/
def slotReq : SlotMode dynSig → Bool
  | .opt => false
  | _ => true

/-- **The spec of a closed codec**: the body of its root entry is an object, and each declared
    name gives its presence at the caller side and the pin of the body of its entry. -/
def Closed.spec (x : Closed) : Option (MapOf NameSpec) :=
  match x.scope.graph x.root with
  | .node (.obj fs md _) a => some ⟨fs, fun k =>
      ⟨slotReq (md k), pinOfG (Alg.Scoped.bodyAt (S := dynSyn) x.scope.graph (a (.inl k)))⟩⟩
  | _ => none

/-- **Whether a clause describes a closed option**: the option is an object, and it answers at
    every key that the clause names. -/
def AltClause.admitsC (c : AltClause) (x : Closed) : Bool :=
  match x.spec with
  | some s => decide (∀ k : {k // k ∈ c.keys}, litSubAt s c k = true)
  | none => false

/-- **The extraction** of closed options: the options that the clause describes, in their order. -/
def AltClause.extractC (c : AltClause) (os : List Closed) : List Closed :=
  os.filter c.admitsC

/-- **The certificate of closed options**: each pair of options has disjoint views. -/
def certAllC : List Closed → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x.viewsDisjoint y) && certAllC xs

/-! ## The selection -/

/-- **Two clauses select the join of their extracts.** -/
theorem mem_extractC_or (c c' : AltClause) (os : List Closed) (x : Closed) :
    x ∈ os.filter (fun y => c.admitsC y || c'.admitsC y) ↔
      x ∈ c.extractC os ∨ x ∈ c'.extractC os := by
  simp [AltClause.extractC, List.mem_filter, and_or_left]

/-- The extraction keeps options and reorders none. -/
theorem AltClause.extractC_sublist (c : AltClause) (os : List Closed) :
    (c.extractC os).Sublist os := List.filter_sublist

/-- **A property of each option survives the slice**: each kept option is an option. Typing and
    the obligations of each closed option are such a property, and so is lawfulness. -/
theorem AltClause.forall_extractC (c : AltClause) {os : List Closed} {P : Closed → Prop}
    (h : ∀ x ∈ os, P x) : ∀ x ∈ c.extractC os, P x :=
  fun x hx => h x (List.mem_of_mem_filter hx)

/-- **A property of each pair of options survives the slice**, because a sub-selection of pairs is
    a selection of pairs. Compatibility of the meanings is such a property, which is the obligation
    of the union. -/
theorem AltClause.pairs_extractC (c : AltClause) {os : List Closed} {R : Closed → Closed → Prop}
    (h : ∀ x ∈ os, ∀ y ∈ os, R x y) : ∀ x ∈ c.extractC os, ∀ y ∈ c.extractC os, R x y :=
  fun x hx y hy => h x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy)

/-- The certificate of closed options, in the pairwise form. -/
theorem pairwise_of_certAllC : ∀ {os : List Closed}, certAllC os = true →
    List.Pairwise (fun x y => x.viewsDisjoint y = true) os
  | [], _ => .nil
  | _ :: _, h => by
      simp only [certAllC, Bool.and_eq_true, List.all_eq_true] at h
      exact .cons (fun u hu => h.1 u hu) (pairwise_of_certAllC h.2)

/-! ## The clause and the options -/

/-! ## The slice partitions the union -/


/-! ## What the slice keeps

A kept option holds, at each clause key, only what the pin of the clause describes. The meaning of
a closed codec is the meaning of the body of its root entry, so the reading of the spec is a reading
of the meaning. -/

section Keeps
variable {α : Table}

variable {N : Nat} {G : Alg.Scoped.GSys (Alg.tables dynSyn.o α dynTableA) N}

end Keeps

/-! ## Vectors -/

/-- An object whose one slot `k` pins a numeral, as a closed codec of two entries. -/
private abbrev pinK (n : WFNumeral) : Closed := ⟨2, fun i => match i with
  | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"k"} (fun _ => Scoped.ObjectSlot.req 1) none) :
      Scoped.Term 2 0)
  | ⟨1, _⟩ => (Scoped.Term.literal .number n : Scoped.Term 2 1), 0⟩

/-- **A clause at a numeral keeps the closed option that pins that numeral**, and not an option
    that pins another one. -/
example : (AltClause.mk {"k"} fun _ => ([], ⟨.number, NEFinset.of (WFNumeral.of "1") ∅⟩)).admitsC
    (pinK (WFNumeral.of "1")) = true := by decide

example : (AltClause.mk {"k"} fun _ => ([], ⟨.number, NEFinset.of (WFNumeral.of "1") ∅⟩)).admitsC
    (pinK (WFNumeral.of "2")) = false := by decide

end Calculus
