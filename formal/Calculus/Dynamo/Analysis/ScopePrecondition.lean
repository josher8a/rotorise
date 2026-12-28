import Calculus.Dynamo.Lang.Clause
import Calculus.Dynamo.Analysis.ScopePath
import Calculus.Lang.ScopeGuard

/-!
# The precondition of a closed clause

A closed clause is a `Closed`: one scope and a root entry. The precondition of a clause is generic
over the signature and over the condition language (`Alg.Scoped.Rooted.preconditionOf`): each row of
the walk prints a domain with the printer of the target. DynamoDB supplies the printer of its tests
(`dynPrinter`): a literal and a union of literals at one base give `in`, a base gives `type`, `opaque`
gives `exists`, a map gives `type M`, and a stored predicate gives no test.

`Closed.preconditionOfC_exact` states that the precondition holds on an item exactly where the
stored view of the clause admits the attribute at the path.
-/

namespace Calculus

open Alg (Seg OK Mean)
open Alg.Scoped (TOp SlotMode viewG keyPos Rooted Printer)

/-- **A primitive reads where its row writes**, because each DynamoDB primitive is self-dual. -/
theorem ground_reads (g : Ground) (A : Attr) :
    ((groundCodec g).p A).isSome = Alg.PrimAdm.admV (S := dynSyn) g A := by
  rw [← ground_selfdual]
  exact (Bool.eq_iff_iff.mpr (Alg.PrimAdm.admV_exact (S := dynSyn) g A)).symm

/-! ## The printer of DynamoDB -/

/-- The bits of a stored type are sound where the member is the member of the attribute. -/
theorem bitsOK_type {A : Attr} {mem : Option Member} (hm : ∀ m, mem = some m → A.member = m) (m : Member) :
    OK (match (generalizing := false) mem with
      | some m' => (m' == m, m' != m)
      | none => (true, true)) ((Test.type m).eval A) := by
  cases mem with
  | none => exact Alg.Scoped.ok_top
  | some m' =>
    have h := hm m' rfl
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · show decide (A.member = m) = false
      rw [h]; simpa using h1
    · show decide (A.member = m) = true
      rw [h]; simpa using h2

/-- The bits of `in` are sound where the member is the member of the attribute: a literal of another
    member is no value of the attribute. -/
theorem bitsOK_in {A : Attr} {mem : Option Member} (hm : ∀ m, mem = some m → A.member = m)
    (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier) :
    OK (match (generalizing := false) mem with
      | some m => bif m == k.member then (true, true) else (false, true)
      | none => (true, true)) ((Test.in k x xs).eval A) := by
  cases mem with
  | none => exact Alg.Scoped.ok_top
  | some m =>
    cases hb : (m == k.member)
    · refine ⟨fun _ => ?_, fun h => by
        change (bif m == k.member then (true, true) else (false, true)).2 = false at h
        rw [hb] at h; exact nomatch h⟩
      show (x :: xs).any (fun y => inL k y A) = false
      refine List.any_eq_false.mpr fun y _ hy => ?_
      have hA := inL_iff.mp hy
      have := hm m rfl
      have h2 : (k.prism.into y).member = k.member := k.summand.hμ y
      rw [hA, h2] at this
      rw [this] at hb; simp at hb
    · simp only [hb, cond_true]; exact Alg.Scoped.ok_top

/-- The bits of `in` at a literal are exact: the attribute is the literal. -/
theorem bitsOK_lit {A : Attr} {g : GroundKind} {v : g.Carrier} (hA : A = g.prism.into v)
    (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier) :
    OK ((x :: xs).any (fun y => inL k y (g.prism.into v)),
      !(x :: xs).any (fun y => inL k y (g.prism.into v))) ((Test.in k x xs).eval A) := by
  subst hA
  refine ⟨fun h => h, fun h => ?_⟩
  show (x :: xs).any (fun y => inL k y (g.prism.into v)) = true
  revert h
  generalize (x :: xs).any (fun y => inL k y (g.prism.into v)) = b
  cases b <;> intro h
  · exact nomatch h
  · rfl

/-- The bits of a test on the attributes of a member (`none`: any attribute). -/
def Test.onMember : Option Member → Test → Bool × Bool
  | _, .exists => (true, false)
  | some m, .in k _ _ => bif m == k.member then (true, true) else (false, true)
  | some m', .type m => (m' == m, m' != m)
  | none, _ => (true, true)

/-- The bits of a test on the attributes that a ground reads: a literal decides `in`. -/
def Test.onGround : Ground → Test → Bool × Bool
  | .literal g v, .in k x xs =>
      let b := (x :: xs).any fun y => inL k y (g.prism.into v)
      (b, !b)
  | .literal g _, t => Test.onMember (some g.member) t
  | .base g, t => Test.onMember (some g.member) t

/-- The literals of one base in a list of grounds, where each ground is a literal of the base. -/
def litsOf (k : GroundKind) : List Ground → Option (List k.Carrier)
  | [] => some []
  | .literal k' x :: gs => if h : k' = k then (litsOf k gs).map (h ▸ x :: ·) else none
  | _ => none

/-- The literals that `litsOf` gives are the list of grounds. -/
theorem litsOf_some {k : GroundKind} : ∀ {gs : List Ground} {xs : List k.Carrier},
    litsOf k gs = some xs → gs = xs.map (Ground.literal k)
  | [], xs, h => by simp only [litsOf, Option.some.injEq] at h; subst h; rfl
  | .literal k' x :: gs, xs, h => by
      simp only [litsOf] at h
      split at h
      · next he =>
        subst he
        obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [litsOf_some hys]
      · exact nomatch h
  | .base _ :: _, _, h => nomatch h

/-- The print of a ground: a base is its stored type, a literal is `in` of one literal. -/
def Test.ofGround : Ground → Option (List Test)
  | .base k => some [.type k.member]
  | .literal k x => some [.in k x []]

/-- The print of a union of grounds: literals of one base are one `in`; any other union refuses. -/
def Test.ofUnion : List Ground → Option (List Test)
  | .literal k x :: gs => (litsOf k gs).map fun xs => [.in k x xs]
  | _ => none

/-- A base reads the attributes of its member. -/
theorem base_reads (k : GroundKind) (A : Attr) :
    ((groundCodec (.base k)).p A).isSome = decide (A.member = k.member) := by
  rw [ground_reads]
  cases k <;> cases A <;> rfl

/-- A literal reads the attribute that it stores. -/
theorem lit_reads (k : GroundKind) (x : k.Carrier) (v : Attr) :
    ((Mean.ground (B := dynSig) (.literal k x)).p v).isSome = inL k x v :=
  ground_reads (.literal k x) v

/-- A ground reads the attributes of its member. -/
theorem ground_member (g : Ground) {v : Attr} (h : ((Mean.ground (B := dynSig) g).p v).isSome = true) :
    v.member = (match g with | .base k => k.member | .literal k _ => k.member) := by
  have hμ := (Alg.ground_mem (B := dynSig) g (Option.some_get h).symm).1
  cases g with
  | base k => cases k <;> exact (Option.some.inj hμ).symm
  | literal k x => cases k <;> exact (Option.some.inj hμ).symm

/-- The bits of a test on the attributes of a member are sound. -/
theorem Test.onMember_sound (om : Option Member) (t : Test) (v : Attr)
    (hm : ∀ m, om = some m → v.member = m) : OK (Test.onMember om t) (t.eval v) := by
  cases t with
  | «exists» => exact ⟨fun h => (nomatch h), fun _ => rfl⟩
  | «in» k x xs => cases om with
    | none => exact Alg.Scoped.ok_top
    | some m => exact bitsOK_in (A := v) (mem := some m) hm k x xs
  | type m => cases om with
    | none => exact Alg.Scoped.ok_top
    | some m' => exact bitsOK_type (A := v) (mem := some m') hm m

/-- The bits of a test on the attributes that a ground reads are sound. -/
theorem Test.onGround_sound (g : Ground) (t : Test) (v : Attr)
    (hv : ((Mean.ground (B := dynSig) g).p v).isSome = true) : OK (Test.onGround g t) (t.eval v) := by
  have hm := ground_member g hv
  cases g with
  | base k => exact Test.onMember_sound _ t v fun m h => by cases h; exact hm
  | literal g0 v0 =>
    cases t with
    | «in» k x xs =>
      have hA : v = g0.prism.into v0 := inL_iff.mp ((lit_reads g0 v0 v).symm.trans hv)
      exact bitsOK_lit hA k x xs
    | type m => exact Test.onMember_sound _ _ v fun m h => by cases h; exact hm
    | «exists» => exact Test.onMember_sound _ _ v fun m h => by cases h; exact hm

/-- **The printer of DynamoDB**: the tests print each domain that the walk states, and the bits of a
    test read the member of the attribute and the literal of a ground. A stored predicate prints no
    test, because DynamoDB stores no predicate. -/
instance dynPrinter : Printer dynSyn Test where
  ground := Test.ofGround
  ground_exact := by
    intro g as h
    cases g with
    | base k =>
      cases h
      refine ⟨by simp, fun v => ?_⟩
      show (decide (v.member = k.member) && true) = ((groundCodec (.base k)).p v).isSome
      rw [Bool.and_true, base_reads]
    | literal k x =>
      cases h
      refine ⟨by simp, fun v => ?_⟩
      show (([x].any fun y => inL k y v) && true) = _
      rw [lit_reads]; simp
  union := Test.ofUnion
  union_exact := by
    intro gs as h
    match gs, h with
    | .literal k x :: gs, h =>
      simp only [Test.ofUnion, Option.map_eq_some_iff] at h
      obtain ⟨xs, hxs, rfl⟩ := h
      rw [litsOf_some hxs]
      refine ⟨by simp, fun v => ?_⟩
      show (((x :: xs).any fun y => inL k y v) && true) = _
      rw [Bool.and_true, ← List.map_cons, List.any_map]
      simp only [Function.comp_def, lit_reads]
  present := some .exists
  present_exact := by intro a h v; cases h; rfl
  map := some [.type .M]
  map_exact := by
    intro as h
    cases h
    refine ⟨by simp, _, rfl, fun v => ?_⟩
    cases v <;> rfl
  pred := fun _ => some []
  pred_exact := by intro p as h v; cases h; rfl
  onGround := Test.onGround
  onGround_sound := Test.onGround_sound
  onMember := Test.onMember
  onMember_sound := Test.onMember_sound


/-! ## The precondition of a graph term -/

section Pre
variable {N : Nat}

/-- **The precondition of a graph term**: the generic precondition at the printer of DynamoDB. -/
abbrev termPreAt (sys : Fin N → Alg.Scoped.Graph dynSig N) (k : Fin N → List Seg → Option (List Cond)) :
    Alg.Scoped.Graph dynSig N → List Seg → Option (List Cond) :=
  Alg.Scoped.termPreAt (S := dynSyn) sys k

end Pre

/-- **The precondition of a closed clause at the path of the union**: the generic precondition of
    the clause as a rooted codec, at the printer of DynamoDB. -/
def Closed.preconditionOfC (φ : Closed) (π : List Seg) : Option (List Cond) :=
  Alg.Scoped.Rooted.preconditionOf (S := dynSyn) φ.rooted π

/-! ## The exactness law -/

/-- **A row at a path**: the attribute at the path exists, and the row holds on the attribute. -/
abbrev rowAt (P : Attr → Bool) (π : List Seg) (R : Attr) : Bool := Alg.Scoped.rowAt (S := dynSyn) P π R

section Exact
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)

/-- **The stored view of a graph term**, read at the entries `e`. -/
abbrev storedAt (t : Alg.Scoped.Graph dynSig N) : Codec :=
  (viewG sys .dual t).interp (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA)) e

/-- **The precondition of a graph term is exact**: on each item, the precondition holds where the
    stored view of the term admits the attribute at the path, where `k` is exact at each entry. -/
theorem termPreAt_exact (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp
      (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA)) e).f)
    {k : Fin N → List Seg → Option (List Cond)}
    (hk : ∀ j π gs, k j π = some gs →
      ∀ R, gs.all (·.eval R) = rowAt (fun A => ((storedAt α sys e (.leaf j)).p A).isSome) π R) :
    ∀ (t : Alg.Scoped.Graph dynSig N) (π : List Seg) (gs : List Cond),
    termPreAt sys k t π = some gs →
      ∀ R, gs.all (·.eval R) = rowAt (fun A => ((storedAt α sys e t).p A).isSome) π R :=
  Alg.Scoped.termPreAt_exact (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) sys e hfix hk

end Exact

/-! ## The precondition of a closed clause is exact -/

section Root
variable (α : Table)

/-- **The admission at a path of the stored view of a closed clause**: the attribute at the path
    exists, and the stored view of the clause admits the attribute. -/
def Closed.admAt (φ : Closed) : List Seg → Attr → Bool :=
  Alg.Scoped.Rooted.admAt (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) φ.rooted

/-- **The precondition of a closed clause is exact on an item**: the precondition holds where the
    stored view of the clause admits the attribute at the path. An item is a map. -/
theorem Closed.preconditionOfC_exact {φ : Closed} {π : List Seg} {gs : List Cond}
    (h : φ.preconditionOfC π = some gs)
    (R : Attr) (hitem : ∃ keys g, R = .m keys g) : gs.all (·.eval R) = φ.admAt α π R := by
  obtain ⟨keys, g, rfl⟩ := hitem
  exact Alg.Scoped.Rooted.preconditionOf_exact (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) h
    (.m keys g) ⟨_, keys, g, rfl, rfl⟩

end Root

/-! ## Vectors

Each vector reduces in the kernel. A precondition is shown as its conditions, each a path of names
and a test. A key of a clause reads at the path of the union and then the name. -/

/-- The names of a path. A position shows as `#`. -/
private def names (π : List Seg) : List String := π.map fun | .name k => k | .pos _ => "#"

/-- `in` at a path, over string literals. -/
private def inS (π : List String) (ys : List String) (c : Cond) : Bool :=
  names c.path == π && match c.atom with
    | .in .string x xs => x :: xs == ys
    | _ => false

/-- `in` at a path, over numeric literals. -/
private def inN (π : List String) (ys : List WFNumeral) (c : Cond) : Bool :=
  names c.path == π && match c.atom with
    | .in .number x xs => decide (x :: xs = ys)
    | _ => false

/-- `type` at a path. -/
private def typeAt (π : List String) (m : Member) (c : Cond) : Bool :=
  names c.path == π && match c.atom with
    | .type m' => decide (m' = m)
    | _ => false

/-- `exists` at a path. -/
private def existsAt (π : List String) (c : Cond) : Bool :=
  names c.path == π && match c.atom with
    | .exists => true
    | _ => false

/-- Each condition of a precondition against one check each, in order. -/
private def shows (r : Option (List Cond)) (cs : List (Cond → Bool)) : Bool :=
  match r with
  | some gs => gs.length == cs.length && (gs.zip cs).all fun p => p.2 p.1
  | none => false

/-- A closed codec of one entry. -/
private abbrev one (t : Scoped.Term 1 0) : Closed :=
  ⟨1, (fun i => match i with | ⟨0, _⟩ => t), 0⟩

/-- A clause of one key `k`, an open object: entry `1` is the term of the key, entry `2` is the
    open block, and entry `3` is a child of the term of the key. -/
private abbrev cl (t : Scoped.Term 4 1) (u : Scoped.Term 4 3) : Closed := ⟨4, fun i => match i with
  | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"k"} (fun _ => .req 1) (some 2)) :
      Scoped.Term 4 0)
  | ⟨1, _⟩ => t
  | ⟨2, _⟩ => (Scoped.Term.opaq : Scoped.Term 4 2)
  | ⟨3, _⟩ => u, 0⟩

/-- A clause of one key whose term holds no child. -/
private abbrev cl1 (t : Scoped.Term 4 1) : Closed := cl t .never

private abbrev litS {w k : Nat} (s : String) : Scoped.Term w k := Scoped.Term.literal .string s
private abbrev n1 : Scoped.Graph.Term 0 := Scoped.Graph.Term.literal .number (WFNumeral.of "1")
private abbrev n2 : Scoped.Graph.Term 0 := Scoped.Graph.Term.literal .number (WFNumeral.of "2")
/-- `number(1)`: a caller adapter over the literal `N 1`. -/
private abbrev num {w k : Nat} (l : Scoped.Graph.Term 0) : Scoped.Term w k :=
  Scoped.Term.held false l Scoped.Graph.Term.number (.caller 0, false) []
/-- `decimal('1')`: the library text adapter over the literal `N 1`. -/
private abbrev dec {w k : Nat} (l : Scoped.Graph.Term 0) (s : String) : Scoped.Term w k :=
  Scoped.Term.held false l (Scoped.Graph.Term.literal .string s) (.decimalText, false) []
private abbrev m : List Seg := [.name "m"]

-- a string tag
example : shows ((cl1 (litS "A")).preconditionOfC m) [inS ["m", "k"] ["A"]] = true := by decide
-- a string tag of two literals
example : shows ((cl1 (Scoped.Term.union [litS "A", litS "B"])).preconditionOfC m)
    [inS ["m", "k"] ["A", "B"]] = true := by decide
-- a numeric tag: `number(1)` stores `N 1`
example : shows ((cl1 (num n1)).preconditionOfC m) [inN ["m", "k"] [WFNumeral.of "1"]] = true := by
  decide
-- a decimal tag: `decimal('1')` stores `N 1`
example : shows ((cl1 (dec n1 "1")).preconditionOfC m) [inN ["m", "k"] [WFNumeral.of "1"]] = true := by
  decide
-- a union of numeric tags reads through each adapter to one base
example : shows ((cl1 (Scoped.Term.union [num n1, num n2])).preconditionOfC m)
    [inN ["m", "k"] [WFNumeral.of "1", WFNumeral.of "2"]] = true := by decide
-- a presence clause: `opaque` gives `exists`
example : shows ((cl1 Scoped.Term.opaq).preconditionOfC m) [existsAt ["m", "k"]] = true := by decide
-- a base clause: `number` gives `type N`
example : shows ((cl1 Scoped.Term.number).preconditionOfC m) [typeAt ["m", "k"] .N] = true := by decide
-- two keys: a conjunction, in the order of the names
example : shows ((⟨4, fun i => match i with
    | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"t", "k"} (fun x => if x.1 = "k" then
        Scoped.ObjectSlot.req 1 else Scoped.ObjectSlot.req 2) (some 3)) : Scoped.Term 4 0)
    | ⟨1, _⟩ => (litS "A" : Scoped.Term 4 1)
    | ⟨2, _⟩ => (Scoped.Term.number : Scoped.Term 4 2)
    | ⟨3, _⟩ => (Scoped.Term.opaq : Scoped.Term 4 3), 0⟩ : Closed).preconditionOfC m)
    [inS ["m", "k"] ["A"], typeAt ["m", "t"] .N] = true := by
  decide
-- an open object under a key: `type M` and the precondition of its name
example : shows ((cl (Scoped.Term.object (Scoped.Body.mk {"z"} (fun _ => .req 3) (some 2)))
    (litS "Z")).preconditionOfC []) [typeAt ["k"] .M, inS ["k", "z"] ["Z"]] = true := by decide
-- a refinement over an adapter: the stored view keeps the truth, so the inner term decides
example : shows ((cl1 (Scoped.Term.refine (num n1) (.closure fun _ => true) ())).preconditionOfC m)
    [inN ["m", "k"] [WFNumeral.of "1"]] = true := by decide
/-- The clause of no key: an open object. -/
private abbrev emptyCl : Closed := ⟨2, fun i => match i with
  | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk ∅ (fun k => nomatch k.2) (some 1)) :
      Scoped.Term 2 0)
  | ⟨1, _⟩ => (Scoped.Term.opaq : Scoped.Term 2 1), 0⟩

-- the empty clause: the empty conjunction at the root, and a refusal below the root
example : shows (emptyCl.preconditionOfC []) [] = true := by decide
example : (emptyCl.preconditionOfC m).isNone = true := by decide

-- a closed object refuses
example : ((cl (Scoped.Term.object (Scoped.Body.mk {"z"} (fun _ => .req 3) none))
    Scoped.Term.string).preconditionOfC m).isNone = true := by decide
-- a list with a spread refuses
example : ((cl (Scoped.Term.list [] (some 3) []) Scoped.Term.string).preconditionOfC m).isNone =
    true := by decide
-- a refinement that the stored view keeps refuses
example : ((cl1 (Scoped.Term.refine Scoped.Term.string (.closure fun _ => true) ())).preconditionOfC
    m).isNone = true := by decide
-- an optional slot under a key refuses
example : ((cl (Scoped.Term.object (Scoped.Body.mk {"z"} (fun _ => .optional 3) (some 2)))
    Scoped.Term.string).preconditionOfC m).isNone = true := by decide
-- a union of two bases refuses
example : ((cl1 (Scoped.Term.union [litS "A", Scoped.Term.literal .number (WFNumeral.of "1")])).preconditionOfC
    m).isNone = true := by decide
-- an entry on a cycle refuses: the key names the root, and the walk spends the bound
example : ((⟨2, fun i => match i with
    | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"k"} (fun _ => .req 0) (some 1)) :
        Scoped.Term 2 0)
    | ⟨1, _⟩ => (Scoped.Term.opaq : Scoped.Term 2 1), 0⟩ : Closed).preconditionOfC m).isNone =
    true := by decide
-- a clause whose root entry is no object refuses
example : ((one Scoped.Term.string).preconditionOfC m).isNone = true := by decide

end Calculus
