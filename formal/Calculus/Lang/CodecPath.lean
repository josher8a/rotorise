import Calculus.Lang.Term

/-!
# A path into a store, and the composition of a path law

A path is a list of segments: a name into a map, or a position into a list. `putPath` is the
write of the store at a path. `path_law` composes the law of a write at a path from one law per
segment (`StepLaw`), for any frames. Each form of the codec proves its step laws.
-/

namespace Calculus.Alg

/-- A segment of a path: a name into a map, or a position into a list. -/
inductive Seg where
  | name (k : String)
  | pos (i : Nat)
  deriving DecidableEq

/-! ## The composition: a path law from one law per segment -/

section Compose
variable {F C V : Type} (sem : F → C) (rd : C → V → Prop) (child : Seg → F → Option (List F))
  (getS : Seg → V → Option V) (putS : Seg → V → V → Option V)

/-- The frontier along a path, for any frames. -/
def atG : List Seg → List F → Option (List F)
  | [], fs => some fs
  | s :: π, fs => (traverse (child s) fs).bind fun gss => atG π gss.flatten

/-- **The composition of paths.** The frontier along `p ++ q` is the frontier along `q` from the
    frontier along `p`. A refusal on `p` is a refusal on `p ++ q`. -/
theorem atG_append : ∀ (p q : List Seg) (fs : List F),
    atG child (p ++ q) fs = (atG child p fs).bind (atG child q)
  | [], _, _ => rfl
  | s :: p, q, fs => by
      simp only [List.cons_append, atG]
      cases traverse (child s) fs <;> simp [atG_append p q]

/-- **The frontier of two lists of frames.** The frontier of `fs ++ gs` is the frontier of `fs`,
    then the frontier of `gs`. A refusal on one list is a refusal on both. -/
theorem atG_frames_append : ∀ (π : List Seg) (fs gs : List F),
    atG child π (fs ++ gs) = (atG child π fs).bind fun a => (atG child π gs).map (a ++ ·)
  | [], _, _ => rfl
  | s :: π, fs, gs => by
      simp only [atG, traverse_append]
      cases traverse (child s) fs <;> cases traverse (child s) gs <;>
        simp [List.flatten_append, atG_frames_append π]

/-- The write at a path, for any store. -/
def putG : List Seg → V → V → Option V
  | [], x, _ => some x
  | [s], x, a => putS s x a
  | s :: π, x, a => (getS s a).bind fun b => (putG π x b).bind fun b' => putS s b' a

/-- **The law of one frame at one segment.** Where the frame reads an attribute, the store refuses
    the segment there, or one child is responsible: the child reads the entry, and a value that
    the child reads keeps the attribute readable when the store puts the value at the segment. -/
def StepLaw (f : F) (s : Seg) : Prop :=
  ∀ gs, child s f = some gs → ∀ A, rd (sem f) A →
    (getS s A = none ∧ ∀ B, putS s B A = none) ∨
    ∃ g ∈ gs, (∀ B, getS s A = some B → rd (sem g) B) ∧
      ∀ B A', putS s B A = some A' → rd (sem g) B → rd (sem f) A'

/-- A frame of a frontier has its children in the next frontier. -/
theorem mem_flatten_of_traverse {s : Seg} {fs : List F} {gss : List (List F)}
    (h : traverse (child s) fs = some gss) :
    ∀ f ∈ fs, ∃ gs, child s f = some gs ∧ ∀ g ∈ gs, g ∈ gss.flatten := fun _ hf =>
  let ⟨gs, hgs, hc⟩ := (traverse_eq_some.mp h).mem_left hf
  ⟨gs, hc, fun _ hg => List.mem_flatten.mpr ⟨gs, hgs, hg⟩⟩

/-- A frame of the next frontier is a child of a frame of the frontier. -/
theorem child_of_mem_flatten {s : Seg} {fs : List F} {gss : List (List F)}
    (h : traverse (child s) fs = some gss) :
    ∀ g ∈ gss.flatten, ∃ f ∈ fs, ∃ gs, child s f = some gs ∧ g ∈ gs := fun _ hg =>
  let ⟨gs, hgs, hg'⟩ := List.mem_flatten.mp hg
  let ⟨f, hf, hc⟩ := (traverse_eq_some.mp h).flip.mem_left hgs
  ⟨f, hf, gs, hc, hg'⟩

/-- **The strong law along a path.** The frames that satisfy `P` keep their law at each segment,
    and their children satisfy `P`. Then an attribute that a frame of `P` reads stays readable
    after the store puts, at the path, a value that every frame of the frontier reads. -/
theorem path_law (P : F → Prop) (hstep : ∀ f s, P f → StepLaw sem rd child getS putS f s)
    (hP : ∀ f s gs, P f → child s f = some gs → ∀ g ∈ gs, P g) :
    ∀ (π : List Seg) (fs res : List F), atG child π fs = some res → (∀ f ∈ fs, P f) →
      ∀ f ∈ fs, ∀ A a A', rd (sem f) A → (∀ g ∈ res, rd (sem g) a) →
        putG getS putS π a A = some A' → rd (sem f) A'
  | [], fs, res, h, _, f, hf, A, a, A', _, ha, hput => by
      simp only [atG, Option.some.injEq] at h
      simp only [putG, Option.some.injEq] at hput
      subst h hput; exact ha f hf
  | [s], fs, res, h, hfs, f, hf, A, a, A', hA, ha, hput => by
      simp only [atG, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨gss, hm, rfl⟩ := h
      obtain ⟨gs, hgs, hsub⟩ := mem_flatten_of_traverse child hm f hf
      simp only [putG] at hput
      rcases hstep f s (hfs f hf) gs hgs A hA with ⟨-, hno⟩ | ⟨g, hg, -, hp⟩
      · rw [hno] at hput; exact nomatch hput
      · exact hp a A' hput (ha g (hsub g hg))
  | s :: s' :: π, fs, res, h, hfs, f, hf, A, a, A', hA, ha, hput => by
      simp only [atG, Option.bind_eq_some_iff] at h
      obtain ⟨gss, hm, hrest⟩ := h
      obtain ⟨gs, hgs, hsub⟩ := mem_flatten_of_traverse child hm f hf
      simp only [putG, Option.bind_eq_some_iff] at hput
      obtain ⟨B, hB, B', hB', hA'⟩ := hput
      rcases hstep f s (hfs f hf) gs hgs A hA with ⟨hn, -⟩ | ⟨g, hg, hget, hp⟩
      · rw [hn] at hB; exact nomatch hB
      · have hgss : ∀ g ∈ gss.flatten, P g := fun g hg' => by
          obtain ⟨f', hf', gs', hc, hg''⟩ := child_of_mem_flatten child hm g hg'
          exact hP f' s gs' (hfs f' hf') hc g hg''
        have ih := path_law P hstep hP (s' :: π) gss.flatten res
          (by simp only [atG, Option.bind_eq_some_iff]; exact hrest) hgss g (hsub g hg) B a B'
          (hget B hB) ha (by simpa only [putG, Option.bind_eq_some_iff] using hB')
        exact hp B' A' hA' ih

end Compose

section Defs
variable (S : Syn) [Sem S]
/-- The member of the container that a segment enters. -/
def Seg.member : Seg → Option S.M
  | .name _ => (Mean.map (B := S.sig)).map (·.μ)
  | .pos _ => (Mean.list (B := S.sig)).map (·.μ)

end Defs

variable {S : Syn} [Sem S]
/-! ## The store side of a path -/

/-- **The write of the store at one name**: the name holds the value, and every other name keeps
    its value. -/
def _root_.Calculus.MapOf.put {V : Type} (m : MapOf V) (k : String) (x : V) : MapOf V :=
  MapOf.ofFun (insert k m.keys) fun j => if j = k then some x else m.at j

/-- A lookup after a write at one name. -/
theorem _root_.Calculus.MapOf.put_at {V : Type} (m : MapOf V) (k : String) (x : V) (j : String) :
    (m.put k x).at j = if j = k then some x else m.at j := by
  unfold MapOf.put
  refine MapOf.at_ofFun (fun j hj => ?_) j
  have hk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
  have hm : j ∉ m.keys := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
  rw [if_neg hk, MapOf.at_none hm]

/-- The value at a segment, where the attribute is the container and holds the entry. -/
def getSeg : Seg → S.V → Option S.V
  | .name k, a =>
      match Mean.map (B := S.sig) with
      | some F => (F.p.out a).bind (·.at k)
      | none => none
  | .pos i, a =>
      match Mean.list (B := S.sig) with
      | some L => (L.p.out a).bind (·[i]?)
      | none => none

/-- **The value at a path**, read one segment after another with the segment read `getSeg`. -/
def readPath : List Seg → S.V → Option S.V
  | [], a => some a
  | s :: π, a => (getSeg (S := S) s a).bind (readPath π)

/-- A path read of a concatenation reads the second path after the first path. -/
theorem readPath_append_all : ∀ (pre π : List Seg) (R : S.V),
    readPath (S := S) (pre ++ π) R = (readPath pre R).bind (readPath π)
  | [], π, R => rfl
  | s :: pre, π, R => by
      simp only [List.cons_append, readPath]
      cases getSeg (S := S) s R <;> simp [readPath_append_all]

/-- Two segments are one segment. -/
def segEq : Seg → Seg → Bool
  | .name a, .name b => a == b
  | .pos i, .pos j => i == j
  | _, _ => false

/-- The rest of a path after a prefix, where the prefix is a prefix of the path. -/
def segsAfter : List Seg → List Seg → Option (List Seg)
  | [], π => some π
  | s :: pre, s' :: π => bif segEq s s' then segsAfter pre π else none
  | _ :: _, [] => none

/-- Two segments that `segEq` relates are one segment. -/
theorem segEq_eq : ∀ {s s' : Seg}, segEq s s' = true → s = s'
  | .name a, .name b, h => by simp only [segEq, beq_iff_eq] at h; rw [h]
  | .pos i, .pos j, h => by simp only [segEq, beq_iff_eq] at h; rw [h]
  | .name _, .pos _, h | .pos _, .name _, h => nomatch h

/-- A path is its prefix and the rest that `segsAfter` gives. -/
theorem segsAfter_eq : ∀ {pre p π : List Seg}, segsAfter pre p = some π → p = pre ++ π
  | [], p, π, h => by simp only [segsAfter, Option.some.injEq] at h; subst h; rfl
  | s :: pre, s' :: p, π, h => by
      simp only [segsAfter] at h
      cases hs : segEq s s' with
      | false => rw [hs] at h; exact nomatch h
      | true =>
        rw [hs] at h
        rw [segEq_eq hs, segsAfter_eq h]; rfl
  | _ :: _, [], _, h => nomatch h

/-- **The atoms of a condition language** over a signature, with the evaluation of an atom on one
    value. -/
class Atoms (S : Syn) [Sem S] (A : Type) where
  /-- The evaluation of an atom on one value. -/
  eval : A → S.V → Bool

/-- **A condition**: an atom at a path into a value. -/
structure Cnd (A : Type) where
  path : List Seg
  atom : A
  deriving DecidableEq

/-- **A condition on a value**: the value at the path exists, and the atom holds on it. -/
def Cnd.eval (S : Syn) [Sem S] {A : Type} [Atoms S A] (c : Cnd A) (R : S.V) : Bool :=
  match readPath (S := S) c.path R with
  | some v => Atoms.eval (S := S) c.atom v
  | none => false

/-- **The write of the store at a segment.** A name of a map takes the value. A position inside a
    list takes the value, and a position past the end appends the value. The store refuses every
    other attribute. -/
def putSeg : Seg → S.V → S.V → Option S.V
  | .name k, x, a =>
      match Mean.map (B := S.sig) with
      | some F => (F.p.out a).map fun m => F.p.into (m.put k x)
      | none => none
  | .pos i, x, a =>
      match Mean.list (B := S.sig) with
      | some L => (L.p.out a).map fun xs =>
          L.p.into (if i < xs.length then xs.set i x else xs ++ [x])
      | none => none

/-- **The write of the store at a path.** Every segment before the last must hold an entry. -/
def putPath : List Seg → S.V → S.V → Option S.V := putG getSeg putSeg

end Calculus.Alg
