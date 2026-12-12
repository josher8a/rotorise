import Calculus.Bridge.Kinds
import Calculus.Bridge.Verdicts
import Calculus.Dynamo.Analysis.ScopePath
import Calculus.Dynamo.Analysis.ScopePrecondition
import Calculus.Dynamo.Analysis.ScopeGuard

/-!
# The readings of a path row over a closed codec

A path row over a closed codec states the decision of `at` on the host, and the frontier of the
graph at the path. `pathReadC` compares the two: the host gives a `HostAtC`, and the graph gives
the frontier by `Rooted.at`, or after a clause by `narrowC` and the frontier of the rest of the
path. `PathRowsC` and `NarrowRowsC` state the rows. `PreRowsC` states the certificate of the guard of a selection at a union, and `SplitRowsC` states the certificate where the selection splits an option.

**A narrowed place is one codec.** A clause keeps options of one union, and a write at the place
replaces the value, so the kept options are one codec: their union. `pathKindC` reads the frames
of a place as one codec, and never answers two declarations there (`pathKindC_place_ne_ambiguous`).
Below the place, a segment splits the union into its options, so the rest of a path reads the
frontier of the kept options.

**What a row says.** A refusal is no frontier. No
codec is a frontier whose frames each have the head `never`. Some options is a frontier with a
`never` head and another head. One codec is a frontier with no `never` head whose frames are one
frame, and two declarations hold two frames (`two_frames_of_ambiguousC`).

**What `frameSameC` reads.** Two frames are one frame where their terms have one datum at each
position, and each pair of entries that the two terms reach together has bodies of one datum, with
the pair assumed while the bodies are compared. So a frame is one frame with its copy in an option
rooted apart. An entry is one datum with itself, so two paths to one entry give one frame. A function
and a fill value are not read: two refinements by two closures are one frame
(`pathKindC_reads_no_closure`). Equal frames have one meaning (`pathReadC_resolved_sem`), so a
resolved row certifies the meaning of the host's decision.
-/

namespace Calculus

open Alg (Seg)
open Alg.Scoped (GFrame Rooted narrowC)

/-- **Two operations of one datum**: one constructor, one primitive, one data predicate, one
    adapter word, one set of names with slots of one presence, and one arity. A closure, a reader
    and a fill value are not read. -/
def opSame : Alg.Scoped.TOp dynSig → Alg.Scoped.TOp dynSig → Bool
  | .prim a, .prim b => groundEq a b
  | .opaq, .opaq | .never, .never | .set, .set => true
  | .list a s b, .list a' s' b' => decide (a = a') && decide (s = s') && decide (b = b')
  | .refine p _, .refine q _ => predSame p q
  | .held false k ks, .held false l ls => decide (k :: ks = l :: ls)
  | .legacy _, .legacy _ => true
  | .obj fs md w, .obj gs md' w' =>
      decide (∀ k : {k // k ∈ fs}, ∃ h : k.1 ∈ gs, slotSame (md k) (md' ⟨k.1, h⟩) = true) &&
        decide (∀ k : {k // k ∈ gs}, k.1 ∈ fs) && decide (w = w')
  | .union m, .union m' => decide (m = m')
  | _, _ => false
where
  /-- Two slot presences of one datum. A fill value is not read. -/
  slotSame : Alg.Scoped.SlotMode dynSig → Alg.Scoped.SlotMode dynSig → Bool
    | .req, .req | .opt, .opt | .fill _, .fill _ => true
    | _, _ => false

/-- **Two graph terms of one datum**: one operation with children of one datum, position by
    position, where `k` answers two entries. -/
def sameDataC (k : Nat → Nat → Bool) {N N' : Nat} :
    Alg.Scoped.Graph dynSig N → Alg.Scoped.Graph dynSig N' → Bool
  | .leaf i, .leaf j => k i.val j.val
  | .node o a, .node o' a' =>
      opSame o o' && decide ((Alg.Scoped.TOp.pos o).length = (Alg.Scoped.TOp.pos o').length) &&
        ((Alg.Scoped.TOp.pos o).zip ((Alg.Scoped.TOp.pos o').map a')).all fun q =>
          sameDataC k (a q.1) q.2
  | _, _ => false

/-- **Two graph terms of one datum at each depth**, over two systems: two entries are one where
    the pair is assumed, or where their bodies are of one datum with the pair assumed. The bound
    counts the pairs of entries. -/
def sameUpTo {N N' : Nat} (sL : Fin N → Alg.Scoped.Graph dynSig N)
    (sR : Fin N' → Alg.Scoped.Graph dynSig N') :
    Nat → List (Nat × Nat) → Alg.Scoped.Graph dynSig N → Alg.Scoped.Graph dynSig N' → Bool
  | 0, _, _, _ => false
  | n + 1, A, t, u => sameDataC (fun i j => A.contains (i, j) ||
      if hi : i < N then if hj : j < N' then sameUpTo sL sR n ((i, j) :: A) (sL ⟨i, hi⟩) (sR ⟨j, hj⟩)
        else false else false) t u

/-- **Two frames that are one frame**: their terms are of one datum, and so is each pair of
    entries that the two terms reach together. Two options rooted apart hold one frame where the
    frame reads one datum at each depth. -/
def frameSameC (f g : GFrame dynSig) : Bool :=
  sameUpTo f.d.graph g.d.graph (f.N * g.N + 1) [] f.t g.t

/-- **One step of the head**: an entry reads its body, and any other term is its own head. -/
def pathHeadStep {N : Nat} (k : Fin N → Alg.Scoped.Graph dynSig N) :
    Alg.Scoped.Graph dynSig N → Alg.Scoped.Graph dynSig N
  | .leaf j => k j
  | t => t

/-- **The head of a frame**: an entry reads its body. -/
def pathHeadC (f : GFrame dynSig) (n : Nat) (t : Alg.Scoped.Graph dynSig f.N) :
    Alg.Scoped.Graph dynSig f.N :=
  Alg.Scoped.unfolding f.d.graph id pathHeadStep n t

/-- **The head of a frame reads an entry only at the frame.** -/
theorem pathHeadStep_local {N : Nat} (k k' : Fin N → Alg.Scoped.Graph dynSig N) :
    ∀ t : Alg.Scoped.Graph dynSig N,
      (∀ j, t.ulv (Alg.Scoped.TSig dynSig) j = true → k j = k' j) →
        pathHeadStep k t = pathHeadStep k' t
  | .leaf j, h => h j (by simp [Alg.Flat.ulv])
  | .node _ _, _ => rfl

/-- **The bound of a head is adequate.** A higher bound gives the head that the first bound gives. -/
theorem pathHeadC_adequate (f : GFrame dynSig) (t : Alg.Scoped.Graph dynSig f.N) (m : Nat)
    (hm : f.N + 1 ≤ m) : pathHeadC f m t = pathHeadC f (f.N + 1) t :=
  Alg.Scoped.unfolding_adequate f.d.graph id pathHeadStep
    (fun _ k k' h => pathHeadStep_local k k' _ h) (Alg.SSys.order f.d).1 t m hm

/-- **A frame whose head is `never`**: an option that admits no value at the path. -/
def frameNeverC (f : GFrame dynSig) : Bool :=
  match pathHeadC f (f.N + 2) f.t with
  | .node .never _ => true
  | _ => false

/-- **The decision of `at` at a path, over a closed codec**, as the host states it. -/
inductive HostAtC where
  /-- The walk refuses the path. -/
  | refused
  /-- No codec stands at the path. -/
  | vacant
  /-- Some options admit no value at the path, and some do. -/
  | someVariants
  /-- The options declare the path differently. -/
  | ambiguous
  /-- One codec stands at the path: the frontier. -/
  | resolved (f : GFrame dynSig) (fs : List (GFrame dynSig))

/-- The decision that the host states. -/
def HostAtC.kind : HostAtC → PathKind
  | .refused => .refused
  | .vacant => .vacant
  | .someVariants => .someVariants
  | .ambiguous => .ambiguous
  | .resolved _ _ => .resolved

/-- **The decision that a frontier of graph frames names.** The frames are one codec where they
    are the kept options of a `place`, whose union is one codec, or where each frame is the first. -/
def pathKindC (place : Bool) : Option (List (GFrame dynSig)) → PathKind
  | none => .refused
  | some [] => .vacant
  | some (f :: gs) =>
      kindOf ((f :: gs).any frameNeverC) ((f :: gs).all frameNeverC)
        (place || gs.all (frameSameC f))

/-- **What a row reads**: the decision of the frontier by `kind`, and the frontier where one codec
    stands. -/
def pathReadC (kind : Option (List (GFrame dynSig)) → PathKind) (r : Option (List (GFrame dynSig))) :
    HostAtC → Bool × Option (List (GFrame dynSig))
  | .resolved _ _ => (decide (kind r = .resolved), r)
  | h => (decide (kind r = h.kind), none)

/-- **What the host states that a row reads.** -/
def HostAtC.claim : HostAtC → Bool × Option (List (GFrame dynSig))
  | .resolved f fs => (true, some (f :: fs))
  | _ => (true, none)

/-- **A step to a child of a graph term**, as the walk of a path takes it: the slot of a name, the
    term of a position, or an option of a union. -/
inductive Sel where
  /-- The slot of a name: the declared slot, the open block, or the bottom. -/
  | name (k : String)
  /-- The term of a position of a list shape. -/
  | pos (i : Nat)
  /-- An option of a union. -/
  | opt (i : Nat)

/-- **The child that a step selects**, by the functions that the walk reads: `slotAtG` at a name,
    `listChildG` at a position. A step that the term does not offer gives the term. -/
def selG {N : Nat} : Alg.Scoped.Graph dynSig N → Sel → Alg.Scoped.Graph dynSig N
  | .node (.obj _ md _) a, .name k => (Alg.Scoped.slotAtG (md := md) a k).2
  | t@(.node (.list _ _ _) a), .pos i =>
      (Alg.Scoped.listChildG Alg.Scoped.Graph.never (Alg.Scoped.listParts a).1
        (Alg.Scoped.listParts a).2.1 (Alg.Scoped.listParts a).2.2 i).getD t
  | t@(.node (.union m) a), .opt i => if h : i < m then a ⟨i, h⟩ else t
  | t, _ => t

/-- The child at each step of a list of steps. -/
def selPath {N : Nat} (t : Alg.Scoped.Graph dynSig N) : List Sel → Alg.Scoped.Graph dynSig N
  | [] => t
  | s :: ss => selPath (selG t s) ss

/-- **A frame of a closed codec, at a position of its print**: the body of the entry `j`, then the
    steps. An entry past the count gives the bottom. -/
def Closed.frameAt (c : Closed) (j : Nat) (path : List Sel) : GFrame dynSig :=
  if h : j < c.N then ⟨c.N, c.scope, selPath (c.scope.graph ⟨j, h⟩) path⟩
  else ⟨c.N, c.scope, Alg.Scoped.Graph.never⟩

/-- **The rows of the paths into a closed codec**: `Rooted.at` at each path reads what the host
    states. -/
abbrev PathRowsC (root : Closed) (rows : List (List Seg × HostAtC)) : Prop :=
  rows.map (fun r => pathReadC (pathKindC false) (Alg.Scoped.Rooted.at (S := dynSyn) root.rooted r.1) r.2) =
    rows.map (·.2.claim)

/-- **The rows of the clauses at a union of closed options**: for each clause, `narrowC` at the host
    orientation, then the frontier of the rest of each path reads what the host states. The host
    orientation reads the values: the host keeps each option that writes a value of the clause, so
    the rows contain `∃_π` of `Alg/Select.lean` (`narrowC_of_narrowV`). The place reads the kept
    options as one codec: a row of no segment reads a place. -/
abbrev NarrowRowsC (os : List Closed) (rows : List (Closed × List (List Seg × HostAtC))) : Prop :=
  rows.map (fun c => c.2.map fun r =>
      pathReadC (pathKindC r.1.isEmpty) (Alg.atG (GFrame.child (S := dynSyn)) r.1
        ((narrowC (S := dynSyn) .host c.1.rooted (os.map Closed.rooted)).map Rooted.frame)) r.2) =
    rows.map (·.2.map (·.2.claim))

/-- **The rows of the guard of a selection at a union of closed options**: the guard that the host
    states at the path of the union meets the certificate `Closed.certC` over the options that
    `keep` keeps. A narrowing keeps by `Closed.narrowKeepsC` (`∃_π`), and a drop keeps the
    complement. An extraction keeps by `Closed.belowAt` at the host (`∀_π`), and an exclusion keeps
    the complement. A refusal of the host (`none`) claims no guard, and the row checks nothing. -/
abbrev PreRowsC (os : List Closed) (keep : Closed → Bool) (rows : List (List Seg × Option (List Pre))) :
    Prop :=
  (rows.all fun r => match r.2 with
    | some gs => Closed.certC os keep r.1 gs
    | none => true) = true

/-- **The rows of the guard of a selection that splits an option**: the guard that the host states
    at the path of the union meets the certificate `Closed.certSplitC`. An extraction keeps the
    options by `Closed.narrowKeepsC` (`∃_π`), and the guard holds the precondition of the pattern
    (`neg` false). An exclusion keeps the complement of `Closed.belowAt` at the host (`¬∀_π`), and the
    guard holds the negation of that precondition (`neg` true). -/
abbrev SplitRowsC (os : List Closed) (keep : Closed → Bool) (φ : Closed) (neg : Bool)
    (rows : List (List Seg × Option (List Pre))) : Prop :=
  (rows.all fun r => match r.2 with
    | some gs => Closed.certSplitC os keep φ neg r.1 gs
    | none => true) = true

/-- **One codec is its frontier**: the frames of the graph are one frame, and they are the
    recorded frames, one for one. -/
theorem pathReadC_resolved (kind : Option (List (GFrame dynSig)) → PathKind)
    (r : Option (List (GFrame dynSig))) (f : GFrame dynSig) (fs : List (GFrame dynSig)) :
    pathReadC kind r (.resolved f fs) = (HostAtC.resolved f fs).claim ↔
      kind r = .resolved ∧ r = some (f :: fs) :=
  ⟨fun he => ⟨of_decide_eq_true (congrArg Prod.fst he), congrArg Prod.snd he⟩,
    fun ⟨hk, hr⟩ => by rw [pathReadC, decide_eq_true hk, hr]; rfl⟩

/-- **A resolved row certifies meaning**: each frame of the frontier denotes what the recorded
    frame denotes, at every table. -/
theorem pathReadC_resolved_sem {kind : Option (List (GFrame dynSig)) → PathKind}
    {r : Option (List (GFrame dynSig))} {f : GFrame dynSig}
    {fs : List (GFrame dynSig)} (h : pathReadC kind r (.resolved f fs) = (HostAtC.resolved f fs).claim)
    (τ : (s : Bool) → Alg.TableAt dynSig s) :
    (r.getD []).map (GFrame.sem (S := dynSyn) τ) = (f :: fs).map (GFrame.sem (S := dynSyn) τ) := by
  rw [((pathReadC_resolved kind r f fs).mp h).2]; rfl

/-! ## One frame is one frame -/

/-- **A primitive is one primitive with itself.** -/
theorem groundEq_refl : ∀ g : Ground, groundEq g g = true
  | .base _ => decide_eq_true rfl
  | .literal _ _ => by rw [groundEq, dif_pos rfl]; exact decide_eq_true rfl

/-- **A predicate is one datum with itself.** -/
theorem predSame_refl : ∀ p : Pred, predSame p p = true
  | .closure _ => rfl

/-- **A slot presence is one presence with itself.** -/
theorem slotSame_refl : ∀ m : Alg.Scoped.SlotMode dynSig, opSame.slotSame m m = true
  | .req | .opt | .fill _ => rfl

/-- **An operation is one datum with itself.** -/
theorem opSame_refl : ∀ o : Alg.Scoped.TOp dynSig, opSame o o = true
  | .prim g => groundEq_refl g
  | .opaq | .never | .set | .legacy _ => rfl
  | .list _ _ _ => by simp [opSame]
  | .refine p _ => predSame_refl p
  | .held false _ _ => decide_eq_true rfl
  | .held true k₀ _ => nomatch k₀.1
  | .obj fs md w => by
      simp only [opSame, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun k => ⟨k.2, slotSame_refl (md k)⟩, fun k => k.2⟩, trivial⟩
  | .union _ => decide_eq_true rfl

/-- **Each pair of a list with its image holds**, where each element holds with its image. -/
theorem all_zip_map_self {α β : Type} (P : α → β → Bool) (a : α → β) :
    ∀ l : List α, (∀ q ∈ l, P q (a q) = true) → (l.zip (l.map a)).all (fun q => P q.1 q.2) = true
  | [], _ => rfl
  | q :: l, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨h q List.mem_cons_self, all_zip_map_self P a l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **A graph term is one datum with itself**, where the answer at two entries holds at each entry
    and itself. -/
theorem sameDataC_refl {k : Nat → Nat → Bool} {N : Nat} (hk : ∀ i : Fin N, k i.val i.val = true) :
    ∀ t : Alg.Scoped.Graph dynSig N, sameDataC k t t = true
  | .leaf i => hk i
  | .node o a => by
      simp only [sameDataC, decide_true, Bool.and_eq_true]
      exact ⟨⟨opSame_refl o, trivial⟩,
        all_zip_map_self (fun q u => sameDataC k (a q) u) a _ fun q _ => sameDataC_refl hk (a q)⟩

/-- The entries of a count that a list of pairs does not hold on the diagonal. -/
def openDiag (N : Nat) (A : List (Nat × Nat)) : Nat :=
  (List.range N).countP fun i => !A.contains (i, i)

/-- **A count under a stronger test is smaller**, where the list holds an element that the weaker
    test keeps and the stronger test drops. -/
theorem countP_lt {p p' : Nat → Bool} (hle : ∀ x, p' x = true → p x = true) {i : Nat}
    (hi : p i = true) (hi' : p' i = false) :
    ∀ l : List Nat, i ∈ l → l.countP p' < l.countP p
  | [], h => nomatch h
  | x :: l, h => by
      simp only [List.countP_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · rw [hi, hi']
        have := List.countP_mono_left (l := l) fun y _ hy => hle y hy
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have ih := countP_lt hle hi hi' l hm
        cases hx' : p' x
        · cases hx : p x <;> simp <;> omega
        · rw [hle x hx']; simp; omega

/-- **One more pair on the diagonal leaves fewer entries open.** -/
theorem openDiag_cons {N i : Nat} {A : List (Nat × Nat)} (hi : i < N)
    (hA : A.contains (i, i) = false) : openDiag N ((i, i) :: A) < openDiag N A := by
  unfold openDiag
  refine countP_lt (i := i) (fun x hx => ?_) (by rw [hA]; rfl) (by simp) _ (List.mem_range.mpr hi)
  simp only [Bool.not_eq_true', List.contains_cons, Bool.or_eq_false_iff] at hx ⊢
  exact hx.2

/-- **Each entry is one entry with itself at each depth**, where the fuel exceeds the entries that
    the assumed pairs leave open. -/
theorem sameUpTo_refl {N : Nat} (s : Fin N → Alg.Scoped.Graph dynSig N) :
    ∀ (n : Nat) (A : List (Nat × Nat)), openDiag N A < n →
      ∀ t : Alg.Scoped.Graph dynSig N, sameUpTo s s n A t t = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, A, h, t => by
      unfold sameUpTo
      refine sameDataC_refl (fun i => ?_) t
      cases hA : A.contains (i.val, i.val)
      · simp only [Bool.false_or, dif_pos i.isLt]
        exact sameUpTo_refl s n _ (Nat.lt_of_lt_of_le (openDiag_cons i.isLt hA) (Nat.lt_succ_iff.mp h)) _
      · rfl

/-- **A frame is one frame with itself.** -/
theorem frameSameC_refl (f : GFrame dynSig) : frameSameC f f = true :=
  sameUpTo_refl _ _ _ (Nat.lt_succ_of_le (Nat.le_trans (List.countP_le_length ..)
    (by rw [List.length_range]; exact Nat.le_mul_self _))) _

/-- **Two frames that `frameSameC` separates are two frames.** -/
theorem ne_of_frameSameC {f g : GFrame dynSig} (h : frameSameC f g = false) : f ≠ g := by
  rintro rfl
  rw [frameSameC_refl] at h
  exact Bool.noConfusion h

/-- **A frame reads `never` exactly where its head is `never`.** -/
theorem frameNeverC_iff (f : GFrame dynSig) :
    frameNeverC f = true ↔ ∃ a, pathHeadC f (f.N + 2) f.t = .node .never a := by
  unfold frameNeverC
  split <;> simp_all

/-- **A frame that is not the first frame**, where some frame is not one frame with the first. -/
theorem exists_ne_of_all_frameSameC {f : GFrame dynSig} :
    ∀ {gs : List (GFrame dynSig)}, gs.all (frameSameC f) = false → ∃ g ∈ gs, g ≠ f
  | [], h => Bool.noConfusion h
  | g :: gs, h => by
      cases hg : frameSameC f g
      · exact ⟨g, List.mem_cons_self, fun he => ne_of_frameSameC hg he.symm⟩
      · rw [List.all_cons, hg, Bool.true_and] at h
        obtain ⟨g', hm, hne⟩ := exists_ne_of_all_frameSameC h
        exact ⟨g', List.mem_cons_of_mem _ hm, hne⟩

/-- **Two declarations hold two frames.** -/
theorem two_frames_of_ambiguousC {r : Option (List (GFrame dynSig))}
    (h : pathKindC false r = .ambiguous) : ∃ f gs, r = some (f :: gs) ∧ ∃ g ∈ gs, g ≠ f := by
  rcases r with _ | _ | ⟨f, gs⟩
  · exact PathKind.noConfusion h
  · exact PathKind.noConfusion h
  · refine ⟨f, gs, rfl, exists_ne_of_all_frameSameC ?_⟩
    revert h
    simp only [pathKindC, Bool.false_or]
    generalize (f :: gs).any frameNeverC = a
    generalize (f :: gs).all frameNeverC = b
    generalize gs.all (frameSameC f) = c
    intro h
    rcases a <;> rcases b <;> rcases c <;> first | rfl | exact PathKind.noConfusion h

/-- **Frames that are one codec answer no two declarations.** -/
theorem kindOf_one_ne_ambiguous : ∀ a b : Bool, kindOf a b true ≠ .ambiguous := by decide

/-- **A narrowed place answers no two declarations**: the kept options are one codec. -/
theorem pathKindC_place_ne_ambiguous (r : Option (List (GFrame dynSig))) :
    pathKindC true r ≠ .ambiguous :=
  Option.casesOn (motive := fun r => pathKindC true r ≠ .ambiguous) r PathKind.noConfusion
    fun fs => List.casesOn (motive := fun fs => pathKindC true (some fs) ≠ .ambiguous) fs
      PathKind.noConfusion fun f gs =>
        kindOf_one_ne_ambiguous ((f :: gs).any frameNeverC) ((f :: gs).all frameNeverC)

/-- **A decision of no codec reads its decision alone.** -/
theorem pathReadC_decided (kind : Option (List (GFrame dynSig)) → PathKind)
    (r : Option (List (GFrame dynSig))) (h : HostAtC)
    (hr : h.kind ≠ .resolved) : pathReadC kind r h = h.claim ↔ kind r = h.kind := by
  rcases h with _ | _ | _ | _ | ⟨f, fs⟩
  all_goals first
    | exact absurd rfl hr
    | exact ⟨fun he => of_decide_eq_true (congrArg Prod.fst he),
        fun hk => congrArg (·, none) (decide_eq_true hk)⟩

/-- A refinement of `string` by a closure, as a frame of no entry. -/
private def refineFrame (q : Attr → Bool) : GFrame dynSig :=
  ⟨0, fun i => i.elim0, .node (.refine (.closure q) ()) fun _ => .node (.prim (.base .string)) Empty.elim⟩

/-- **No closure is read**: two refinements of `string` by two closures are one codec to the
    decision, and the one admits a string that the other refuses. -/
theorem pathKindC_reads_no_closure (α : Table) :
    ∃ f g : GFrame dynSig, pathKindC false (some [f, g]) = .resolved ∧
      (GFrame.sem (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) f).T (.str "") ∧
      ¬ (GFrame.sem (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) g).T (.str "") := by
  refine ⟨refineFrame fun _ => true, refineFrame fun _ => false, rfl, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact fun h => Bool.false_ne_true h.2

/-! ## Vectors -/

private abbrev itemM : Closed := ⟨6, fun i => match i with
  | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"m"} (fun _ => .req 1) none) : Scoped.Term 6 0)
  | ⟨1, _⟩ => (Scoped.Term.union [
      Scoped.Term.object (Scoped.Body.mk {"tag", "only"} (fun k => if k.1 = "tag" then
        Scoped.ObjectSlot.req 2 else Scoped.ObjectSlot.req 3) none),
      Scoped.Term.object (Scoped.Body.mk {"tag", "shared"} (fun k => if k.1 = "tag" then
        Scoped.ObjectSlot.req 4 else Scoped.ObjectSlot.req 5) none)] : Scoped.Term 6 1)
  | ⟨2, _⟩ => (Scoped.Term.literal .string "A" : Scoped.Term 6 2)
  | ⟨3, _⟩ => (Scoped.Term.number : Scoped.Term 6 3)
  | ⟨4, _⟩ => (Scoped.Term.literal .string "B" : Scoped.Term 6 4)
  | ⟨5, _⟩ => (Scoped.Term.string : Scoped.Term 6 5), 0⟩

-- `m.only` is declared by one option, `m.zz` by none, and the store refuses a name on a literal
example : PathRowsC itemM [([.name "m", .name "only"], .someVariants),
    ([.name "m", .name "zz"], .vacant), ([.name "m", .name "tag", .name "x"], .vacant)] := kernel_rfl%

private abbrev two (k v : String) (tk : Scoped.Term 3 1) (tv : Scoped.Term 3 2) : Closed :=
  ⟨3, fun i => match i with
    | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {k, v} (fun x => if x.1 = k then
        Scoped.ObjectSlot.req 1 else Scoped.ObjectSlot.req 2) none) : Scoped.Term 3 0)
    | ⟨1, _⟩ => tk
    | ⟨2, _⟩ => tv, 0⟩
private abbrev φA : Closed := ⟨3, fun i => match i with
  | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"tag"} (fun _ => .req 1) (some 2)) :
      Scoped.Term 3 0)
  | ⟨1, _⟩ => (Scoped.Term.literal .string "A" : Scoped.Term 3 1)
  | ⟨2, _⟩ => (Scoped.Term.opaq : Scoped.Term 3 2), 0⟩

-- the clause keeps the option of `A`, which declares no `y`
example : NarrowRowsC [two "tag" "x" (Scoped.Term.literal .string "A") Scoped.Term.number,
    two "tag" "y" (Scoped.Term.literal .string "B") Scoped.Term.number]
    [(φA, [([.name "y"], .vacant)])] := kernel_rfl%

end Calculus
