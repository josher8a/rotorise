import Calculus.Lang.Term
import Calculus.Alg.System

/-!
# The scoped term: a stratified flat term over one syntactic container

`TOp B` holds one operation per constructor of the term, with the data of the constructor. Its
positions are typed: `TOp.Pos o` is the type of the children of `o`, and `TOp.pos o` enumerates
them. `TSig B` is the term container, and it holds no table. The algebra `TStep τ` runs each
operation at the former of the meaning, at the tables `τ`.

A term of a scope is an `SFlat` over the term container, and a closed codec is one scope. Its
meaning is the solution of that scope at a root entry. Each child of a container is an entry of the
scope, and each child of a wall is a closed graph term.
-/

namespace Calculus.Alg

/-! ## The keys of an object, in a computable order -/

/-- One name before another in the order of `compare`, as a decision. -/
def nameLE (a b : String) : Bool := (compare a b).isLE

/-- Two names are in order one way or the other. -/
theorem nameLE_total {a b : String} (h : nameLE a b = false) : nameLE b a = true := by
  unfold nameLE at h ⊢
  rw [@Std.OrientedCmp.eq_swap _ compare String.instTransOrd.toOrientedCmp a b] at h
  cases hc : compare b a <;> simp only [hc, Ordering.swap, Ordering.isLE] at h ⊢
  all_goals exact nomatch h

/-- Two names in order both ways are one name. -/
theorem nameLE_antisymm {a b : String} (h₁ : nameLE a b = true) (h₂ : nameLE b a = true) :
    a = b := by
  unfold nameLE at h₁ h₂
  rw [@Std.OrientedCmp.eq_swap _ compare String.instTransOrd.toOrientedCmp a b] at h₁
  cases hc : compare b a with
  | eq => exact (@Std.LawfulEqCmp.eq_of_compare _ compare String.instLawfulEqOrd b a hc).symm
  | lt => simp only [hc, Ordering.swap, Ordering.isLE] at h₁; exact nomatch h₁
  | gt => simp only [hc, Ordering.isLE] at h₂; exact nomatch h₂

/-- The order of names is transitive. -/
theorem nameLE_trans {a b c : String} (h₁ : nameLE a b = true) (h₂ : nameLE b c = true) :
    nameLE a c = true :=
  @Std.TransCmp.isLE_trans _ compare String.instTransOrd a b c h₁ h₂

/-- Insert a name before the first name that does not come before it. Structural on the list. -/
def insName (a : String) : List String → List String
  | [] => [a]
  | x :: xs => cond (nameLE a x) (a :: x :: xs) (x :: insName a xs)

/-- Two insertions commute. -/
theorem insName_comm (a b : String) : ∀ l : List String, insName a (insName b l) = insName b (insName a l)
  | [] => by
      cases hab : nameLE a b <;> cases hba : nameLE b a <;>
        simp only [insName, hab, hba, cond_true, cond_false]
      · rw [nameLE_total hab] at hba; exact nomatch hba
      · rw [nameLE_antisymm hab hba]
  | x :: xs => by
      cases hbx : nameLE b x <;> cases hax : nameLE a x
      · simp only [insName, hbx, hax, cond_false]
        rw [insName_comm a b xs]
      · cases hba : nameLE b a
        · simp only [insName, hbx, hax, hba, cond_true, cond_false]
        · rw [nameLE_trans hba hax] at hbx; exact nomatch hbx
      · cases hab : nameLE a b
        · simp only [insName, hbx, hax, hab, cond_true, cond_false]
        · rw [nameLE_trans hab hbx] at hax; exact nomatch hax
      · cases hab : nameLE a b <;> cases hba : nameLE b a <;>
          simp only [insName, hbx, hax, hab, hba, cond_true, cond_false]
        · rw [nameLE_total hab] at hba; exact nomatch hba
        · rw [nameLE_antisymm hab hba]

/-- A name is in an insertion exactly where it is the inserted name or in the list. -/
theorem mem_insName {a k : String} : ∀ l : List String, k ∈ insName a l ↔ k = a ∨ k ∈ l
  | [] => by simp only [insName, List.mem_cons, List.not_mem_nil, or_false]
  | x :: xs => by
      cases h : nameLE a x
      · simp only [insName, h, cond_false, List.mem_cons, mem_insName xs]
        exact ⟨fun h' => h'.elim (fun e => .inr (.inl e)) (fun h'' => h''.elim .inl (.inr ∘ .inr)),
          fun h' => h'.elim (.inr ∘ .inl) (fun h'' => h''.elim .inl (.inr ∘ .inr))⟩
      · simp only [insName, h, cond_true, List.mem_cons]

/-- The insertion sort of names. -/
def sortNames (l : List String) : List String := l.foldr insName []

/-- **Sorting forgets the order of the list**: a permutation sorts to one list. -/
theorem sortNames_perm {l₁ l₂ : List String} (h : l₁.Perm l₂) : sortNames l₁ = sortNames l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (insName x) ih
  | swap x y l => exact insName_comm y x _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sorted names are the names of the list. -/
theorem mem_sortNames {k : String} : ∀ l : List String, k ∈ sortNames l ↔ k ∈ l
  | [] => Iff.rfl
  | x :: xs => by
      show k ∈ insName x (sortNames xs) ↔ _
      rw [mem_insName, mem_sortNames xs, List.mem_cons]

/-- The declared names, sorted. The insertion sort is structural, and sorting forgets the order
    of the underlying list, so the sort lifts through the quotient. -/
def keysOf (fs : Finset String) : List String :=
  Quot.liftOn fs.val sortNames fun _ _ h => sortNames_perm h

/-- The sorted names are the declared names. -/
theorem mem_keysOf {fs : Finset String} {k : String} : k ∈ keysOf fs ↔ k ∈ fs := by
  obtain ⟨v, hv⟩ := fs
  induction v using Quot.ind with
  | mk l => exact mem_sortNames l



namespace Scoped

/-- The declared names, as the members of the key set, in the order of `keysOf`. -/
def keyPos (fs : Finset String) : List {x // x ∈ fs} :=
  (keysOf fs).pmap Subtype.mk fun _ h => mem_keysOf.mp h

/-- The enumeration of the key set holds every member. -/
theorem keyPos_complete (fs : Finset String) (x : {x // x ∈ fs}) : x ∈ keyPos fs := by
  simp only [keyPos, List.mem_pmap]
  exact ⟨x.1, mem_keysOf.mpr x.2, rfl⟩

/-! ## The container -/

/-- The presence of a slot, and the constant of a `fill`. -/
inductive SlotMode (B : Sig) where
  | req
  | opt
  | fill (v : B.K)
  deriving DecidableEq

/-- **The operations of the term**: one per constructor, with the constructor's data. -/
inductive TOp (B : Sig) where
  | prim (g : B.Ground)
  | opaq
  | never
  | set
  | list (a : Nat) (s : Fin 2) (b : Nat)
  | refine (p : B.P false) (pA : B.P true)
  | held (s : Bool) (k₀ : B.G s × Bool) (ks : List (B.G s × Bool))
  | legacy (r : Option B.R)
  | obj (fs : Finset String) (md : {x // x ∈ fs} → SlotMode B) (s : Fin 2)
  | union (m : Nat)

/-- **The positions of each operation.** `held` reads `true` as the inner term and `false` as the
    outer. `legacy` reads `true` as the stored term and `false` as the current term. -/
def TOp.Pos {B : Sig} : TOp B → Type
  | .prim _ | .opaq | .never => Empty
  | .set | .refine _ _ => Unit
  | .held _ _ _ | .legacy _ => Bool
  | .list a s b => Fin a ⊕ Fin s ⊕ Fin b
  | .union m => Fin m
  | .obj fs _ s => {x // x ∈ fs} ⊕ Fin s

/-- The positions of each operation, enumerated by a structural list. -/
def TOp.pos {B : Sig} : (o : TOp B) → List o.Pos
  | .prim _ | .opaq | .never => []
  | .set | .refine _ _ => [()]
  | .held _ _ _ | .legacy _ => [true, false]
  | .list a s b => (List.finRange a).map Sum.inl ++
      ((List.finRange s).map (Sum.inr ∘ Sum.inl) ++ (List.finRange b).map (Sum.inr ∘ Sum.inr))
  | .union m => List.finRange m
  | .obj fs _ s => (keyPos fs).map Sum.inl ++ (List.finRange s).map Sum.inr

/-- The enumeration of the positions of an operation holds every position. -/
theorem TOp.pos_complete {B : Sig} : ∀ (o : TOp B) (p : o.Pos), p ∈ o.pos
  | .prim _, p | .opaq, p | .never, p => nomatch p
  | .set, () | .refine _ _, () => List.mem_singleton_self ()
  | .held _ _ _, true | .legacy _, true => List.mem_cons_self
  | .held _ _ _, false | .legacy _, false => List.mem_cons_of_mem _ (List.mem_singleton_self false)
  | .list _ _ _, .inl p => List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange p))
  | .list _ _ _, .inr (.inl p) => List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inr ∘ Sum.inl) (List.mem_finRange p)))
  | .list _ _ _, .inr (.inr p) => List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (f := Sum.inr ∘ Sum.inr) (List.mem_finRange p)))
  | .union _, p => List.mem_finRange p
  | .obj fs _ _, .inl x => List.mem_append_left _ (List.mem_map_of_mem (keyPos_complete fs x))
  | .obj _ _ _, .inr p => List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange p))

/-- The kind of each operation: a container is `down`, a wall is `held` or `legacy`. -/
def TOp.kind {B : Sig} : TOp B → Kind
  | .set | .list _ _ _ | .obj _ _ _ => .down
  | .held _ _ _ | .legacy _ => .wall
  | .prim _ | .opaq | .never | .refine _ _ | .union _ => .keep

/-- **The term container**: the operations of the term, their typed positions, and their kinds. It
    holds no table. -/
def TSig (B : Sig) : Container where
  A := TOp B
  B := TOp.Pos
  pos := TOp.pos
  pos_complete := TOp.pos_complete
  kind := TOp.kind

/-! ## The step -/

section Step
variable {B : Sig} [Mean B] (τ : (s : Bool) → TableAt B s)

/-- Zero or one value, from a count of `0` or `1`. -/
def optOf {X : Type} : (s : Fin 2) → (Fin s → X) → Option X
  | ⟨0, _⟩, _ => none
  | ⟨1, _⟩, f => some (f ⟨0, Nat.one_pos⟩)

/-- A slot's field from its presence and its codec. -/
def mkField : SlotMode B → Mean.C B → FieldSem (Mean.V (B := B)) (Mean.Mem (B := B))
  | .req, c => .req c
  | .opt, c => .opt c
  | .fill v, c => .fill c (Mean.const v)

/-- The open block's policy from a count and its codec. -/
def restOf : (s : Fin 2) → (Fin s → Mean.C B) → RestSem (Mean.V (B := B)) (Mean.Mem (B := B))
  | ⟨0, _⟩, _ => .refuse
  | ⟨1, _⟩, f => .codec (f ⟨0, Nat.one_pos⟩)

/-- **The codec of each operation**: the former of the meaning at the constructor. -/
def TOp.run : (o : TOp B) → (o.Pos → Mean.C B) → Mean.C B
  | .prim g, _ => Mean.ground g
  | .opaq, _ => idCodec
  | .never, _ => .empty
  | .set, a => match Mean.set (B := B) with
    | some L => L.lift (a ())
    | none => .empty
  | .list _ s _, a => match Mean.list (B := B) with
    | some L => listCodec L.toSummand (List.ofFn fun p => a (.inl p))
        (optOf s fun p => a (.inr (.inl p))) (List.ofFn fun p => a (.inr (.inr p)))
    | none => .empty
  | .refine p pA, a => refine2 (a ()) (Mean.eval false p) (Mean.eval true pA)
  | .held s k₀ ks, a => held1 s (a true) (a false) ((τ s).word (k₀ :: ks))
  | .legacy r, a =>
    { (a false).extendRead fun v => (a true).p v >>= Mean.readOpt r with
      μ := unanimous [(a false).μ, (a true).μ] }
  | .obj fs md s, a => match Mean.map (B := B) with
    | some F => objectCodec F.toSummand ⟨fs, fun x => mkField (md x) (a (.inl x))⟩
        (restOf s fun p => a (.inr p))
    | none => .empty
  | .union _, a => altCodec (List.ofFn a) (unanimous (List.ofFn fun p => (a p).μ))

/-- **The algebra of the term layer**, over the term container. -/
def TStep : Step (TSig B) (Mean.V (B := B)) (Mean.Mem (B := B)) where
  run := TOp.run τ

/-- The algebra runs each operation by `TOp.run`. -/
theorem TStep_run : (TStep τ).run = TOp.run τ := rfl

/-- **The member of a `legacy` is the member that its two terms agree on.** A `legacy` stores the
    member of its current term, and it reads the stored term, so the member is `unanimous` over
    the two. A set refuses an element whose member is none, as it refuses a union of two members. -/
theorem TOp.run_legacy_μ (r : Option B.R) (a : Bool → Mean.C B) :
    (TOp.run τ (.legacy r) a).μ = unanimous [(a false).μ, (a true).μ] := rfl

/-- **A `legacy` over two members stores none.** The current term stores `m` and the stored term
    stores `n`, which is another member. -/
theorem TOp.run_legacy_μ_split {r : Option B.R} {a : Bool → Mean.C B}
    {m n : Mean.Mem (B := B)} (hm : (a false).μ = some m) (hn : (a true).μ = some n)
    (hne : m ≠ n) : (TOp.run τ (.legacy r) a).μ = none := by
  rw [TOp.run_legacy_μ, hm, hn]
  simp [unanimous, Ne.symm hne]

/-- **A `legacy` over the identity is the older reader of the model.** The reader of the stored term
    `opaq` is the reader itself, so `legacy r` with `opaq` as stored term runs as `extendRead` of
    the current term at `Mean.read r`. -/
theorem TOp.run_legacy_opaq (r : B.R) (c : Mean.C B) :
    TOp.run τ (.legacy (some r)) (fun | true => idCodec | false => c) =
      { c.extendRead (Mean.read r) with μ := unanimous [c.μ, (idCodec : Mean.C B).μ] } := rfl

/-- **A `legacy` with no reader reads the stored term as it is.** The absent reader is the identity,
    so the stored term of `opaq` adds no read of its own to the current term. -/
theorem TOp.run_legacy_none (c : Mean.C B) :
    TOp.run τ (.legacy none) (fun | true => idCodec | false => c) =
      { c.extendRead some with μ := unanimous [c.μ, (idCodec : Mean.C B).μ] } := rfl

/-- **A `legacy` is apart from a codec on the read side where its current term and its stored term
    are.** The filter of `extendRead` only removes reads, so the reads of `legacy` lie in the reads
    of the two terms. -/
theorem TOp.run_legacy_apart (r : Option B.R) (a : Bool → Mean.C B) (y : Mean.C B)
    (hc : ∀ v, (((a false).p v).isSome && (y.p v).isSome) = false)
    (hs : ∀ v, (((a true).p v).isSome && (y.p v).isSome) = false) :
    ∀ v, (((TOp.run τ (.legacy r) a).p v).isSome && (y.p v).isSome) = false := by
  intro v
  cases hy : (y.p v).isSome
  · exact Bool.and_false _
  · have h1 := hc v
    have h2 := hs v
    rw [hy, Bool.and_true] at h1 h2
    rw [Bool.and_true]
    have e1 : (a false).p v = none := by simpa using h1
    have e2 : (a true).p v = none := by simpa using h2
    show (((a false).extendRead fun w => (a true).p w >>= Mean.readOpt r).p v).isSome = false
    simp only [Codec.extendRead, Codec.ofEP_p, e1, e2]
    rfl

end Step

/-! ## The laws of the algebra -/

section Laws
variable {B : Sig} [Mean B] (τ : (s : Bool) → TableAt B s)

/-- A relation at each position relates the two lists of the positions pointwise. -/
theorem forall₂_ofFn {X Y : Type} {R : X → Y → Prop} :
    ∀ {n : Nat} {f : Fin n → X} {g : Fin n → Y}, (∀ p, R (f p) (g p)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | _ + 1, _, _, h => by
      rw [List.ofFn_succ, List.ofFn_succ]
      exact .cons (h 0) (forall₂_ofFn fun p => h p.succ)

/-- A relation of two codecs relates the two fields of one slot mode. -/
theorem mkField_rel {R : Mean.C B → Mean.C B → Prop} (s : SlotMode B) {c₁ c₂ : Mean.C B}
    (h : R c₁ c₂) : FieldSem.Rel R (mkField s c₁) (mkField s c₂) := by
  cases s with
  | req => exact h
  | opt => exact h
  | fill v => exact ⟨h, rfl⟩

/-- **The algebra keeps agreement at `keep`, and adds one layer at `down`.** -/
theorem TStep_lawful : (TStep τ).Lawful (Mean.d (B := B)) where
  keep o hk d a₁ a₂ h := by
    cases o with
    | prim g => exact AgreeLe.refl _ _
    | opaq => exact AgreeLe.refl _ _
    | never => exact AgreeLe.refl _ _
    | refine p pA => exact agreeLe_refine2 (h _) _ _
    | union m =>
      show AgreeLe _ _ (TOp.run τ (.union m) a₁) (TOp.run τ (.union m) a₂)
      exact agreeLe_altCodec _ _ (forall₂_ofFn h)
    | set => exact nomatch hk
    | list _ _ _ => exact nomatch hk
    | held _ _ _ => exact nomatch hk
    | legacy _ => exact nomatch hk
    | obj _ _ _ => exact nomatch hk
  down o hk d a₁ a₂ h := by
    cases o with
    | set =>
      show AgreeLe _ _ (TOp.run τ .set a₁) (TOp.run τ .set a₂)
      simp only [TOp.run]
      cases Mean.set (B := B) with
      | none => exact AgreeLe.refl _ _
      | some L => exact L.agree (h _)
    | list n s c =>
      show AgreeLe _ _ (TOp.run τ (.list n s c) a₁) (TOp.run τ (.list n s c) a₂)
      simp only [TOp.run]
      cases Mean.list (B := B) with
      | none => exact AgreeLe.refl _ _
      | some L =>
        refine agreeLe_listCodec L.d_lt (forall₂_ofFn fun p => h _) ?_ (forall₂_ofFn fun p => h _)
        match s with
        | ⟨0, _⟩ => exact .none
        | ⟨1, _⟩ => exact .some (h _)
    | prim g => exact nomatch hk
    | opaq => exact nomatch hk
    | never => exact nomatch hk
    | refine p pA => exact nomatch hk
    | union m => exact nomatch hk
    | held _ _ _ => exact nomatch hk
    | legacy _ => exact nomatch hk
    | obj fs md w =>
      show AgreeLe _ _ (TOp.run τ (.obj fs md w) a₁) (TOp.run τ (.obj fs md w) a₂)
      simp only [TOp.run]
      cases Mean.map (B := B) with
      | none => exact AgreeLe.refl _ _
      | some F =>
        refine agreeLe_objectCodec F.d_lt (fun k => mkField_rel _ (h _)) ?_
        match w with
        | ⟨0, _⟩ => trivial
        | ⟨1, _⟩ => exact h _

end Laws

/-! ## The union is flat -/

/-- **The union is flat**: a union of at least one option, with the member of its options, at any
    position, is its options at that position. `join_flat` gives the codec and `unanimous_flat` the
    member, so the rule `(union)` can splice an inner union. -/
theorem union_flat {V M : Type} [DecidableEq M] (os ps qs : List (Codec V M)) (hp : ps ≠ []) :
    altCodec (os ++ altCodec ps (unanimous (ps.map (·.μ))) :: qs)
        (unanimous ((os ++ altCodec ps (unanimous (ps.map (·.μ))) :: qs).map (·.μ))) =
      altCodec (os ++ ps ++ qs) (unanimous ((os ++ ps ++ qs).map (·.μ))) := by
  rw [join_flat]
  congr 1
  simp only [List.map_append, List.map_cons]
  exact unanimous_flat _ _ _ (by simpa using hp)

/-! ## The carrier -/

section Carrier
variable {B : Sig}

/-- **A term of a scope**: an `SFlat` over the term container. Each child of a container is one of
    the `w` entries; above every guard the term names the `k` entries before its own. -/
abbrev Term (B : Sig) (w k : Nat) : Type := SFlat (TSig B).Op (TSig B).Pos (TSig B).kind w k

/-- **A flat term over the term container**, with a leaf for each of `N` entries: the graph form of
    a closed codec. -/
abbrev Graph (B : Sig) (N : Nat) : Type := Flat (TSig B).Op (TSig B).Pos N

/-- **A closed codec**: one scope over the term container. -/
abbrev Closed (B : Sig) (N : Nat) : Type := SSys (TSig B) N

/-- **The meaning of a closed codec** at a root entry, at the tables `τ`: the solution of its
    scope. -/
def Closed.meaning [Mean B] (τ : (s : Bool) → TableAt B s) {N : Nat} (d : Closed B N)
    (root : Fin N) : Mean.C B :=
  d.sol (TStep τ) Mean.d root

variable {w k : Nat}

@[match_pattern] abbrev Term.prim (g : B.Ground) : Term B w k := .node (.prim g) rfl Empty.elim
@[match_pattern] abbrev Term.opaq : Term B w k := .node .opaq rfl Empty.elim
@[match_pattern] abbrev Term.never : Term B w k := .node .never rfl Empty.elim
@[match_pattern] abbrev Term.set (e : Fin w) : Term B w k := .down .set rfl fun _ => e
@[match_pattern] abbrev Term.refine (t : Term B w k) (p : B.P false) (pA : B.P true) :
    Term B w k := .node (.refine p pA) rfl fun _ => t
@[match_pattern] abbrev Term.legacyFrom (t stored : Graph B 0) (r : Option B.R) : Term B w k :=
  .wall (.legacy r) rfl fun
    | true => stored
    | false => t
/-- `legacy` at the stored term `opaq`: the case of a reader that reads the attribute itself. -/
abbrev Term.legacy (t : Graph B 0) (r : B.R) : Term B w k :=
  Term.legacyFrom t (.node .opaq Empty.elim) (some r)
@[match_pattern] abbrev Term.ref (i : Fin k) : Term B w k := .leaf i

/-- The rule `(held)`: the inner term and the outer term, closed below the wall. -/
def Term.held (s : Bool) (inner outer : Graph B 0) (k₀ : B.G s × Bool)
    (ks : List (B.G s × Bool)) : Term B w k :=
  .wall (.held s k₀ ks) rfl fun
    | true => inner
    | false => outer

/-- **The options that one option adds to a union**: the options of a union of at least one
    option, and the option itself otherwise. A union of no option stores no member, so its splice
    would change the member of the outer union (`unanimous_flat`). -/
def Term.spliced : Term B w k → List (Term B w k)
  | .node (.union (_ + 1)) _ a => List.ofFn a
  | t => [t]

/-- The rule `(union)`, from a list of options. Each option that is a union of at least one option
    gives its options in its place, so a union holds no direct union of options, and a nested union
    and its flattening are one term. The two mean one codec (`union_flat`). -/
def Term.union (os : List (Term B w k)) : Term B w k :=
  .node (.union (os.flatMap Term.spliced).length) rfl (os.flatMap Term.spliced).get

/-- The rule `(list)`, from a prefix, at most one spread, and a suffix, each an entry. -/
def Term.list (pre : List (Fin w)) (sp : Option (Fin w)) (suf : List (Fin w)) : Term B w k :=
  match sp with
  | none => .down (.list pre.length 0 suf.length) rfl fun
    | .inl p => pre.get p
    | .inr (.inl p) => p.elim0
    | .inr (.inr p) => suf.get p
  | some t => .down (.list pre.length 1 suf.length) rfl fun
    | .inl p => pre.get p
    | .inr (.inl _) => t
    | .inr (.inr p) => suf.get p

/-- The rule `(array)`. -/
def Term.array (e : Fin w) : Term B w k := Term.list [] (some e) []

/-- The rules `(tuple)` and `(tuple-tail)`. -/
def Term.tuple (es : List (Fin w)) (tail : Option (Fin w)) : Term B w k :=
  Term.list es tail []

/-- A slot: its presence and its entry. -/
abbrev ObjectSlot (B : Sig) (w : Nat) := SlotMode B × Fin w

@[match_pattern] abbrev ObjectSlot.req (t : Fin w) : ObjectSlot B w := (.req, t)
@[match_pattern] abbrev ObjectSlot.optional (t : Fin w) : ObjectSlot B w := (.opt, t)

/-- The rule `(object)`: the declared names, the slot of each, and the open block. -/
def Term.object (fs : Finset String) (f : {x // x ∈ fs} → ObjectSlot B w) :
    Option (Fin w) → Term B w k
  | none => .down (.obj fs (fun x => (f x).1) 0) rfl fun
    | .inl x => (f x).2
    | .inr p => p.elim0
  | some t => .down (.obj fs (fun x => (f x).1) 1) rfl fun
    | .inl x => (f x).2
    | .inr _ => t

end Carrier

/-! ## The rule `(union)` changes no codec -/

section Union
variable {B : Sig} [Mean B] (τ : (s : Bool) → TableAt B s) {w k : Nat}
  (ρw : Fin w → Mean.C B) (ρk : Fin k → Mean.C B)

/-- The options that one option adds to a union mean the option, in place. -/
theorem Term.interp_spliced (xs R : List (Mean.C B)) (t : Term B w k) :
    altCodec (xs ++ ((t.spliced.map fun u => u.interp (TStep τ) ρw ρk) ++ R))
        (unanimous ((xs ++ ((t.spliced.map fun u => u.interp (TStep τ) ρw ρk) ++ R)).map (·.μ))) =
      altCodec (xs ++ t.interp (TStep τ) ρw ρk :: R)
        (unanimous ((xs ++ t.interp (TStep τ) ρw ρk :: R).map (·.μ))) := by
  cases t with
  | node o h a =>
    cases o with
    | union n =>
      cases n with
      | zero => rfl
      | succ m =>
        have hp : ∀ f : Fin (m + 1) → Term B w k,
            (List.ofFn f).map (fun u => u.interp (TStep τ) ρw ρk) ≠ [] := fun _ => by simp
        have hi : (SFlat.node (TOp.union (m + 1)) h a : Term B w k).interp (TStep τ) ρw ρk =
            altCodec ((List.ofFn a).map fun u => u.interp (TStep τ) ρw ρk)
              (unanimous (((List.ofFn a).map fun u => u.interp (TStep τ) ρw ρk).map (·.μ))) := by
          have gen : ∀ f : Fin (m + 1) → Term B w k,
              altCodec (List.ofFn fun p => (f p).interp (TStep τ) ρw ρk)
                  (unanimous (List.ofFn fun p => ((f p).interp (TStep τ) ρw ρk).μ)) =
                altCodec ((List.ofFn f).map fun u => u.interp (TStep τ) ρw ρk)
                  (unanimous (((List.ofFn f).map fun u => u.interp (TStep τ) ρw ρk).map (·.μ))) :=
            fun f => by simp only [List.map_ofFn]; rfl
          simp only [SFlat.interp, TStep_run, TOp.run]
          exact gen a
        rw [hi, union_flat _ _ _ (hp a), List.append_assoc]; rfl
    | _ => rfl
  | _ => rfl

/-- **The rule `(union)` means the union of its options as written**: the splice of an inner union
    changes no codec. -/
theorem Term.interp_union (os : List (Term B w k)) :
    (Term.union os).interp (TStep τ) ρw ρk =
      altCodec (os.map fun u => u.interp (TStep τ) ρw ρk)
        (unanimous ((os.map fun u => u.interp (TStep τ) ρw ρk).map (·.μ))) := by
  have flat : ∀ (os : List (Term B w k)) (xs : List (Mean.C B)),
      altCodec (xs ++ (os.flatMap Term.spliced).map fun u => u.interp (TStep τ) ρw ρk)
          (unanimous ((xs ++ (os.flatMap Term.spliced).map fun u => u.interp (TStep τ) ρw ρk).map (·.μ))) =
        altCodec (xs ++ os.map fun u => u.interp (TStep τ) ρw ρk)
          (unanimous ((xs ++ os.map fun u => u.interp (TStep τ) ρw ρk).map (·.μ))) := by
    intro os
    induction os with
    | nil => intro xs; rfl
    | cons t rest ih =>
      intro xs
      rw [List.flatMap_cons, List.map_append, ← List.append_assoc, ih, List.append_assoc,
        Term.interp_spliced]
      rfl
  have hg : ∀ (l : List (Term B w k)) {X : Type} (f : Term B w k → X),
      List.ofFn (fun p => f (l.get p)) = l.map f := fun _ _ _ =>
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have := flat os []
  simp only [List.nil_append] at this
  rw [← this]
  simp only [Term.union, SFlat.interp, TStep_run, TOp.run]
  exact congr (congrArg altCodec (hg _ fun u => u.interp (TStep τ) ρw ρk))
    (congrArg unanimous ((hg _ fun u => (u.interp (TStep τ) ρw ρk).μ).trans (List.map_map ..).symm))

end Union

/-! ## The product of closed objects

A factor of a product is a sum of closed objects, held as the list of their slot tables. The
product of two factors is `MapOf.prod` of the two lists: each merge of a table of the first factor
with a table of the second, outer over the first. The merge is the union of the two tables, so
the product is associative by construction, and the distribution over a sum is the construction
itself. The meaning reads two facts: a merge of two tables with disjoint names reads each name
through its own factor, and a union of agreeing merges is their join. -/

section Product
variable {B : Sig} {w k : Nat}

/-- The closed object of a slot table: the rule `(object)` with no open block. -/
def Term.closed (m : MapOf (ObjectSlot B w)) : Term B w k := Term.object m.keys m.get none

/-- An object adds itself to a union, so a union of closed objects splices nothing. -/
theorem Term.spliced_closed (L : List (MapOf (ObjectSlot B w))) :
    (L.map Term.closed : List (Term B w k)).flatMap Term.spliced = L.map Term.closed := by
  induction L with
  | nil => rfl
  | cons m L ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

/-- A union whose options splice nothing holds its options as written. -/
theorem Term.union_unspliced {os : List (Term B w k)} (h : os.flatMap Term.spliced = os) :
    Term.union os = .node (.union os.length) rfl os.get := by
  unfold Term.union; rw [h]

/-- **The term of a factor**: the union of its closed objects. -/
def Term.product (A : List (MapOf (ObjectSlot B w))) : Term B w k := Term.union (A.map Term.closed)

/-- **The product is associative on terms**: the two nestings of three factors give one term. -/
theorem Term.product_assoc (A₁ A₂ A₃ : List (MapOf (ObjectSlot B w))) :
    (Term.product (MapOf.prod (MapOf.prod A₁ A₂) A₃) : Term B w k) =
      Term.product (MapOf.prod A₁ (MapOf.prod A₂ A₃)) := by
  rw [MapOf.prod_assoc]

variable [Mean B] (τ : (s : Bool) → TableAt B s)

/-- The field table of a slot table, at the environment `ρ` of the width. -/
def slotSems (ρ : Fin w → Mean.C B) (m : MapOf (ObjectSlot B w)) :
    MapOf (FieldSem (Mean.V (B := B)) (Mean.Mem (B := B))) :=
  m.map fun s => mkField s.1 (ρ s.2)

/-- **The meaning of a merge of two closed objects with disjoint names** reads the payload map of
    the first object at its names and the payload map of the second at the other names. -/
theorem Term.closed_union_f {F : MapA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d}
    (hF : Mean.map (B := B) = some F) {m m' : MapOf (ObjectSlot B w)} (h : Disjoint m.keys m'.keys)
    (ρw : Fin w → Mean.C B) (ρk : Fin k → Mean.C B) (o : Orient) (x : Mean.V (B := B)) :
    ((Term.closed (m.union m') : Term B w k).interp (TStep τ) ρw ρk).f o x =
      ((F.toSummand.p.out x).bind (objPair (objAt (slotSems ρw m) none o)
        (objAt (slotSems ρw m') none o) m.keys)).map F.toSummand.p.into := by
  have e : objAt (slotSems ρw (m.union m')) none o =
      objPair (objAt (slotSems ρw m) none o) (objAt (slotSems ρw m') none o) m.keys :=
    (congrArg (objAt · none o) (MapOf.map_union _ m m')).trans (objAt_union h o)
  simp only [Term.closed, Term.object, SFlat.interp, TStep_run, TOp.run, hF]
  exact congrArg (fun g => ((F.toSummand.p.out x).bind g).map F.toSummand.p.into) e

/-- **The product distributes over a sum**: the product of two factors sends `x` to `y` exactly
    where the merge of an option of the first factor with an option of the second does, when the
    merges agree. -/
theorem Term.product_join (A₁ A₂ : List (MapOf (ObjectSlot B w))) (ρw : Fin w → Mean.C B)
    (ρk : Fin k → Mean.C B)
    (hh : PAgree .host ((MapOf.prod A₁ A₂).map fun m =>
      (Term.closed m : Term B w k).interp (TStep τ) ρw ρk))
    (hd : PAgree .dual ((MapOf.prod A₁ A₂).map fun m =>
      (Term.closed m : Term B w k).interp (TStep τ) ρw ρk))
    (o : Orient) (x y : Mean.V (B := B)) :
    ((Term.product (MapOf.prod A₁ A₂) : Term B w k).interp (TStep τ) ρw ρk).f o x = some y ↔
      ∃ a ∈ A₁, ∃ a' ∈ A₂,
        ((Term.closed (a.union a') : Term B w k).interp (TStep τ) ρw ρk).f o x = some y := by
  have mem : ∀ (L : List (MapOf (ObjectSlot B w))) c,
      c ∈ List.ofFn (fun p => ((L.map Term.closed).get p : Term B w k).interp (TStep τ) ρw ρk) ↔
        c ∈ L.map fun m => (Term.closed m : Term B w k).interp (TStep τ) ρw ρk := fun L c => by
    have hl : List.ofFn (fun p => ((L.map Term.closed).get p : Term B w k).interp (TStep τ) ρw ρk) =
        L.map fun m => (Term.closed m : Term B w k).interp (TStep τ) ρw ρk :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hl]
  simp only [Term.product, Term.union_unspliced (Term.spliced_closed _), SFlat.interp, TStep_run,
    TOp.run]
  refine (altCodec_eq_join _ (fun c hc d hd' => hh c ((mem _ c).mp hc) d ((mem _ d).mp hd'))
    (fun c hc d hd' => hd c ((mem _ c).mp hc) d ((mem _ d).mp hd')) o x y).trans ?_
  simp only [mem, List.mem_map, MapOf.prod, List.mem_flatMap]
  exact ⟨fun ⟨_, ⟨_, ⟨a, ha, a', ha', e⟩, ec⟩, hy⟩ => ⟨a, ha, a', ha', e ▸ ec ▸ hy⟩,
    fun ⟨a, ha, a', ha', hy⟩ => ⟨_, ⟨_, ⟨a, ha, a', ha', rfl⟩, rfl⟩, hy⟩⟩

end Product

end Scoped

end Calculus.Alg
