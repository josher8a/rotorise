import Calculus.Dynamo.Analysis.ScopeSlice
import Calculus.Dynamo.Analysis.ScopePrecondition

/-!
# The guard of a selection over closed options

The guard of a selection is `preS o K` of `Alg/Select.lean`: the attributes that a kept option
reads. A selection keeps whole options, so its guard reads the options and not the pattern.

At a union with a tag, each option is an object whose slot at the name of the tag is required, and
the slot stores one literal. The tag is the first key of the union at which the options differ. Where no two options store one literal, the literals of the kept
options state the guard exactly: on an attribute that the union reads, `in` at the tag holds where
a kept option reads the attribute (`Closed.tagGuardC_exact`). `Closed.dissects` is the premise, and
it is decidable on closed options.

The host states a guard at each union, as a precondition (`Pre`): the Boolean algebra over the
conditions. `Closed.certC` checks the guard of the host on each member of the stored union of each
option. The guard holds on each item of a kept member. On a dropped member, the guard holds on no
item, or a kept primitive covers the member. No theorem here derives the exactness of the guard from
the certificate yet.
-/

namespace Calculus

open Alg (Seg)
open Alg.Scoped (TOp)

/-! ## The tag of an option -/

section Tag
variable {N : Nat}

/-- The literal that a graph term is, where it is one. -/
def litG : Alg.Scoped.Graph dynSig N → Option ((g : GroundKind) × g.Carrier)
  | .node (.prim (.literal g v)) _ => some ⟨g, v⟩
  | _ => none

/-- **The literal that a graph term stores**: a literal, or the literal below an adapter at the
    caller side `false`, as the precondition of the term reads it. -/
def tagLitG : Alg.Scoped.Graph dynSig N → Option ((g : GroundKind) × g.Carrier)
  | .node (.held false _ _) a => litG (a true)
  | t => litG t

end Tag

/-- **The tag of a closed option at a name**: the root entry is an object, its slot at the name is
    required on the store, and the body of the entry of the slot stores one literal. A slot with a
    fill is optional on the store, so the slot gives no tag. -/
def Closed.tagC (x : Closed) (k : String) : Option ((g : GroundKind) × g.Carrier) :=
  match x.scope.graph x.root with
  | .node (.obj fs md _) a =>
      if h : k ∈ fs then
        bif decide (md ⟨k, h⟩ = .req) then
          tagLitG (Alg.Scoped.bodyAt (S := dynSyn) x.scope.graph (a (.inl ⟨k, h⟩)))
        else none
      else none
  | _ => none

/-- **The dissection premise** at a name: each option has a tag, and no two options have one tag. -/
def Closed.dissects (k : String) (os : List Closed) : Bool :=
  os.all (fun x => (x.tagC k).isSome) && decide (os.Pairwise fun x y => x.tagC k ≠ y.tagC k)

/-- The tags of a list of options, each at the base `g`, in the order of the options. -/
def tagsC (k : String) (g : GroundKind) : List Closed → Option (List g.Carrier)
  | [] => some []
  | x :: xs =>
      match x.tagC k with
      | some ⟨g', v⟩ => if h : g' = g then (tagsC k g xs).map ((h ▸ v) :: ·) else none
      | none => none

/-- **The tag guard of the kept options** at the path of the union: `in` at the tag over the tag of
    each kept option. A selection that keeps each option needs no guard. A selection that keeps no
    option has no guard of this form, and the premise refuses a union that is no dissection. -/
def Closed.tagGuardC (k : String) (os kept : List Closed) (pre : List Seg) : Option (List Cond) :=
  (bif kept.length == os.length then some []
    else
      match kept with
      | [] => none
      | y :: ys =>
          match y.tagC k with
          | some ⟨g, v⟩ => (tagsC k g ys).map fun vs => [⟨pre ++ [.name k], .in g v vs⟩]
          | none => none).filter fun _ => Closed.dissects k os

/-! ## The guard is exact -/

/-- Two literals that hold at one value are one literal. -/
theorem inL_unique {g g' : GroundKind} {v : g.Carrier} {v' : g'.Carrier} {a : Value}
    (h : inL g v a = true) (h' : inL g' v' a = true) :
    (⟨g, v⟩ : (g : GroundKind) × g.Carrier) = ⟨g', v'⟩ := by
  have hg : g = g' := Decidable.byContradiction fun hne => by
    have := inBase_disj hne a
    rw [inBase_of_inL h, inBase_of_inL h'] at this
    exact Bool.noConfusion this
  subst hg
  rw [inL_iff.mp h] at h'
  rw [inL_iff] at h'
  have hv : v = v' := Option.some.inj ((g.prism.out_into v).symm.trans
    ((congrArg g.prism.out h').trans (g.prism.out_into v')))
  rw [hv]

/-- A member of a pairwise list is equal to a second member, or the two are related in one order. -/
theorem pairwise_mem_or {X : Type} {R : X → X → Prop} :
    ∀ {l : List X}, l.Pairwise R → ∀ {a b : X}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => nomatch ha
  | x :: xs, h, a, b, ha, hb => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact .inl rfl
        · exact .inr (.inl (hx b hb'))
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact .inr (.inr (hx a ha'))
        · exact pairwise_mem_or hxs ha' hb'

/-- The tags of a list of options name the tag of each option, and only those. -/
theorem tagsC_mem {k : String} {g : GroundKind} :
    ∀ {ys : List Closed} {vs : List g.Carrier}, tagsC k g ys = some vs →
      (∀ y ∈ ys, ∃ v ∈ vs, y.tagC k = some ⟨g, v⟩) ∧ (∀ v ∈ vs, ∃ y ∈ ys, y.tagC k = some ⟨g, v⟩)
  | [], vs, h => by
      simp only [tagsC, Option.some.injEq] at h; subst h
      exact ⟨(fun _ hy => nomatch hy), (fun _ hv => nomatch hv)⟩
  | y :: ys, vs, h => by
      unfold tagsC at h
      split at h
      · next g' v hy =>
        split at h
        · next he =>
          subst he
          obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := tagsC_mem hws
          refine ⟨fun z hz => ?_, fun w hw => ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨v, List.mem_cons_self .., hy⟩
            · obtain ⟨w, hw, hzw⟩ := h1 z hz'
              exact ⟨w, List.mem_cons_of_mem _ hw, hzw⟩
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨y, List.mem_cons_self .., hy⟩
            · obtain ⟨z, hz, hzw⟩ := h2 w hw'
              exact ⟨z, List.mem_cons_of_mem _ hz, hzw⟩
        · exact nomatch h
      · exact nomatch h

section Exact
variable (α : Table)

/-- A literal that a graph term stores holds at each attribute that the term reads. -/
theorem tagLitG_reads {N : Nat} {G : Alg.Scoped.GSys (Alg.tables dynSyn.o α dynTableA) N}
    {t : Alg.Scoped.Graph dynSig N} {g : GroundKind} {v : g.Carrier} (h : tagLitG t = some ⟨g, v⟩)
    {u : Value} (hu : ((Alg.Scoped.mng _ G t).f .dual u).isSome = true) : inL g v u = true := by
  have hp : ∃ w, pinOfG t = some (w, ⟨g, NEFinset.of v ∅⟩) := by
    unfold tagLitG at h
    split at h
    · next a =>
      unfold litG at h
      split at h
      · next hl => cases h; exact ⟨_, by simp only [pinOfG, hl, altsOfG]; rfl⟩
      · exact nomatch h
    · next hn =>
      unfold litG at h
      split at h
      · cases h; exact ⟨[], rfl⟩
      · exact nomatch h
  obtain ⟨w, hp⟩ := hp
  obtain ⟨y, hy, hyu⟩ := inLs_eq_true.mp (inLs_of_pinOfG_dual (α := α) hp hu)
  simp only [NEFinset.of_val, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
  exact hy ▸ hyu

/-- **An option reads only its tag**: an attribute that a closed option reads is a map that holds
    the name, and the entry at the name is the tag of the option. -/
theorem Closed.tagC_reads {x : Closed} {k : String} {g : GroundKind} {v : g.Carrier}
    (h : x.tagC k = some ⟨g, v⟩) {A : Attr} (ha : x.AdmA α A = true) :
    ∃ keys f, A = .m keys f ∧ ∃ hk : k ∈ keys, inL g v (f ⟨k, hk⟩) = true := by
  unfold Closed.tagC at h
  split at h
  · next fs md s a hg =>
    split at h
    · next hf =>
      cases hr : decide (md ⟨k, hf⟩ = .req)
      · rw [hr] at h; exact nomatch h
      rw [hr] at h
      have hreq : md ⟨k, hf⟩ = .req := of_decide_eq_true hr
      have h1 : ((x.meaning α).f .dual A).isSome = true := ha
      rw [Closed.meaning_f_root, hg] at h1
      cases A with
      | m keys f =>
        have hobj := Alg.objAt_isSome.mp (objAt_of_root h1)
        have hk : k ∈ keys := Decidable.byContradiction fun hk => by
          have h3 := hobj.1 k hf hk
          simp only [MapOf.at, dif_pos hf, hreq] at h3
          exact Bool.noConfusion h3
        refine ⟨keys, f, rfl, hk, tagLitG_reads α
          (G := Alg.Scoped.Closed.toG (Alg.tables dynSyn.o α dynTableA) x.scope) h ?_⟩
        erw [Alg.Scoped.mng_bodyAt (S := dynSyn)
          (Alg.Scoped.Closed.toG (Alg.tables dynSyn.o α dynTableA) x.scope)]
        have h2 := hobj.2 ⟨k, hk⟩
        simp only [Alg.entryCodec, MapOf.at, dif_pos hf, Option.bind_some] at h2
        rwa [Alg.Scoped.fieldCodec_mkField (S := dynSyn)] at h2
      | _ => exact nomatch h1
    · exact nomatch h
  · exact nomatch h

/-- **The tag guard is the guard of the kept options.** On an attribute that the union reads, the
    tag guard holds exactly where a kept option reads the attribute: it is `preS o K` of
    `Alg/Select.lean`, with the options for `o` and the kept options for `K`. -/
theorem Closed.tagGuardC_exact {k : String} {os kept : List Closed} (hs : kept.Sublist os)
    {pre : List Seg} {gs : List Cond} (h : Closed.tagGuardC k os kept pre = some gs)
    {R A : Attr} (hR : readPath pre R = some A)
    (hA : Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun _ => True) A) :
    gs.all (·.eval R) = true ↔
      Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun x => x.1 ∈ kept) A := by
  unfold Closed.tagGuardC at h
  have h' := Option.filter_eq_some_iff.mp h
  clear h
  obtain ⟨h, hd⟩ := h'
  obtain ⟨hall, hpw⟩ := Bool.and_eq_true _ _ ▸ hd
  have hpw := of_decide_eq_true hpw
  have hall := List.all_eq_true.mp hall
  -- an attribute at the tag: the path reads the entry at the name
  have hread : ∀ keys f (hk : k ∈ keys), A = .m keys f →
      readPath (pre ++ [.name k]) R = some (f ⟨k, hk⟩) := fun keys f hk hAm => by
    rw [readPath_append, hR, Option.bind_some, hAm, getSeg_name]
    exact MapOf.at_eq_some.mpr ⟨hk, rfl⟩
  cases hl : (kept.length == os.length)
  · rw [hl] at h
    simp only [cond_false] at h
    cases kept with
    | nil => exact nomatch h
    | cons y ys =>
      cases hy : y.tagC k with
      | none => simp only [hy] at h; exact nomatch h
      | some p =>
        obtain ⟨g, v⟩ := p
        simp only [hy] at h
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := tagsC_mem hvs
        simp only [List.all_cons, List.all_nil, Bool.and_true, Cond.eval]
        constructor
        · intro hc
          obtain ⟨⟨x, hx⟩, -, hxA⟩ := hA
          obtain ⟨⟨g1, v1⟩, hx1⟩ := Option.isSome_iff_exists.mp (hall x hx)
          obtain ⟨keys, f, hAm, hk, hin1⟩ := Closed.tagC_reads α hx1 hxA
          rw [hread keys f hk hAm] at hc
          obtain ⟨w, hw, hin⟩ := List.any_eq_true.mp hc
          obtain ⟨z, hz, hzw⟩ : ∃ z ∈ y :: ys, z.tagC k = some ⟨g, w⟩ := by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨y, List.mem_cons_self .., hy⟩
            · obtain ⟨z, hz, hzw⟩ := h2 w hw'
              exact ⟨z, List.mem_cons_of_mem _ hz, hzw⟩
          have hsame : z.tagC k = x.tagC k := by
            rw [hzw, hx1, inL_unique hin hin1]
          rcases pairwise_mem_or hpw (hs.subset hz) hx with rfl | hne | hne
          · exact ⟨⟨z, hx⟩, hz, hxA⟩
          · exact absurd hsame hne
          · exact absurd hsame.symm hne
        · rintro ⟨⟨x, hx⟩, hxk, hxA⟩
          obtain ⟨⟨g1, v1⟩, hx1⟩ := Option.isSome_iff_exists.mp (hall x hx)
          obtain ⟨keys, f, hAm, hk, hin1⟩ := Closed.tagC_reads α hx1 hxA
          rw [hread keys f hk hAm]
          obtain ⟨w, hw, hxw⟩ : ∃ w ∈ v :: vs, x.tagC k = some ⟨g, w⟩ := by
            rcases List.mem_cons.mp hxk with rfl | hxk'
            · exact ⟨v, List.mem_cons_self .., hy⟩
            · obtain ⟨w, hw, hxw⟩ := h1 x hxk'
              exact ⟨w, List.mem_cons_of_mem _ hw, hxw⟩
          rw [hxw] at hx1
          cases hx1
          exact List.any_eq_true.mpr ⟨w, hw, hin1⟩
  · rw [hl] at h
    simp only [cond_true, Option.some.injEq] at h
    subst h
    have heq : kept = os := hs.eq_of_length (beq_iff_eq.mp hl)
    subst heq
    simp only [List.all_nil, true_iff]
    obtain ⟨x, -, hxA⟩ := hA
    exact ⟨x, x.2, hxA⟩

end Exact

/-! ## The guard of a narrowing -/

/-- **Whether a narrowing keeps an option**: `narrowC` at the host orientation, before the option is
    rooted. -/
def Closed.narrowKeepsC (φ x : Closed) : Bool :=
  !Alg.Scoped.decG (Alg.Scoped.viewSys φ.scope.graph .host)
    (Alg.Scoped.viewSys x.scope.graph .host) (Alg.Scoped.fuel φ.N x.N) [] (.leaf φ.root)
    (.leaf x.root)

/-- **The options that a narrowing keeps**, as closed options. -/
def Closed.narrowKeptC (φ : Closed) (os : List Closed) : List Closed :=
  os.filter φ.narrowKeepsC

/-- The kept options, rooted, are the options that `narrowC` keeps. -/
theorem Closed.narrowKeptC_rooted (φ : Closed) (os : List Closed) :
    (φ.narrowKeptC os).map Closed.rooted =
      Alg.Scoped.narrowC (S := dynSyn) .host φ.rooted (os.map Closed.rooted) := by
  unfold Closed.narrowKeptC Closed.narrowKeepsC Alg.Scoped.narrowC
  rw [List.filter_map]
  rfl

/-! ## The certificate of a guard

The guard of a selection is `preS o K` of `Alg/Select.lean`: the items of the kept options. The host
states the guard as a precondition. The certificate reads the precondition on each option: it holds
on each item of each kept option, and on no item of a dropped option. On an attribute that the union
reads, the precondition then holds exactly where a kept option reads the attribute.

The certificate reads a precondition on the items of an option as two bits: whether it can hold, and
whether it can fail. The bits of a condition read the stored view of the option, as `termPreAt` does.
A bit that the stored view does not decide is `true`. An option that stores no item gives
`(false, false)`, so it meets each certificate. -/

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

/-- The bits of a union: a precondition can hold, or fail, on an item of one of the parts. -/
def bitsJoin (x y : Bool × Bool) : Bool × Bool := (x.1 || y.1, x.2 || y.2)

/-- One member that each of a list of members is, where the list is not empty. -/
def oneMember : List (Option Member) → Option Member
  | [] => none
  | m :: ms => bif ms.all (· == m) then m else none

section Bits
variable {N : Nat}

/-- **The member that the stored view of a graph term stores**, where one member holds. `k` answers
    an entry. -/
def memAt (k : Fin N → Option Member) : Alg.Scoped.Graph dynSig N → Option Member
  | .leaf j => k j
  | .node (.prim (.base g)) _ => some g.member
  | .node (.prim (.literal g _)) _ => some g.member
  | .node (.held s _ _) a => bif s then memAt k (a false) else memAt k (a true)
  | .node (.refine _ _) a => memAt k (a ())
  | .node (.legacy _) a => oneMember [memAt k (a true), memAt k (a false)]
  | .node (.union _) a => oneMember (List.ofFn fun p => memAt k (a p))
  | .node (.obj _ _ _) _ => some .M
  | .node (.list _ _ _) _ => some .L
  | .node .set a => (memAt k (a ())).bind setMember
  | _ => none

/-- **The bits of a test at a path below a graph term**, on each attribute that the stored view of
    the term reads. `km` and `kv` answer an entry. -/
def bitsAt (km : Fin N → Option Member) (kv : Fin N → List Seg → Test → Bool × Bool) :
    Alg.Scoped.Graph dynSig N → List Seg → Test → Bool × Bool
  | .leaf j, π, t => kv j π t
  | .node .never _, _, _ => (false, false)
  | .node (.held s _ _) a, π, t => bif s then bitsAt km kv (a false) π t else bitsAt km kv (a true) π t
  | .node (.refine _ _) a, π, t => bitsAt km kv (a ()) π t
  | .node (.legacy _) a, π, t => bitsJoin (bitsAt km kv (a true) π t) (bitsAt km kv (a false) π t)
  | .node (.union _) a, π, t =>
      (List.ofFn fun p => bitsAt km kv (a p) π t).foldr bitsJoin (false, false)
  | .node (.obj fs md s) a, .name n :: π, t =>
      if h : n ∈ fs then
        match md ⟨n, h⟩ with
        | .req => bitsAt km kv (a (.inl ⟨n, h⟩)) π t
        | _ => ((bitsAt km kv (a (.inl ⟨n, h⟩)) π t).1, true)
      else (s.val == 1, true)
  | _, [], .exists => (true, false)
  | .node (.prim (.literal g v)) _, [], .in k x xs =>
      let b := (x :: xs).any fun y => inL k y (g.prism.into v)
      (b, !b)
  | t, [], .in k _ _ =>
      match memAt km t with
      | some m => bif m == k.member then (true, true) else (false, true)
      | none => (true, true)
  | t, [], .type m =>
      match memAt km t with
      | some m' => (m' == m, m' != m)
      | none => (true, true)
  | t, .name _ :: _, _ =>
      match memAt km t with
      | some m => bif m == .M then (true, true) else (false, true)
      | none => (true, true)
  | _, _, _ => (true, true)

/-- The bits of a test at a path below a graph term, with a bound on the unfoldings of an entry. -/
def bitsG (sys : Fin N → Alg.Scoped.Graph dynSig N) (n : Nat) (t : Alg.Scoped.Graph dynSig N) :
    Option Member × (List Seg → Test → Bool × Bool) :=
  Alg.Scoped.unfolding sys (fun _ => (none, fun _ _ => (true, true)))
    (fun k t => (memAt (fun j => (k j).1) t, bitsAt (fun j => (k j).1) (fun j => (k j).2) t)) n t

end Bits

/-- **The bits of a precondition**, from the bits of each condition: whether it can hold, and
    whether it can fail. -/
def Pre.bits (v : Cond → Bool × Bool) : Pre → Bool × Bool
  | .cond c => v c
  | .not p => let r := p.bits v; (r.2, r.1)
  | .or p q => let a := p.bits v; let b := q.bits v; (a.1 || b.1, a.2 && b.2)
  | .and p q => let a := p.bits v; let b := q.bits v; (a.1 && b.1, a.2 || b.2)
  | .bot => (false, true)

section Members
variable {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N)

/-- **The members of the stored union at a graph term**: the options of each union, through an
    entry, a `held` and a `legacy`. A precondition evaluates on one item, so the certificate reads the
    bits of the whole precondition on each member, and joins the bits over the members after the
    evaluation. A join of the bits of each condition before the evaluation loses the correlation of
    two conditions on one item. -/
def membersAt : Nat → Alg.Scoped.Graph dynSig N → List (Alg.Scoped.Graph dynSig N)
  | 0, t => [t]
  | n + 1, .leaf j => membersAt n (sys j)
  | n + 1, .node (.held s _ _) a => bif s then membersAt n (a false) else membersAt n (a true)
  | n + 1, .node (.legacy _) a => membersAt n (a true) ++ membersAt n (a false)
  | n + 1, .node (.union _) a => (List.ofFn fun p => membersAt n (a p)).flatten
  | _ + 1, .node .never _ => []
  | _ + 1, t => [t]

/-- The primitive of a member, where the member is a primitive. -/
def primOf : Alg.Scoped.Graph dynSig N → Option Ground
  | .node (.prim g) _ => some g
  | _ => none

end Members

/-- **A kept primitive covers a dropped primitive**: each value of the dropped primitive is a value
    of the kept primitive. -/
def groundCovers : Ground → Ground → Bool
  | .base k, .base k' => decide (k = k')
  | .base k, .literal k' y => inBase k (k'.prism.into y)
  | .literal k x, .literal k' y => inL k x (k'.prism.into y)
  | .literal _ _, .base _ => false

/-- The members of the stored union of a closed option. -/
def Closed.membersC (x : Closed) : List (Alg.Scoped.Graph dynSig x.N) :=
  membersAt x.scope.graph (x.N + 1) (x.scope.graph x.root)

/-- **The bits of a condition on the items of a member** of an option, whose attribute at the path
    `pre` is the root of the option. -/
def Closed.condBits (x : Closed) (t : Alg.Scoped.Graph dynSig x.N) (pre : List Seg) (c : Cond) :
    Bool × Bool :=
  match segsAfter pre c.path with
  | some π => (bitsG x.scope.graph (x.N + 1) t).2 π c.test
  | none => (true, true)

/-- **The certificate of a guard**: the conjunction `gs` holds on each item of each member of each
    option that `keep` keeps. On a member of another option, the conjunction holds on no item, or a
    primitive member of a kept option covers the member. An item of a covered member is an item of a
    kept option, so the guard holds there by the exactness of the guard. -/
def Closed.certC (os : List Closed) (keep : Closed → Bool) (pre : List Seg) (gs : List Pre) : Bool :=
  let kept := (os.filter keep).flatMap fun x => x.membersC.filterMap primOf
  os.all fun x => x.membersC.all fun t =>
    let canHold := gs.all fun g => (g.bits (x.condBits t pre)).1
    let canFail := gs.any fun g => (g.bits (x.condBits t pre)).2
    bif keep x then !canFail
    else !canHold || (primOf t).any fun d => kept.any fun k => groundCovers k d

end Calculus
