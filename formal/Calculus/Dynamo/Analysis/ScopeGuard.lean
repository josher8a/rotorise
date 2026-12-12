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

A union with no tag has no such statement. The guard of a narrowing there is the precondition of
the clause, where the clause excludes each dropped option (`guardedC`). That guard holds on no item
of a dropped option, and it can refuse an item of a kept option: it is sound, and it is not exact.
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

/-- **The options that a narrowing keeps**, as closed options: `narrowC` at the host orientation,
    before the options are rooted. -/
def Closed.narrowKeptC (φ : Closed) (os : List Closed) : List Closed :=
  os.filter fun x => !Alg.Scoped.decG (Alg.Scoped.viewSys φ.scope.graph .host)
    (Alg.Scoped.viewSys x.scope.graph .host) (Alg.Scoped.fuel φ.N x.N) [] (.leaf φ.root)
    (.leaf x.root)

/-- The kept options, rooted, are the options that `narrowC` keeps. -/
theorem Closed.narrowKeptC_rooted (φ : Closed) (os : List Closed) :
    (φ.narrowKeptC os).map Closed.rooted =
      Alg.Scoped.narrowC (S := dynSyn) .host φ.rooted (os.map Closed.rooted) := by
  unfold Closed.narrowKeptC Alg.Scoped.narrowC
  rw [List.filter_map]
  rfl

/-- **The guard of a narrowing at a union.** A narrowing that keeps each option needs no guard. The
    tag is the first key of the union that dissects the options, and the union takes the tag guard
    of the kept options there. The keys of a compound dissection tell the options apart together, so
    one key can repeat a tag. A union with no such key takes the precondition of the clause, where
    the clause excludes each dropped option. -/
def Closed.narrowGuardC (os : List Closed) (φ : Closed) (keys : List String) (pre : List Seg) :
    Option (List Cond) :=
  bif (φ.narrowKeptC os).length == os.length then some [] else
  (keys.find? fun k => Closed.dissects k os).elim
    ((φ.preconditionOfC pre).filter fun _ =>
      Alg.Scoped.guardedC (S := dynSyn) φ.rooted (os.map Closed.rooted))
    fun k => Closed.tagGuardC k os (φ.narrowKeptC os) pre

end Calculus
