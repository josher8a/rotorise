import Calculus.Lang.ScopeBelow
import Calculus.Lang.ScopePath
import Calculus.Alg.Guard

/-!
# The guard of a selection over a signature, with a printer of the target

The guard of a selection is `preS o K` of `Alg/Select.lean`. A target states a guard as a formula of
the free Boolean algebra `F` over its atoms (`Cnd`: an atom at a path). The certificate and the
precondition walk the graph of a rooted codec over any signature, and they read the atoms only through
the printer of the target (`Printer`): the print of each domain that the walk states, exact, and the
bits of one atom on the values of a ground or of a member, sound. A target is an instance: it supplies a
printer, and each theorem below holds there with no new proof.

* `certC` checks a guard on each member of the stored union of each option, with the cover of a member
  as a parameter (`CoverSound`). On a value that the union reads, a guard that meets the certificate
  holds exactly where a kept option reads the value (`certC_exact`).
* `Rooted.preconditionOf` prints the precondition of a rooted clause at a path, or refuses. The
  precondition holds on an item exactly where the stored view of the clause admits the value at the
  path (`Rooted.preconditionOf_exact`).
-/

namespace Calculus.Alg.Scoped

variable {S : Syn} [Sem S]

/-- **A ground reads only values of its member**: the read of a lawful ground writes back the value. -/
theorem ground_read_mem (g : S.Ground) {A : S.V} (h : ((Mean.ground (B := S.sig) g).p A).isSome = true) :
    (Mean.ground (B := S.sig) g).μ = some (Mean.mem A) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  have he := (Mean.lawful_ground (B := S.sig) g).canon ht
  have hμ := Mean.mem_ground g t (by rw [he]; rfl)
  rw [hμ, (Mean.lawful_ground (B := S.sig) g).writes hμ he]

/-! ## The walk of the stored view -/

def oneMember : List (Option S.M) → Option S.M
  | [] => none
  | m :: ms => bif ms.all (· == m) then m else none

def bitsJoin (x y : Bool × Bool) : Bool × Bool := (x.1 || y.1, x.2 || y.2)

section Bits
variable {N : Nat}

/-- The member that the stored view of a graph term stores, where one member holds. -/
def memAt (k : Fin N → Option S.M) : Graph S.sig N → Option S.M
  | .leaf j => k j
  | .node (.prim g) _ => (Mean.ground (B := S.sig) g).μ
  | .node (.held s _ _) a => bif s then memAt k (a false) else memAt k (a true)
  | .node (.refine _ _) a => memAt k (a ())
  | .node (.legacy) a => oneMember [memAt k (a true), memAt k (a false)]
  | .node (.union _) a => oneMember (List.ofFn fun p => memAt k (a p))
  | .node (.obj _ _ _) _ => (Mean.map (B := S.sig)).map (·.μ)
  | .node (.list _ _ _) _ => (Mean.list (B := S.sig)).map (·.μ)
  | .node .set a => match Mean.set (B := S.sig) with
    | some L => (memAt k (a ())).bind L.member
    | none => none
  | _ => none

/-- Whether a member is the member of the map former. -/
def mapMem (m : S.M) : Bool :=
  match Mean.map (B := S.sig) with
  | some F => m == F.μ
  | none => false


end Bits

/-! ### The stored view -/

section Stored
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- The stored view of a graph term, read at the entries `e`. -/
abbrev storedAt (t : Graph S.sig N) : Mean.C S.sig :=
  (viewG sys .dual t).interp (TStep τ) e

/-- The stored view of a refinement reads only what the stored view of its body reads. -/
theorem storedAt_refine {p pA} {a : (TOp.refine (B := S.sig) p pA).Pos → Graph S.sig N} {A : S.V}
    (h : ((storedAt τ sys e (.node (.refine p pA) a)).p A).isSome = true) :
    ((storedAt τ sys e (a ())).p A).isSome = true := by
  unfold storedAt at h ⊢
  simp only [viewG] at h
  split at h
  all_goals
    change ((refine2 _ _ _).p A).isSome = true at h
    rw [refine2_p_isSome, Bool.and_eq_true] at h
    have hg := h.2
    unfold gate at hg
    split at hg
    · next y hy => rw [hy]; rfl
    · exact nomatch hg

/-- The stored view of `never` reads no value. -/
theorem storedAt_never {a : (TOp.never (B := S.sig)).Pos → Graph S.sig N} {A : S.V}
    (h : ((storedAt τ sys e (.node .never a)).p A).isSome = true) : False := by
  change ((Codec.empty).p A).isSome = true at h
  exact nomatch h

/-- The stored view of a union reads a value where the stored view of one option reads it. -/
theorem storedAt_union (m : Nat) (a : Fin m → Graph S.sig N) (A : S.V) :
    ((storedAt τ sys e (.node (.union m) a)).p A).isSome =
      (List.ofFn a).any fun t => ((storedAt τ sys e t).p A).isSome := by
  refine Bool.eq_iff_iff.mpr ((select_isSome_attempt _ _ _).trans ?_)
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨a p, List.mem_ofFn.mpr ⟨p, rfl⟩, hv⟩
  · rintro ⟨t, ht, hv⟩
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨_, List.mem_ofFn.mpr ⟨p, rfl⟩, hv⟩

/-- The stored view of an object reads only values of the map member. -/
theorem storedAt_obj_member {fs md s} {a : (TOp.obj (B := S.sig) fs md s).Pos → Graph S.sig N}
    {A : S.V} (h : ((storedAt τ sys e (.node (.obj fs md s) a)).p A).isSome = true) :
    ∃ F, Mean.map (B := S.sig) = some F ∧ Mean.mem A = F.μ := by
  change ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (md x)) s)
    (fun p => storedAt τ sys e (a p))).p A).isSome = true at h
  cases hF : Mean.map (B := S.sig) with
  | none => simp only [TOp.run, hF] at h; exact nomatch h
  | some F =>
    simp only [TOp.run, hF] at h
    obtain ⟨m, hm, -⟩ := (object_readable (sM := F.toSummand)).mp h
    exact ⟨F, rfl, Summand.member_of_out (s := F.toSummand) (by rw [hm]; rfl)⟩

/-- The stored view of a list reads only values of the list member. -/
theorem storedAt_list_member {n sp m'} {a : (TOp.list (B := S.sig) n sp m').Pos → Graph S.sig N}
    {A : S.V} (h : ((storedAt τ sys e (.node (.list n sp m') a)).p A).isSome = true) :
    ∃ L, Mean.list (B := S.sig) = some L ∧ Mean.mem A = L.μ := by
  change ((TOp.run τ (.list n sp m') (fun p => storedAt τ sys e (a p))).p A).isSome = true at h
  cases hL : Mean.list (B := S.sig) with
  | none => simp only [TOp.run, hL] at h; exact nomatch h
  | some L =>
    simp only [TOp.run, hL] at h
    obtain ⟨xs, -, hxs, -⟩ := (listCodec_p_isSome (sL := L.toSummand)).mp h
    exact ⟨L, rfl, Summand.member_of_out (s := L.toSummand) (by rw [hxs]; rfl)⟩

/-- The read of a lifted set, as the write of the lift of the converse codec. -/
def conv (c : Mean.C S.sig) : Mean.C S.sig := { c with f := fun o => c.f o.op }

/-- **The stored view of a set reads only values of the set member** of the member of its element,
    by `SetF.mem_lift` at the converse codec. -/
theorem storedAt_set_member {a : (TOp.set (B := S.sig)).Pos → Graph S.sig N} {m mS : S.M}
    (hm : ∀ A, ((storedAt τ sys e (a ())).p A).isSome = true → Mean.mem A = m) {A : S.V}
    {L : SetF S.V S.M Mean.mem Mean.d} (hL : Mean.set (B := S.sig) = some L) (hmS : L.member m = some mS)
    (h : ((storedAt τ sys e (.node .set a)).p A).isSome = true) : Mean.mem A = mS := by
  change ((TOp.run τ .set (fun p => storedAt τ sys e (a p))).p A).isSome = true at h
  simp only [TOp.run, hL] at h
  have hc : ((L.lift (conv (storedAt τ sys e (a ())))).e A).isSome = true := by
    change ((L.lift _).f Orient.host A).isSome = true
    change ((L.lift _).f Orient.dual A).isSome = true at h
    rw [L.lift_f]; rw [L.lift_f] at h; exact h
  exact L.mem_lift hmS (fun v hv => hm v hv) A hc

end Stored


/-- `oneMember` names a member that each listed member is. -/
theorem oneMember_mem : ∀ {ms : List (Option S.M)} {m : S.M}, oneMember ms = some m →
    ∀ x ∈ ms, x = some m
  | [], _, h => nomatch h
  | x :: ms, m, h => by
      simp only [oneMember] at h
      cases hall : ms.all (· == x) with
      | false => rw [hall] at h; exact nomatch h
      | true =>
        rw [hall] at h
        simp only [cond_true] at h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · have := List.all_eq_true.mp hall y hy
          rw [beq_iff_eq] at this; rw [this, h]

section MemSound
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- **`memAt` is sound**, from the fields of `Mean` alone. -/
theorem memAt_sound {km : Fin N → Option S.M}
    (hk : ∀ j m, km j = some m → ∀ A, ((storedAt τ sys e (.leaf j)).p A).isSome = true →
      Mean.mem A = m) :
    ∀ (t : Graph S.sig N) {m : S.M}, memAt km t = some m →
      ∀ A, ((storedAt τ sys e t).p A).isSome = true → Mean.mem A = m
  | .leaf j, _, h, A, hA => hk j _ h A hA
  | .node (.prim g) _, m, h, A, hA =>
      Option.some.inj ((ground_read_mem g hA).symm.trans h)
  | .node (.held false _ _) a, _, h, A, hA => memAt_sound hk (a true) h A hA
  | .node (.held true _ _) a, _, h, A, hA => memAt_sound hk (a false) h A hA
  | .node (.refine p pA) a, m, h, A, hA =>
      memAt_sound hk (a ()) h A (storedAt_refine τ sys e hA)
  | .node (.legacy) a, m, h, A, hA => by
      have hu := storedAt_union τ sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      have hA' : ((storedAt τ sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨t, ht, htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      have hm := oneMember_mem h
      cases hd : decide (p = 0)
      · rw [hd] at htA; exact memAt_sound hk (a false) (hm _ (by simp)) A htA
      · rw [hd] at htA; exact memAt_sound hk (a true) (hm _ (by simp)) A htA
  | .node (.union n) a, m, h, A, hA => by
      have hu := storedAt_union τ sys e n a A
      have hA' : ((storedAt τ sys e (.node (.union n) a)).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨t, ht, htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      exact memAt_sound hk (a p) (oneMember_mem h _ (List.mem_ofFn.mpr ⟨p, rfl⟩)) A htA
  | .node (.obj _ _ _) _, m, h, A, hA => by
      obtain ⟨F, hF, hm⟩ := storedAt_obj_member τ sys e hA
      simp only [memAt, hF, Option.map_some, Option.some.injEq] at h
      rw [hm, h]
  | .node (.list _ _ _) _, m, h, A, hA => by
      obtain ⟨L, hL, hm⟩ := storedAt_list_member τ sys e hA
      simp only [memAt, hL, Option.map_some, Option.some.injEq] at h
      rw [hm, h]
  | .node .set a, m, h, A, hA => by
      cases hL : Mean.set (B := S.sig) with
      | none => simp only [memAt, hL] at h; exact nomatch h
      | some L =>
        simp only [memAt, hL] at h
        obtain ⟨m0, h0, hs⟩ := Option.bind_eq_some_iff.mp h
        exact storedAt_set_member τ sys e (memAt_sound hk (a ()) h0) hL hs hA
  | .node .opaq _, _, h, _, _ | .node .never _, _, h, _, _ => nomatch h

end MemSound

/-! ### The soundness of one atom -/


/-- The join of a list of bits is sound where one element is sound. -/
theorem foldr_bitsJoin : ∀ l : List (Bool × Bool),
    l.foldr bitsJoin (false, false) = (l.any (·.1), l.any (·.2))
  | [] => rfl
  | b :: l => by simp only [List.foldr, foldr_bitsJoin l, List.any_cons]; rfl

/-! ### The object rows -/

/-- The codec of a field is the codec that the field carries. -/
theorem mkField_codec (m : SlotMode S.sig) (c : Mean.C S.sig) : (mkField (B := S.sig) m c).codec = c := by
  cases m <;> rfl

section Entry
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- **The stored view of an object reads a map**, over the signature. -/
theorem storedAt_obj_entry {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2}
    {a : (TOp.obj fs md s).Pos → Graph S.sig N} {A : S.V}
    (h : ((storedAt τ sys e (.node (.obj fs md s) a)).p A).isSome = true) :
    ∃ F keys g, Mean.map (B := S.sig) = some F ∧ F.p.out A = some ⟨keys, g⟩ ∧ ∀ n : String,
      (∀ (hf : n ∈ fs) (hk : n ∈ keys),
        ((storedAt τ sys e (a (.inl ⟨n, hf⟩))).p (g ⟨n, hk⟩)).isSome = true) ∧
      (∀ hf : n ∈ fs, md ⟨n, hf⟩ = .req → n ∈ keys) ∧
      (n ∉ fs → s.val = 0 → n ∉ keys) := by
  change ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (md x)) s)
    (fun p => storedAt τ sys e (a p))).p A).isSome = true at h
  cases hF : Mean.map (B := S.sig) with
  | none => simp only [TOp.run, hF] at h; exact nomatch h
  | some F =>
  simp only [TOp.run, hF] at h
  obtain ⟨⟨keys, g⟩, hm, hr⟩ := (object_readable (sM := F.toSummand)).mp h
  refine ⟨F, keys, g, rfl, hm, fun n => ⟨fun hf hk => ?_, fun hf hreq => ?_, fun hf hs hk => ?_⟩⟩
  · have hl := objAt_isSome_all.mp hr n
    rw [MapOf.at_eq_some.mpr ⟨hk, rfl⟩] at hl
    simp only [liftTable, Option.isSome_map, entryCodec,
      MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨n, hf⟩, Option.bind_some] at hl
    rw [mkField_codec] at hl
    exact hl
  · refine Decidable.byContradiction fun hk => ?_
    have hl := objAt_isSome_all.mp hr n
    rw [MapOf.at_none hk] at hl
    simp only [liftTable, MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨n, hf⟩] at hl
    simp only [hreq] at hl
    exact nomatch hl
  · have hl := objAt_isSome_all.mp hr n
    rw [MapOf.at_eq_some.mpr ⟨hk, rfl⟩] at hl
    revert hl
    match s, hs with
    | ⟨0, _⟩, _ =>
      intro hl
      simp only [liftTable, Option.isSome_map, entryCodec,
        MapOf.at_none (m := ⟨fs, _⟩) hf] at hl
      exact nomatch hl
    | ⟨1, _⟩, hs => exact nomatch hs

end Entry


/-! ### The fuel: an entry reads its body at a fixed point of the stored view -/

/-- The members of the stored union at a graph term. -/
def membersAt {N : Nat} (sys : Fin N → Graph S.sig N) : Nat → Graph S.sig N → List (Graph S.sig N)
  | 0, t => [t]
  | n + 1, .leaf j => membersAt sys n (sys j)
  | n + 1, .node (.held s _ _) a => bif s then membersAt sys n (a false) else membersAt sys n (a true)
  | n + 1, .node (.legacy) a => membersAt sys n (a true) ++ membersAt sys n (a false)
  | n + 1, .node (.union _) a => (List.ofFn fun p => membersAt sys n (a p)).flatten
  | _ + 1, .node .never _ => []
  | _ + 1, t => [t]

section Fuel
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)
  (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f)
include hfix

/-- The stored view of an entry reads where the stored view of its body reads, at the fixed point. -/
theorem storedAt_leaf (j : Fin N) (A : S.V) :
    ((storedAt τ sys e (.leaf j)).p A).isSome = ((storedAt τ sys e (sys j)).p A).isSome := by
  show ((e j).f .dual A).isSome = _
  rw [hfix j]

/-- **The members cover the stored view**: each value that the stored view of a term reads is read by
    the stored view of one member. -/
theorem membersAt_cover : ∀ (n : Nat) (t : Graph S.sig N) (A : S.V),
    ((storedAt τ sys e t).p A).isSome = true →
      ∃ u ∈ membersAt sys n t, ((storedAt τ sys e u).p A).isSome = true
  | 0, t, _, hA => ⟨t, List.mem_singleton_self _, hA⟩
  | n + 1, .leaf j, A, hA =>
      membersAt_cover n (sys j) A ((storedAt_leaf τ sys e hfix j A).symm.trans hA)
  | n + 1, .node (.held false _ _) a, A, hA => membersAt_cover n (a true) A hA
  | n + 1, .node (.held true _ _) a, A, hA => membersAt_cover n (a false) A hA
  | n + 1, .node (.legacy) a, A, hA => by
      have hu := storedAt_union τ sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      have hA' : ((storedAt τ sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨u, hu', htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      show ∃ u ∈ membersAt sys n (a true) ++ membersAt sys n (a false), _
      cases hd : decide (p = 0)
      · rw [hd] at htA
        obtain ⟨w, hw, hwA⟩ := membersAt_cover n (a false) A htA
        exact ⟨w, List.mem_append_right _ hw, hwA⟩
      · rw [hd] at htA
        obtain ⟨w, hw, hwA⟩ := membersAt_cover n (a true) A htA
        exact ⟨w, List.mem_append_left _ hw, hwA⟩
  | n + 1, .node (.union m) a, A, hA => by
      have hu := storedAt_union τ sys e m a A
      have hA' : ((storedAt τ sys e (.node (.union m) a)).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨u, hu', htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      obtain ⟨w, hw, hwA⟩ := membersAt_cover n (a p) A htA
      exact ⟨w, List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨p, rfl⟩, hw⟩, hwA⟩
  | _ + 1, .node .never _, _, hA => (storedAt_never τ sys e hA).elim
  | _ + 1, .node (.prim _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.refine _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.obj _ _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.list _ _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node .set _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node .opaq _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩

end Fuel

/-! ### The variant of an object with a name required -/

def reqAt {fs : Finset String} (md : {x // x ∈ fs} → SlotMode S.sig) (n : String) :
    {x // x ∈ fs} → SlotMode S.sig :=
  fun x => if x.1 = n then .req else md x

/-- Where the stored view of an object reads a map that holds the name `n`, the object with `n`
    required reads the map. -/
theorem storedAt_reqAt (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
    (e : Fin N → Mean.C S.sig) {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2}
    {a : (TOp.obj fs md s).Pos → Graph S.sig N} {A : S.V} {F : MapA S.V S.M Mean.mem Mean.d}
    (hF : Mean.map (B := S.sig) = some F) {keys : Finset String}
    {g : {k // k ∈ keys} → S.V} (ho : F.p.out A = some ⟨keys, g⟩) {n : String} (hn : n ∈ keys)
    (h : ((storedAt τ sys e (.node (.obj fs md s) a)).p A).isSome = true) :
    ((storedAt τ sys e (.node (.obj fs (reqAt md n) s) a)).p A).isSome = true := by
  change ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (md x)) s)
    (fun p => storedAt τ sys e (a p))).p A).isSome = true at h
  change ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (reqAt md n x)) s)
    (fun p => storedAt τ sys e (a p))).p A).isSome = true
  simp only [TOp.run, hF] at h ⊢
  obtain ⟨m, hm, hr⟩ := (object_readable (sM := F.toSummand)).mp h
  refine (object_readable (sM := F.toSummand)).mpr ⟨m, hm, objAt_isSome_all.mpr fun k => ?_⟩
  have hl := objAt_isSome_all.mp hr k
  obtain rfl : (⟨keys, g⟩ : MapOf S.V) = m := Option.some.inj (ho.symm.trans hm)
  cases hv : ({ keys := keys, get := g } : MapOf S.V).at k with
  | some v =>
    rw [hv] at hl
    simp only [liftTable, Option.isSome_map] at hl ⊢
    rcases Decidable.em (k ∈ fs) with hf | hf
    · simp only [entryCodec, MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hf⟩, Option.bind_some] at hl ⊢
      rw [mkField_codec] at hl ⊢
      exact hl
    · simp only [entryCodec, MapOf.at_none (m := ⟨fs, _⟩) hf] at hl ⊢
      exact hl
  | none =>
    have hkn : k ≠ n := fun h => by
      subst h
      rw [MapOf.at_eq_some.mpr ⟨hn, rfl⟩] at hv
      exact nomatch hv
    rw [hv] at hl
    simp only [liftTable] at hl ⊢
    rcases Decidable.em (k ∈ fs) with hf | hf
    · rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hf⟩] at hl ⊢
      simp only [reqAt, if_neg hkn]
      exact hl
    · rw [MapOf.at_none (m := ⟨fs, _⟩) hf] at hl ⊢
      exact hl

section Cert
variable (τ : (s : Bool) → TableAt S.sig s)

/-- The members of the stored union of a rooted codec. -/
def Rooted.members (x : Rooted S.sig) : List (Graph S.sig x.N) :=
  membersAt x.d.graph (x.N + 1) (x.d.graph x.root)

/-- The stored view of a rooted codec at its root. -/
abbrev Rooted.stored (x : Rooted S.sig) (t : Graph S.sig x.N) : Mean.C S.sig :=
  storedAt τ x.d.graph (Closed.viewToG τ .dual x.d).e t

/-- A value that the meaning of a rooted codec reads is read by the stored view of its root term. -/
theorem Rooted.stored_of_meaning [TopLaws S] (x : Rooted S.sig) {A : S.V}
    (h : ((x.meaning τ).p A).isSome = true) :
    ((Rooted.stored τ x (x.d.graph x.root)).p A).isSome = true := by
  have hr : ((Closed.viewToG τ .dual x.d).e x.root).p A = (Rooted.stored τ x (x.d.graph x.root)).p A :=
    congrFun (congrFun ((Closed.viewToG τ .dual x.d).fix x.root) .dual) A
  rw [← hr]
  exact view_entries (S := S) (o := .dual) x.d _ x.root A (Nat.le_refl _) h

/-- A value that the meaning of a rooted codec reads is read by the stored view of one of its members.
    -/
theorem Rooted.member_stored [TopLaws S] (x : Rooted S.sig) {A : S.V} (h : ((x.meaning τ).p A).isSome = true) :
    ∃ t ∈ Rooted.members x, ((Rooted.stored τ x t).p A).isSome = true :=
  membersAt_cover τ x.d.graph _ (Closed.viewToG τ .dual x.d).fix (x.N + 1) _ A
    (Rooted.stored_of_meaning τ x h)

/-- **The rooted codec of one term**. -/
def Rooted.one (t : Term S.sig 1 0) : Rooted S.sig := ⟨1, fun i => match i with | ⟨0, _⟩ => t, 0⟩

/-- The empty closed object: the empty map. -/
def Rooted.empty : Rooted S.sig :=
  Rooted.one (Term.object ∅ (fun x => absurd x.2 (Finset.notMem_empty x.1)) none)

/-- **The empty closed object reads the empty map**, from the map former alone. -/
theorem Rooted.empty_reads {F : MapA S.V S.M Mean.mem Mean.d} (hF : Mean.map (B := S.sig) = some F)
    (g : {k // k ∈ (∅ : Finset String)} → S.V) :
    (((Rooted.empty (S := S)).meaning τ).p (F.p.into ⟨∅, g⟩)).isSome = true := by
  have hf := (Closed.toG τ (Rooted.empty (S := S)).d).fix (Rooted.empty (S := S)).root
  show (((Closed.toG τ (Rooted.empty (S := S)).d).e (Rooted.empty (S := S)).root).f .dual (F.p.into ⟨∅, g⟩)).isSome = true
  rw [hf]
  simp only [sysB, Closed.toG, Rooted.empty, Rooted.one, SSys.graph, Term.object, SFlat.inl, Flat.interp,
    TStep, TOp.run, hF]
  refine (object_readable (sM := F.toSummand)).mpr ⟨⟨∅, g⟩, F.p.out_into _, objAt_isSome_all.mpr fun k => ?_⟩
  rw [MapOf.at_none (m := ⟨∅, g⟩) (Finset.notMem_empty k)]
  simp only [liftTable]
  rw [MapOf.at_none (Finset.notMem_empty k)]
  rfl

/-- The ground that the stored view of a graph term is, where it is one. -/
def storedPrim {N : Nat} : Graph S.sig N → Option S.Ground
  | .node (.prim g) _ => some g
  | .node (.held s _ _) a => bif s then storedPrim (a false) else storedPrim (a true)
  | _ => none

/-- The stored view of a term whose stored view is one ground reads where the ground reads. -/
theorem storedPrim_reads {N : Nat} (sys : Fin N → Graph S.sig N) (e : Fin N → Mean.C S.sig) :
    ∀ {t : Graph S.sig N} {g : S.Ground}, storedPrim t = some g →
      ∀ A, ((storedAt τ sys e t).p A).isSome = ((Mean.ground (B := S.sig) g).p A).isSome
  | .node (.prim g') _, g, h, A => by
      simp only [storedPrim, Option.some.injEq] at h; subst h; rfl
  | .node (.held false _ _) a, _, h, A => storedPrim_reads sys e (t := a true) h A
  | .node (.held true _ _) a, _, h, A => storedPrim_reads sys e (t := a false) h A
  | .leaf _, _, h, _ | .node .opaq _, _, h, _ | .node .never _, _, h, _ | .node .set _, _, h, _
  | .node (.list _ _ _) _, _, h, _ | .node (.refine _ _) _, _, h, _ | .node (.legacy) _, _, h, _
  | .node (.obj _ _ _) _, _, h, _ | .node (.union _) _, _, h, _ => nomatch h

/-- The rooted codec of one ground. -/
def Rooted.prim (g : S.Ground) : Rooted S.sig := Rooted.one (Term.prim g)

/-- The rooted codec of one ground reads where the ground reads. -/
theorem Rooted.prim_reads (g : S.Ground) (A : S.V) :
    (((Rooted.prim (S := S) g).meaning τ).p A).isSome = ((Mean.ground (B := S.sig) g).p A).isSome := by
  have hf := (Closed.toG τ (Rooted.prim (S := S) g).d).fix (Rooted.prim (S := S) g).root
  show (((Closed.toG τ (Rooted.prim (S := S) g).d).e (Rooted.prim (S := S) g).root).f .dual A).isSome = _
  rw [hf]; rfl

/-- Whether a dropped member is a closed object whose items, but the empty map, hold a declared name
    at which the guard cannot hold. -/
def splitC {N : Nat} (canHold : Graph S.sig N → Bool) : Graph S.sig N → Bool
  | .node (.obj fs md s) a => s.val == 0 &&
      (keyPos fs).all fun n => !canHold (.node (.obj fs (reqAt md n.1) s) a)
  | _ => false

end Cert

/-! ## The printer of a target -/

/-- **The printer of a target**: the evaluator of an atom, the print of each domain that the walk
    states as atoms (exact), and the bits of one atom on the values of a ground or of a member
    (sound). A print returns `none` where the target has no atoms for the domain. -/
class Printer (S : Syn) [Sem S] (A : Type) extends Atoms S A where
  /-- (p) The values that a ground reads. -/
  ground : S.Ground → Option (List A)
  ground_exact : ∀ g as, ground g = some as → as ≠ [] ∧ ∀ v,
    as.all (eval · v) = ((Mean.ground (B := S.sig) g).p v).isSome
  /-- (p) The values that one of a list of grounds reads. -/
  union : List S.Ground → Option (List A)
  union_exact : ∀ gs as, union gs = some as → as ≠ [] ∧ ∀ v,
    as.all (eval · v) = gs.any fun g => ((Mean.ground (B := S.sig) g).p v).isSome
  /-- (p) Each value: presence at a path. -/
  present : Option A
  present_exact : ∀ a, present = some a → ∀ v, eval a v = true
  /-- (p) The values of the map former. -/
  map : Option (List A)
  map_exact : ∀ as, map = some as → as ≠ [] ∧ ∃ F, Mean.map (B := S.sig) = some F ∧
    ∀ v, as.all (eval · v) = (F.p.out v).isSome
  /-- (p) The values where a stored predicate holds. -/
  pred : S.sig.P true → Option (List A)
  pred_exact : ∀ p as, pred p = some as → ∀ v, as.all (eval · v) = Mean.eval true p v
  /-- (b) The bits of an atom on the values that a ground reads. -/
  onGround : S.Ground → A → Bool × Bool
  onGround_sound : ∀ g a v, ((Mean.ground (B := S.sig) g).p v).isSome = true →
    OK (onGround g a) (eval a v)
  /-- (b) The bits of an atom on the values of a member (`none`: any value). -/
  onMember : Option S.M → A → Bool × Bool
  onMember_sound : ∀ om a v, (∀ m, om = some m → Mean.mem v = m) → OK (onMember om a) (eval a v)

variable {A : Type} [Printer S A]

/-! ### The bits -/

/-- The bits of a path below a name, on the values of a member. -/
def nameBits : Option S.M → Bool × Bool
  | some m => bif mapMem (S := S) m then (true, true) else (false, true)
  | none => (true, true)

section Bits
variable {N : Nat}

/-- **The bits of an atom at a path below a graph term**, over any atoms. -/
def bitsAt (km : Fin N → Option S.M) (kv : Fin N → List Seg → A → Bool × Bool) :
    Graph S.sig N → List Seg → A → Bool × Bool
  | .leaf j, π, x => kv j π x
  | .node .never _, _, _ => (false, false)
  | .node (.held s _ _) a, π, x => bif s then bitsAt km kv (a false) π x else bitsAt km kv (a true) π x
  | .node (.refine _ _) a, π, x => bitsAt km kv (a ()) π x
  | .node (.legacy) a, π, x => bitsJoin (bitsAt km kv (a true) π x) (bitsAt km kv (a false) π x)
  | .node (.union _) a, π, x =>
      (List.ofFn fun p => bitsAt km kv (a p) π x).foldr bitsJoin (false, false)
  | .node (.obj fs md s) a, .name n :: π, x =>
      if h : n ∈ fs then
        match md ⟨n, h⟩ with
        | .req => bitsAt km kv (a (.inl ⟨n, h⟩)) π x
        | _ => ((bitsAt km kv (a (.inl ⟨n, h⟩)) π x).1, true)
      else (s.val == 1, true)
  | .node (.prim g) _, [], x => Printer.onGround (S := S) g x
  | t, [], x => Printer.onMember (S := S) (memAt km t) x
  | t, .name _ :: _, _ => nameBits (S := S) (memAt km t)
  | _, _, _ => (true, true)

end Bits

/-- The bits `(true, true)` claim nothing. -/
theorem ok_top {x : Bool} : OK (true, true) x := ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- The join of two pairs of bits is sound where one pair is sound. -/
theorem ok_join {x : Bool} {b1 b2 : Bool × Bool} (h : OK b1 x ∨ OK b2 x) : OK (bitsJoin b1 b2) x := by
  simp only [OK, bitsJoin, Bool.or_eq_false_iff] at h ⊢
  rcases h with h | h
  · exact ⟨fun h1 => h.1 h1.1, fun h2 => h.2 h2.1⟩
  · exact ⟨fun h1 => h.1 h1.2, fun h2 => h.2 h2.2⟩

/-- The bits of a path below a name: a value of a member other than the map member holds no name. -/
theorem ok_name {v : S.V} {mem : Option S.M} (hm : ∀ m, mem = some m → Mean.mem v = m)
    (n : String) (π : List Seg) (x : A) :
    OK (nameBits (S := S) mem) (Cnd.eval S ⟨.name n :: π, x⟩ v) := by
  cases mem with
  | none => exact ok_top
  | some m =>
    cases hb : mapMem (S := S) m with
    | true => simp only [nameBits, hb, cond_true]; exact ok_top
    | false =>
      simp only [nameBits, hb, cond_false]
      refine ⟨fun _ => ?_, fun h2 => (nomatch h2)⟩
      have hmA := hm m rfl
      unfold Cnd.eval
      simp only [readPath, getSeg]
      cases hF : Mean.map (B := S.sig) with
      | none => rfl
      | some F =>
        simp only [mapMem, hF, beq_eq_false_iff_ne, ne_eq] at hb
        cases ho : F.p.out v with
        | none => simp only [ho, Option.bind_none]
        | some y =>
          exact absurd (hmA.symm.trans (Summand.member_of_out (s := F.toSummand) (by rw [ho]; rfl))) hb

/-- A condition below a declared name reads the value of the name. -/
theorem eval_name_mem {F : MapA S.V S.M Mean.mem Mean.d} (hF : Mean.map (B := S.sig) = some F)
    {v : S.V} {keys : Finset String} {g : {k // k ∈ keys} → S.V}
    (ho : F.p.out v = some ⟨keys, g⟩) {n : String} {π : List Seg} {x : A} (hk : n ∈ keys) :
    Cnd.eval S ⟨.name n :: π, x⟩ v = Cnd.eval S ⟨π, x⟩ (g ⟨n, hk⟩) := by
  unfold Cnd.eval
  simp only [readPath, getSeg, hF, ho, Option.bind_some]
  rw [(MapOf.at_eq_some (m := ⟨keys, g⟩)).mpr ⟨hk, rfl⟩]
  rfl

/-- A condition below a name that the map does not hold is false. -/
theorem eval_name_none {F : MapA S.V S.M Mean.mem Mean.d} (hF : Mean.map (B := S.sig) = some F)
    {v : S.V} {keys : Finset String} {g : {k // k ∈ keys} → S.V}
    (ho : F.p.out v = some ⟨keys, g⟩) {n : String} {π : List Seg} {x : A} (hk : n ∉ keys) :
    Cnd.eval S ⟨.name n :: π, x⟩ v = false := by
  unfold Cnd.eval
  simp only [readPath, getSeg, hF, ho, Option.bind_some, MapOf.at_none (m := ⟨keys, g⟩) hk,
    Option.bind_none]

section BitsSound
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- **The bits are sound, over any atoms**: no row reads an atom; the printer answers each atom. -/
theorem bitsAt_sound {km : Fin N → Option S.M} {kv : Fin N → List Seg → A → Bool × Bool}
    (hkm : ∀ j m, km j = some m → ∀ v, ((storedAt τ sys e (.leaf j)).p v).isSome = true →
      Mean.mem v = m)
    (hkv : ∀ j v, ((storedAt τ sys e (.leaf j)).p v).isSome = true → ∀ π x,
      OK (kv j π x) (Cnd.eval S ⟨π, x⟩ v)) :
    ∀ (t : Graph S.sig N) (π : List Seg) (x : A) (v : S.V),
      ((storedAt τ sys e t).p v).isSome = true → OK (bitsAt km kv t π x) (Cnd.eval S ⟨π, x⟩ v)
  | .leaf j, π, x, v, hv => hkv j v hv π x
  | .node .never _, _, _, _, hv => (storedAt_never τ sys e hv).elim
  | .node (.held false _ _) a, π, x, v, hv => bitsAt_sound hkm hkv (a true) π x v hv
  | .node (.held true _ _) a, π, x, v, hv => bitsAt_sound hkm hkv (a false) π x v hv
  | .node (.refine _ _) a, π, x, v, hv =>
      bitsAt_sound hkm hkv (a ()) π x v (storedAt_refine τ sys e hv)
  | .node (.legacy) a, π, x, v, hv => by
      have hu := storedAt_union τ sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) v
      have hv' : ((storedAt τ sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p v).isSome = true := hv
      rw [hu, List.any_eq_true] at hv'
      obtain ⟨u, hu', htv⟩ := hv'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      show OK (bitsJoin (bitsAt km kv (a true) π x) (bitsAt km kv (a false) π x)) _
      cases hd : decide (p = 0)
      · rw [hd] at htv; exact ok_join (.inr (bitsAt_sound hkm hkv (a false) π x v htv))
      · rw [hd] at htv; exact ok_join (.inl (bitsAt_sound hkm hkv (a true) π x v htv))
  | .node (.union n) a, π, x, v, hv => by
      have hu := storedAt_union τ sys e n a v
      have hv' : ((storedAt τ sys e (.node (.union n) a)).p v).isSome = true := hv
      rw [hu, List.any_eq_true] at hv'
      obtain ⟨u, hu', htv⟩ := hv'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      have ih := bitsAt_sound hkm hkv (a p) π x v htv
      show OK ((List.ofFn fun p => bitsAt km kv (a p) π x).foldr bitsJoin (false, false)) _
      rw [foldr_bitsJoin]
      have hp : bitsAt km kv (a p) π x ∈ List.ofFn fun p => bitsAt km kv (a p) π x :=
        List.mem_ofFn.mpr ⟨p, rfl⟩
      refine ⟨fun h => ih.1 ?_, fun h => ih.2 ?_⟩
      · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h _ hp)
      · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h _ hp)
  | .node (.obj fs md s) a, .name n :: π, x, v, hv => by
      obtain ⟨F, keys, g, hF, ho, hent⟩ := storedAt_obj_entry τ sys e hv
      obtain ⟨hch, hreq, hcl⟩ := hent n
      show OK (if h : n ∈ fs then
        match md ⟨n, h⟩ with
        | .req => bitsAt km kv (a (.inl ⟨n, h⟩)) π x
        | _ => ((bitsAt km kv (a (.inl ⟨n, h⟩)) π x).1, true)
      else (s.val == 1, true)) _
      cases hf : decide (n ∈ fs) with
      | true =>
        have hf' := of_decide_eq_true hf
        rw [dif_pos hf']
        cases hm : md ⟨n, hf'⟩ with
        | req =>
          have hk := hreq hf' hm
          have ih := bitsAt_sound hkm hkv (a (.inl ⟨n, hf'⟩)) π x (g ⟨n, hk⟩) (hch hf' hk)
          rw [eval_name_mem hF ho hk]; exact ih
        | opt | fill _ =>
          refine ⟨fun h1 => ?_, fun h2 => (nomatch h2)⟩
          cases hk : decide (n ∈ keys) with
          | false => exact eval_name_none hF ho (of_decide_eq_false hk)
          | true =>
            have hk' := of_decide_eq_true hk
            rw [eval_name_mem hF ho hk']
            exact (bitsAt_sound hkm hkv (a (.inl ⟨n, hf'⟩)) π x (g ⟨n, hk'⟩) (hch hf' hk')).1 h1
      | false =>
        have hf' := of_decide_eq_false hf
        rw [dif_neg hf']
        refine ⟨fun h1 => ?_, fun h2 => (nomatch h2)⟩
        have hs : s.val = 0 := by
          obtain ⟨_ | _ | _, hlt⟩ := s
          · rfl
          · exact nomatch h1
          · omega
        exact eval_name_none hF ho (hcl hf' hs)
  | .node (.prim g) a, π, x, v, hv => by
      have hm := fun m (h : memAt km (.node (.prim g) a) = some m) => memAt_sound τ sys e hkm _ h v hv
      cases π with
      | nil => exact Printer.onGround_sound g x v hv
      | cons s π => cases s with
        | name n => exact ok_name hm n π x
        | pos _ => exact ok_top
  | .node (.obj fs md s) a, [], x, v, hv =>
      Printer.onMember_sound _ x v fun m h => memAt_sound τ sys e hkm _ h v hv
  | .node (.obj _ _ _) _, .pos _ :: _, _, _, _ => ok_top
  | .node (.list n sp m') a, π, x, v, hv => by
      have hm := fun m (h : memAt km (.node (.list n sp m') a) = some m) => memAt_sound τ sys e hkm _ h v hv
      cases π with
      | nil => exact Printer.onMember_sound _ x v hm
      | cons s π => cases s with
        | name n => exact ok_name hm n π x
        | pos _ => exact ok_top
  | .node .set a, π, x, v, hv => by
      have hm := fun m (h : memAt km (.node .set a) = some m) => memAt_sound τ sys e hkm _ h v hv
      cases π with
      | nil => exact Printer.onMember_sound _ x v hm
      | cons s π => cases s with
        | name n => exact ok_name hm n π x
        | pos _ => exact ok_top
  | .node .opaq a, π, x, v, hv => by
      have hm := fun m (h : memAt km (.node .opaq a) = some m) => memAt_sound τ sys e hkm _ h v hv
      cases π with
      | nil => exact Printer.onMember_sound _ x v hm
      | cons s π => cases s with
        | name n => exact ok_name hm n π x
        | pos _ => exact ok_top

end BitsSound

/-- The bits with a bound on the unfoldings of an entry. -/
def bitsG {N : Nat} (sys : Fin N → Graph S.sig N) (n : Nat) (t : Graph S.sig N) :
    Option S.M × (List Seg → A → Bool × Bool) :=
  unfolding sys (fun _ => (none, fun _ _ => (true, true)))
    (fun k t => (memAt (fun j => (k j).1) t, bitsAt (fun j => (k j).1) (fun j => (k j).2) t)) n t

section Fuel
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)
  (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f)
include hfix

/-- **The bits are sound at each bound**, where the entries are a fixed point of the stored view. -/
theorem bitsG_sound : ∀ (n : Nat) (t : Graph S.sig N),
    (∀ m, (bitsG (A := A) sys n t).1 = some m → ∀ v, ((storedAt τ sys e t).p v).isSome = true →
      Mean.mem v = m) ∧
      ∀ v, ((storedAt τ sys e t).p v).isSome = true → ∀ π x,
        OK ((bitsG (A := A) sys n t).2 π x) (Cnd.eval S ⟨π, x⟩ v)
  | 0, _ => ⟨fun _ h => (nomatch h), fun _ _ _ _ => ok_top⟩
  | n + 1, t => by
      have ih := fun j => bitsG_sound n (sys j)
      have hkm : ∀ j m, (bitsG (A := A) sys n (sys j)).1 = some m → ∀ v,
          ((storedAt τ sys e (.leaf j)).p v).isSome = true → Mean.mem v = m := fun j m h v hv =>
        (ih j).1 m h v ((storedAt_leaf τ sys e hfix j v).symm.trans hv)
      have hkv : ∀ j v, ((storedAt τ sys e (.leaf j)).p v).isSome = true → ∀ π x,
          OK ((bitsG (A := A) sys n (sys j)).2 π x) (Cnd.eval S ⟨π, x⟩ v) := fun j v hv =>
        (ih j).2 v ((storedAt_leaf τ sys e hfix j v).symm.trans hv)
      exact ⟨fun m h v hv => memAt_sound τ sys e hkm t h v hv,
        fun v hv π x => bitsAt_sound τ sys e hkm hkv t π x v hv⟩

end Fuel

/-! ### The certificate, with the cover as a parameter -/


/-- The bits of a condition on the items of a member, whose value at `pre` is the root. -/
def Rooted.condBits (x : Rooted S.sig) (t : Graph S.sig x.N) (pre : List Seg) (c : Cnd A) : Bool × Bool :=
  match segsAfter pre c.path with
  | some π => (bitsG x.d.graph (x.N + 1) t).2 π c.atom
  | none => (true, true)

/-- The bits of a condition on the values of a member are sound. -/
theorem Rooted.condBits_sound {x : Rooted S.sig} {t : Graph S.sig x.N} {pre : List Seg}
    {R v : S.V} (hR : readPath pre R = some v)
    (hb : ∀ π a, OK ((bitsG (A := A) x.d.graph (x.N + 1) t).2 π a) (Cnd.eval S ⟨π, a⟩ v)) (c : Cnd A) :
    OK (Rooted.condBits x t pre c) (c.eval S R) := by
  unfold Rooted.condBits
  cases hs : segsAfter pre c.path with
  | none => exact ok_top
  | some π =>
    have hc : c.eval S R = Cnd.eval S ⟨π, c.atom⟩ v := by
      unfold Cnd.eval
      rw [segsAfter_eq hs, readPath_append_all, hR, Option.bind_some]
    rw [hc]; exact hb π c.atom

/-- Whether a kept option reads each value that a cover reads. -/
def coverBy [LeafLe S.sig] (os : List (Rooted S.sig)) (keep : Rooted S.sig → Bool) : Option (Rooted S.sig) → Bool
  | some r => os.any fun o => keep o && belowAt .dual r.d r.root o.d o.root
  | none => false

/-- **The certificate of a guard, over any atoms**, with the cover of a member as a parameter: a
    rooted codec that reads each value that the member stores. -/
def certC [LeafLe S.sig] (cover : (x : Rooted S.sig) → Graph S.sig x.N → Option (Rooted S.sig))
    (os : List (Rooted S.sig)) (keep : Rooted S.sig → Bool) (pre : List Seg) (gs : List (F (Cnd A))) :
    Bool :=
  os.all fun x =>
    let canHold := fun t => gs.all fun g => (g.bits (Rooted.condBits x t pre)).1
    let canFail := fun t => gs.any fun g => (g.bits (Rooted.condBits x t pre)).2
    bif keep x then (Rooted.members x).all fun t => !canFail t
    else (Rooted.members x).all (fun t => !canHold t ||
        (splitC canHold t && os.any fun k => keep k &&
          belowAt .dual (Rooted.empty (S := S)).d (Rooted.empty (S := S)).root k.d k.root) ||
        coverBy os keep (cover x t)) ||
      os.any fun k => keep k && belowAt .dual x.d x.root k.d k.root

/-- The cover of a member by a ground that a filter admits. -/
def primFilter (f : S.Ground → Bool) (x : Rooted S.sig) (t : Graph S.sig x.N) : Option (Rooted S.sig) :=
  (storedPrim t).bind fun g => bif f g then some (Rooted.prim g) else none

/-- A cover is sound where the cover reads each value that the member stores. -/
def CoverSound (τ : (s : Bool) → TableAt S.sig s)
    (cover : (x : Rooted S.sig) → Graph S.sig x.N → Option (Rooted S.sig)) : Prop :=
  ∀ x t r, cover x t = some r → ∀ v, ((Rooted.stored τ x t).p v).isSome = true →
    ((r.meaning τ).p v).isSome = true

/-- **Each filter of the ground cover is sound**, by the stored view of a ground alone. -/
theorem primFilter_sound (τ : (s : Bool) → TableAt S.sig s) (f : S.Ground → Bool) :
    CoverSound τ (primFilter (S := S) f) := by
  intro x t r h v hv
  unfold primFilter at h
  cases hs : storedPrim t with
  | none => rw [hs] at h; exact nomatch h
  | some g =>
    rw [hs, Option.bind_some] at h
    cases hf : f g with
    | false => rw [hf] at h; exact nomatch h
    | true =>
      rw [hf] at h
      cases h
      exact (Rooted.prim_reads τ g v).trans ((storedPrim_reads τ _ _ hs v) ▸ hv)

/-- **The guard is exact, over any atoms**: the order laws at the dual, the soundness of the cover,
    and the laws of the printer. -/
theorem certC_exact [LeafLe S.sig] (τ : (s : Bool) → TableAt S.sig s) (slaws : SLaws S .dual)
    {cover : (x : Rooted S.sig) → Graph S.sig x.N → Option (Rooted S.sig)} (hcov : CoverSound τ cover)
    {os : List (Rooted S.sig)} {keep : Rooted S.sig → Bool} {pre : List Seg}
    {gs : List (F (Cnd A))} (h : certC cover os keep pre gs = true) {R v : S.V}
    (hR : readPath pre R = some v)
    (hA : preS (fun x : {x // x ∈ os} => x.1.meaning τ) (fun _ => True) v) :
    gs.all (·.eval (Cnd.eval S) R) = true ↔
      preS (fun x : {x // x ∈ os} => x.1.meaning τ) (fun x => keep x.1 = true) v := by
  have : TopLaws S := slaws.top
  let st := fun (x : Rooted S.sig) (t : Graph S.sig x.N) => ((Rooted.stored τ x t).p v).isSome = true
  have hsound : ∀ (x : Rooted S.sig) (t : Graph S.sig x.N), st x t → ∀ g : F (Cnd A),
      OK (g.bits (Rooted.condBits x t pre)) (g.eval (Cnd.eval S) R) := fun x t ht =>
    F.bits_sound (fun c => Rooted.condBits_sound hR (fun π a =>
      (bitsG_sound τ x.d.graph _ (Closed.viewToG τ .dual x.d).fix (x.N + 1) t).2 v ht π a) c)
  have noHold : ∀ (x : Rooted S.sig) (t : Graph S.sig x.N), st x t → gs.all (·.eval (Cnd.eval S) R) = true →
      gs.all (fun g => (g.bits (Rooted.condBits x t pre)).1) = true := fun x t ht hg =>
    List.all_eq_true.mpr fun g hg' => by
      cases hb : (g.bits (Rooted.condBits x t pre)).1
      · have he := (hsound x t ht g).1 hb
        rw [List.all_eq_true.mp hg g hg'] at he
        exact nomatch he
      · rfl
  have bsound : ∀ (x k : Rooted S.sig), belowAt .dual x.d x.root k.d k.root = true →
      ((x.meaning τ).p v).isSome = true → ((k.meaning τ).p v).isSome = true := fun x k hb =>
    belowAt_sound (τ := τ) slaws hb v
  refine cert_exact (fun x : {x // x ∈ os} => x.1.meaning τ) (fun x => keep x.1)
    (σ := fun x => Graph S.sig x.1.N) (fun x => Rooted.members x.1) (fun x t => st x.1 t)
    (fun x hx => Rooted.member_stored τ x.1 hx) _ _ _ ?kd ?dd ?bd
    (fun x => List.all_eq_true.mp h x.1 x.2) hA
  case kd =>
    intro x t ht hn
    simp only [Bool.not_eq_true', List.any_eq_false] at hn
    exact List.all_eq_true.mpr fun g hg => (hsound x.1 t ht g).2 (by simpa using hn g hg)
  case bd =>
    intro x hb hxA
    obtain ⟨k, hk', hkk⟩ := List.any_eq_true.mp hb
    rw [Bool.and_eq_true] at hkk
    exact ⟨⟨k, hk'⟩, hkk.1, bsound x.1 k hkk.2 hxA⟩
  case dd =>
    intro x t htA hn hg
    beta_reduce at hn
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hn
    rcases hn with (hn | ⟨hsplit, hcv⟩) | hc
    · rw [noHold x.1 t htA hg] at hn
      exact nomatch hn
    · obtain ⟨k, hk', hkk⟩ := List.any_eq_true.mp hcv
      rw [Bool.and_eq_true] at hkk
      cases t with
      | leaf _ => exact nomatch hsplit
      | node op a =>
        cases op with
        | obj fs md s =>
          simp only [splitC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsplit
          obtain ⟨hs0, hvar⟩ := hsplit
          obtain ⟨Fm, keys, g, hF, ho, hent⟩ := storedAt_obj_entry τ _ _ htA
          cases hany : (keyPos fs).any (fun n => decide (n.1 ∈ keys)) with
          | true =>
            obtain ⟨n, hnf, hnk⟩ := List.any_eq_true.mp hany
            have hv := storedAt_reqAt τ _ _ hF ho (of_decide_eq_true hnk) htA
            have hno := hvar n hnf
            rw [noHold x.1 _ hv hg] at hno
            exact nomatch hno
          | false =>
            have hkeys : keys = ∅ := Finset.ext fun n => ⟨fun hn => absurd hn fun hn => by
              rcases Decidable.em (n ∈ fs) with hf | hf
              · have h' := List.any_eq_false.mp hany ⟨n, hf⟩ (keyPos_complete fs _)
                exact h' (decide_eq_true hn)
              · exact (hent n).2.2 hf hs0 hn,
              fun h => absurd h (Finset.notMem_empty n)⟩
            subst hkeys
            have hAe : v = Fm.p.into ⟨∅, g⟩ := Fm.p.into_out ho
            subst hAe
            exact ⟨⟨k, hk'⟩, hkk.1, bsound _ k hkk.2 (Rooted.empty_reads τ hF g)⟩
        | _ => exact nomatch hsplit
    · cases hc' : cover x.1 t with
      | none => rw [hc'] at hc; exact nomatch hc
      | some r =>
        rw [hc'] at hc
        obtain ⟨o, ho, hk⟩ := List.any_eq_true.mp hc
        rw [Bool.and_eq_true] at hk
        exact ⟨⟨o, ho⟩, hk.1, bsound r o hk.2 (hcov x.1 t r hc' v htA)⟩

/-! ## The precondition over any atoms -/

/-- A conjunction over the flattened lists of a traversal holds where each list holds. -/
theorem all_flatten_mapM {X Y : Type} {f : X → Option (List Y)} {p : Y → Bool} :
    ∀ {l : List X} {gss : List (List Y)}, l.mapM f = some gss →
      (gss.flatten.all p = true ↔ ∀ x ∈ l, ∀ ys, f x = some ys → ys.all p = true)
  | [], gss, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; simp
  | x :: l, gss, h => by
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ys, hx, gss', h', rfl⟩ := h
      rw [List.flatten_cons, List.all_append, Bool.and_eq_true, all_flatten_mapM h']
      constructor
      · rintro ⟨h₁, h₂⟩ y hy zs hz
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hx] at hz; cases hz; exact h₁
        · exact h₂ y hy zs hz
      · intro h
        exact ⟨h x List.mem_cons_self ys hx, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A traversal that succeeds gives a value at each element. -/
theorem isSome_of_mapM {X Y : Type} {f : X → Option Y} :
    ∀ {l : List X} {ys : List Y}, l.mapM f = some ys → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => nomatch hx
  | x :: l, ys, h, z, hz => by
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hx, ys', h', rfl⟩ := h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, hx⟩
      · exact isSome_of_mapM h' z hz


section Pre
variable {N : Nat} (sys : Fin N → Graph S.sig N)

def storedOpaq : Graph S.sig N → Bool
  | .node .opaq _ => true
  | .node (.legacy) a => storedOpaq (a true) || storedOpaq (a false)
  | .node (.held s _ _) a => bif s then storedOpaq (a false) else storedOpaq (a true)
  | _ => false

def restOpaq : (s : Fin 2) → (Fin s → Graph S.sig N) → Bool
  | ⟨1, _⟩, a => storedOpaq (bodyAt (S := S) sys (a ⟨0, Nat.one_pos⟩))
  | _, _ => false

/-- The grounds of the stored views of a list of graph terms, or a refusal. -/
def storedPrims : List (Graph S.sig N) → Option (List S.Ground)
  | [] => some []
  | t :: ts => match storedPrim t with
    | some g => (storedPrims ts).map (g :: ·)
    | none => none

end Pre

def rowAt (P : S.V → Bool) (π : List Seg) (R : S.V) : Bool :=
  match readPath π R with
  | some A => P A
  | none => false

/-- A row below a name holds where the value at the path is a map that holds the name, and the row holds
    at the name. -/
theorem rowAt_name (P : S.V → Bool) (π : List Seg) (n : String) (R : S.V) :
    rowAt P (π ++ [.name n]) R = true ↔ ∃ A F keys g, readPath π R = some A ∧
      Mean.map (B := S.sig) = some F ∧ F.p.out A = some ⟨keys, g⟩ ∧
      ∃ h : n ∈ keys, P (g ⟨n, h⟩) = true := by
  unfold rowAt
  rw [readPath_append_all]
  cases hR : readPath π R with
  | none => simp
  | some A =>
    simp only [Option.bind_some, readPath, getSeg]
    cases hF : Mean.map (B := S.sig) with
    | none => simp
    | some F =>
      cases ho : F.p.out A with
      | none => simp [ho]
      | some x =>
        obtain ⟨keys, g⟩ := x
        simp only [ho, Option.bind_some, MapOf.at]
        constructor
        · intro h
          rcases Decidable.em (n ∈ keys) with hn | hn
          · rw [dif_pos hn] at h; exact ⟨A, F, keys, g, rfl, rfl, ho, hn, h⟩
          · rw [dif_neg hn] at h; exact nomatch h
        · rintro ⟨_, _, _, _, ⟨rfl⟩, ⟨rfl⟩, ho', hn, ha⟩
          rw [ho] at ho'; cases ho'
          rw [dif_pos hn]; exact ha

/-- The object codec with an open rest that reads each value reads a map that holds each declared
    name, and the codec of each name reads its value. -/
theorem object_reads {F : MapA S.V S.M Mean.mem Mean.d} {fs : Finset String}
    (cs : {x // x ∈ fs} → Mean.C S.sig) (rc : Mean.C S.sig)
    (hrc : ∀ A, (rc.p A).isSome = true) (A : S.V) :
    ((objectCodec F.toSummand ⟨fs, fun x => .req (cs x)⟩ (.codec rc)).p A).isSome = true ↔
      ∃ keys g, F.p.out A = some ⟨keys, g⟩ ∧ ∀ x : {x // x ∈ fs}, ∃ h : x.1 ∈ keys,
        ((cs x).p (g ⟨x.1, h⟩)).isSome = true := by
  rw [object_readable]
  constructor
  · rintro ⟨⟨keys, g⟩, hm, hm'⟩
    obtain ⟨ha, he⟩ := objAt_isSome.mp hm'
    refine ⟨keys, g, hm, fun x => ?_⟩
    have hk : x.1 ∈ keys := Decidable.byContradiction fun hn => by
      have := ha x.1 x.2 hn
      rw [MapOf.at_of_mem (m := ⟨fs, _⟩) x] at this
      exact nomatch this
    refine ⟨hk, ?_⟩
    have := he ⟨x.1, hk⟩
    simp only [entryCodec, MapOf.at, dif_pos x.2] at this
    exact this
  · rintro ⟨keys, g, he, h⟩
    refine ⟨⟨keys, g⟩, he, objAt_isSome.mpr ⟨fun k hk hn => ?_, fun k => ?_⟩⟩
    · exact absurd (h ⟨k, hk⟩).1 hn
    · simp only [entryCodec, MapOf.at]
      rcases Decidable.em (k.1 ∈ fs) with hk | hk
      · rw [dif_pos hk]
        obtain ⟨_, h'⟩ := h ⟨k.1, hk⟩
        exact h'
      · rw [dif_neg hk]; exact hrc _

section Exact
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- A term whose stored view is `opaque` reads each value. -/
theorem storedOpaq_reads : ∀ {t : Graph S.sig N}, storedOpaq t = true →
    ∀ A, ((storedAt τ sys e t).p A).isSome = true
  | .node .opaq _, _, _ => rfl
  | .node (.legacy) a, h, A => by
      have hu := storedAt_union τ sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      show ((storedAt τ sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true
      rw [hu, List.any_eq_true]
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, List.mem_ofFn.mpr ⟨0, rfl⟩, storedOpaq_reads (t := a true) h A⟩
      · exact ⟨_, List.mem_ofFn.mpr ⟨1, rfl⟩, storedOpaq_reads (t := a false) h A⟩
  | .node (.held false _ _) a, h, A => storedOpaq_reads (t := a true) h A
  | .node (.held true _ _) a, h, A => storedOpaq_reads (t := a false) h A
  | .leaf _, h, _ | .node (.prim _) _, h, _ | .node .never _, h, _ | .node .set _, h, _
  | .node (.list _ _ _) _, h, _ | .node (.refine _ _) _, h, _ | .node (.obj _ _ _) _, h, _
  | .node (.union _) _, h, _ => nomatch h

/-- The stored views of a list of terms read where one of their grounds reads. -/
theorem storedPrims_reads : ∀ {ts : List (Graph S.sig N)} {gs : List S.Ground},
    storedPrims ts = some gs → ∀ A,
      (ts.any fun t => ((storedAt τ sys e t).p A).isSome) =
        gs.any fun g => ((Mean.ground (B := S.sig) g).p A).isSome
  | [], gs, h, A => by simp only [storedPrims, Option.some.injEq] at h; subst h; rfl
  | t :: ts, gs, h, A => by
      unfold storedPrims at h
      split at h
      · next g hl =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨gs', hgs, rfl⟩ := h
        rw [List.any_cons, List.any_cons, storedPrim_reads τ sys e hl A, storedPrims_reads hgs A]
      · exact nomatch h

/-- The stored view of an object whose slots are each required, with an opaque rest, reads a map that
    holds each declared name, and the entry of each name reads its value. -/
theorem storedAt_obj {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2}
    {a : (TOp.obj fs md s).Pos → Graph S.sig N} (hmd : ∀ x, md x = .req)
    {F : MapA S.V S.M Mean.mem Mean.d} (hF : Mean.map (B := S.sig) = some F)
    (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f)
    (hrest : restOpaq sys s (fun p => a (.inr p)) = true) (A : S.V) :
    ((storedAt τ sys e (.node (.obj fs md s) a)).p A).isSome = true ↔
      ∃ keys g, F.p.out A = some ⟨keys, g⟩ ∧ ∀ x : {x // x ∈ fs}, ∃ h : x.1 ∈ keys,
        ((storedAt τ sys e (a (.inl x))).p (g ⟨x.1, h⟩)).isSome = true := by
  match s, a, hrest with
  | ⟨1, _⟩, a, hrest =>
    have hf : (fun x => mkField (SlotMode.view .dual (md x))
        (storedAt τ sys e (a (.inl x)))) = fun x => .req (storedAt τ sys e (a (.inl x))) :=
      funext fun x => by rw [hmd x]; rfl
    show ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (md x)) 1)
      (fun p => storedAt τ sys e (a p))).p A).isSome = true ↔ _
    simp only [TOp.run, hF, restOf]
    rw [hf]
    refine object_reads _ _ (fun B => ?_) A
    have hb : ((storedAt τ sys e (bodyAt (S := S) sys
        (a (.inr ⟨0, Nat.one_pos⟩)))).p B).isSome = true := storedOpaq_reads τ sys e hrest B
    revert hb
    cases a (.inr ⟨0, Nat.one_pos⟩) with
    | leaf j =>
      intro hb
      show ((e j).f .dual B).isSome = true
      rw [hfix j]; exact hb
    | node _ _ => exact id

end Exact

/-! ### The precondition at the root, and the split -/

/-- The admission at a path of the stored view of a rooted clause. -/
def Rooted.admAt (τ : (s : Bool) → TableAt S.sig s) (φ : Rooted S.sig) : List Seg → S.V → Bool :=
  rowAt fun A => (((Closed.viewToG τ .dual φ.d).e φ.root).p A).isSome


/-- The atoms of a print, each at one path. -/
def condsAt (π : List Seg) (as : List A) : List (Cnd A) := as.map (⟨π, ·⟩)


section Pre
variable {N : Nat} (sys : Fin N → Graph S.sig N)

def keysPre {fs : Finset String} (md : {x // x ∈ fs} → SlotMode S.sig) (rest : Bool)
    (rec : {x // x ∈ fs} → List Seg → Option (List (Cnd A))) (π : List Seg) :
    Option (List (Cnd A)) :=
  if rest then
    ((keyPos fs).mapM fun x => match md x with
      | .req => rec x (π ++ [Seg.name x.1])
      | _ => none).map List.flatten
  else none

/-- **The precondition of a graph term at a path, over any atoms.** The walk prints each domain
    through the printer; a print that the target lacks refuses. -/
def termPreAt (k : Fin N → List Seg → Option (List (Cnd A))) :
    Graph S.sig N → List Seg → Option (List (Cnd A))
  | .leaf j, π => k j π
  | .node (.prim g) _, π => (Printer.ground (S := S) g).map (condsAt π)
  | .node (.union _) a, π => (storedPrims (List.ofFn a)).bind fun gs => (Printer.union (S := S) gs).map (condsAt π)
  | .node .opaq _, π => (Printer.present (S := S)).map fun x => [⟨π, x⟩]
  | .node (.legacy) a, π =>
      bif storedOpaq (a true) || storedOpaq (a false) then (Printer.present (S := S)).map fun x => [⟨π, x⟩]
      else none
  | .node (.held s _ _) a, π => bif s then termPreAt k (a false) π else termPreAt k (a true) π
  | .node (.refine _ pA) a, π =>
      if belowTop sys (a ()) then none
      else (Printer.pred (S := S) pA).bind fun ps => (termPreAt k (a ()) π).map (· ++ condsAt π ps)
  | .node (.obj _ md s) a, π =>
      (Printer.map (S := S)).bind fun ms =>
        (keysPre md (restOpaq sys s fun p => a (.inr p)) (fun x => termPreAt k (a (.inl x))) π).map
          (condsAt π ms ++ ·)
  | _, _ => none

def termPreG (n : Nat) (t : Graph S.sig N) : List Seg → Option (List (Cnd A)) :=
  unfolding sys (fun _ _ => none) (termPreAt sys) n t

end Pre

/-- A print that is not empty, at a path, holds exactly where the value at the path exists and the
    domain holds on it. -/
theorem condsAt_eval {π : List Seg} {as : List A} {P : S.V → Bool} (hne : as ≠ [])
    (h : ∀ v, as.all (Atoms.eval (S := S) · v) = P v) (R : S.V) :
    (condsAt π as).all (Cnd.eval S · R) = rowAt P π R := by
  unfold condsAt rowAt
  rw [List.all_map]
  cases hr : readPath (S := S) π R with
  | none =>
    obtain ⟨a, as', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [Function.comp_def, Cnd.eval, hr]
  | some v =>
    simp only [Function.comp_def, Cnd.eval, hr]; exact h v

/-- A print at a path that exists holds where the print holds on the value. -/
theorem condsAt_some {π : List Seg} {as : List A} {R v : S.V} (hr : readPath (S := S) π R = some v) :
    (condsAt π as).all (Cnd.eval S · R) = as.all (Atoms.eval (S := S) · v) := by
  unfold condsAt; rw [List.all_map]; simp only [Function.comp_def, Cnd.eval, hr]

/-- **The precondition of the names of an object is exact** where the precondition of each name is
    exact. -/
theorem keysPre_exact {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {rest : Bool}
    {rec : {x // x ∈ fs} → List Seg → Option (List (Cnd A))} {P : {x // x ∈ fs} → S.V → Bool}
    (hrec : ∀ x π ys, rec x π = some ys → ∀ R, ys.all (Cnd.eval S · R) = rowAt (P x) π R)
    {π : List Seg} {gs : List (Cnd A)} (h : keysPre md rest rec π = some gs) :
    rest = true ∧ (∀ x, md x = .req) ∧ ∀ R, (gs.all (Cnd.eval S · R) = true ↔
      ∀ x, rowAt (P x) (π ++ [Seg.name x.1]) R = true) := by
  unfold keysPre at h
  cases hr : rest
  · rw [hr] at h; exact nomatch h
  rw [hr] at h
  simp only [if_true, Option.map_eq_some_iff] at h
  obtain ⟨gss, hm, rfl⟩ := h
  have hx : ∀ x : {x // x ∈ fs}, md x = .req ∧ ∃ ys, rec x (π ++ [Seg.name x.1]) = some ys := by
    intro x
    obtain ⟨ys, hy⟩ := isSome_of_mapM hm x (keyPos_complete fs x)
    revert hy
    cases md x with
    | req => exact fun hy => ⟨rfl, ys, hy⟩
    | opt => exact fun hy => nomatch hy
    | fill _ => exact fun hy => nomatch hy
  refine ⟨rfl, fun x => (hx x).1, fun R => ?_⟩
  rw [all_flatten_mapM hm]
  constructor
  · intro hall x
    obtain ⟨hmd, ys, hy⟩ := hx x
    rw [← hrec x _ ys hy R]
    exact hall x (keyPos_complete fs x) ys (by rw [hmd]; exact hy)
  · intro hall x _ ys hy
    rw [(hx x).1] at hy
    rw [hrec x _ ys hy R]
    exact hall x

section Exact
variable (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
  (e : Fin N → Mean.C S.sig)

/-- **The precondition of a graph term is exact, over any atoms**: each row is a print of the
    printer at the path, and each print is exact. -/
theorem termPreAt_exact (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f)
    {k : Fin N → List Seg → Option (List (Cnd A))}
    (hk : ∀ j π gs, k j π = some gs →
      ∀ R, gs.all (Cnd.eval S · R) = rowAt (fun v => ((storedAt τ sys e (.leaf j)).p v).isSome) π R) :
    ∀ (t : Graph S.sig N) (π : List Seg) (gs : List (Cnd A)),
    termPreAt sys k t π = some gs →
      ∀ R, gs.all (Cnd.eval S · R) = rowAt (fun v => ((storedAt τ sys e t).p v).isSome) π R
  | .leaf j, π, gs, h, R => hk j π gs h R
  | .node (.prim g) _, π, gs, h, R => by
      simp only [termPreAt, Option.map_eq_some_iff] at h
      obtain ⟨as, hg, rfl⟩ := h
      obtain ⟨hne, hex⟩ := Printer.ground_exact g as hg
      exact condsAt_eval hne hex R
  | .node (.union m) a, π, gs, h, R => by
      simp only [termPreAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨gs0, hgs, as, hu, rfl⟩ := h
      obtain ⟨hne, hex⟩ := Printer.union_exact gs0 as hu
      rw [condsAt_eval hne hex R]
      congr 1; funext v
      rw [storedAt_union τ sys e m a v, storedPrims_reads τ sys e hgs v]
  | .node .opaq _, π, gs, h, R => by
      simp only [termPreAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      unfold rowAt
      simp only [List.all_cons, List.all_nil, Bool.and_true, Cnd.eval]
      cases readPath (S := S) π R with
      | none => rfl
      | some v => exact (Printer.present_exact x hx v).trans rfl
  | .node (.legacy) a, π, gs, h, R => by
      simp only [termPreAt] at h
      cases hq : (storedOpaq (a true) || storedOpaq (a false)) with
      | false => rw [hq] at h; exact nomatch h
      | true =>
        rw [hq] at h
        simp only [cond_true, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        unfold rowAt
        simp only [List.all_cons, List.all_nil, Bool.and_true, Cnd.eval]
        cases readPath (S := S) π R with
        | none => rfl
        | some v =>
          exact (Printer.present_exact x hx v).trans (storedOpaq_reads τ sys e (t := .node (.legacy) a)
            (by simpa only [storedOpaq] using hq) v).symm
  | .node (.held false _ _) a, π, gs, h, R => termPreAt_exact hfix hk (a true) π gs h R
  | .node (.held true _ _) a, π, gs, h, R => termPreAt_exact hfix hk (a false) π gs h R
  | .node (.refine p pA) a, π, gs, h, R => by
      simp only [termPreAt] at h
      split at h
      · exact nomatch h
      · next hb =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ps, hps, gs', h', rfl⟩ := h
        rw [List.all_append, termPreAt_exact hfix hk (a ()) π gs' h' R]
        have hv : viewG sys .dual (.node (.refine p pA) a) =
            .node (.refine (Mean.truth false) pA) fun _ => viewG sys .dual (a ()) := by
          simp only [viewG, hb]; rfl
        unfold rowAt
        cases hr : readPath (S := S) π R with
        | none => rfl
        | some v =>
            rw [condsAt_some hr, Printer.pred_exact pA ps hps v]
            show (((storedAt τ sys e (a ())).p v).isSome && Mean.eval true pA v) =
              (((viewG sys .dual (.node (.refine p pA) a)).interp _ e).p v).isSome
            rw [hv]
            show _ = ((refine2 _ _ _).p v).isSome
            rw [refine2_p_isSome]
            show _ = (Mean.eval true pA v && gate _ (Mean.eval (B := S.sig) false (Mean.truth false)) v)
            rw [show Mean.eval (B := S.sig) false (Mean.truth false) = fun _ => true from
              funext fun v => Mean.eval_truth (B := S.sig) false v, gate_true, Bool.and_comm]
  | .node (.obj fs md s) a, π, gs, h, R => by
      simp only [termPreAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ms, hms, gs', hb, rfl⟩ := h
      obtain ⟨hne, F, hF, hex⟩ := Printer.map_exact ms hms
      obtain ⟨hrest, hmd, hall⟩ := keysPre_exact
        (P := fun x v => ((storedAt τ sys e (a (.inl x))).p v).isSome)
        (fun x π ys hy R => termPreAt_exact hfix hk (a (.inl x)) π ys hy R) hb
      refine Bool.eq_iff_iff.mpr ?_
      rw [List.all_append, Bool.and_eq_true, hall R, condsAt_eval hne hex R]
      unfold rowAt
      cases hR : readPath (S := S) π R with
      | none => simp
      | some v =>
          dsimp only
          rw [storedAt_obj τ sys e hmd hF hfix hrest]
          constructor
          · rintro ⟨hm, hk⟩
            obtain ⟨⟨keys, g⟩, ho⟩ := Option.isSome_iff_exists.mp hm
            refine ⟨keys, g, ho, fun x => ?_⟩
            obtain ⟨A', F', keys', g', he, hF', ho', hn, ha⟩ := (rowAt_name _ π x.1 R).mp (hk x)
            rw [hR] at he; cases he
            rw [hF] at hF'; cases hF'
            rw [ho] at ho'; cases ho'
            exact ⟨hn, ha⟩
          · rintro ⟨keys, g, ho, hk⟩
            exact ⟨by rw [ho]; rfl,
              fun x => (rowAt_name _ π x.1 R).mpr ⟨v, F, keys, g, hR, hF, ho, hk x⟩⟩
  | .node .never _, _, _, h, _ | .node .set _, _, _, h, _
  | .node (.list _ _ _) _, _, _, h, _ => nomatch h

end Exact

/-- **The precondition of a graph term is exact** at each bound, where the entries are a fixed point of
    the stored view. -/
theorem termPreG_exact (τ : (s : Bool) → TableAt S.sig s) {N : Nat} (sys : Fin N → Graph S.sig N)
    (e : Fin N → Mean.C S.sig)
    (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f) :
    ∀ (n : Nat) (t : Graph S.sig N) (π : List Seg) (gs : List (Cnd A)),
    termPreG sys n t π = some gs →
      ∀ R, gs.all (Cnd.eval S · R) = rowAt (fun v => ((storedAt τ sys e t).p v).isSome) π R
  | 0, _, _, _, h, _ => nomatch h
  | n + 1, t, π, gs, h, R => termPreAt_exact τ sys e hfix (fun j π gs hj R => by
      rw [termPreG_exact τ sys e hfix n (sys j) π gs hj R]
      unfold rowAt
      cases readPath π R with
      | none => rfl
      | some A =>
        show ((storedAt τ sys e (sys j)).p A).isSome = ((e j).f .dual A).isSome
        rw [hfix j]) t π gs h R

/-- The precondition of a rooted clause at the path of the union. -/
def Rooted.preconditionOf (φ : Rooted S.sig) (π : List Seg) : Option (List (Cnd A)) :=
  match φ.d.graph φ.root with
  | .node (.obj fs md s) a =>
      match keyPos fs, π with
      | [], _ :: _ => none
      | _, _ => keysPre md (restOpaq φ.d.graph s fun p => a (.inr p))
          (fun x => termPreG φ.d.graph (φ.N + 1) (a (.inl x))) π
  | _ => none

/-- **The precondition of a rooted clause is exact on an item**: the precondition holds where the stored
    view of the clause admits the value at the path. An item is a map. -/
theorem Rooted.preconditionOf_exact (τ : (s : Bool) → TableAt S.sig s)
    {φ : Rooted S.sig} {π : List Seg} {gs : List (Cnd A)}
    (h : Rooted.preconditionOf φ π = some gs) (R : S.V)
    (hitem : ∃ F keys g, Mean.map (B := S.sig) = some F ∧ F.p.out R = some ⟨keys, g⟩) :
    gs.all (Cnd.eval S · R) = Rooted.admAt τ φ π R := by
  unfold Rooted.preconditionOf at h
  split at h
  · next fs md s a hg =>
    have hroot : (π = [] ∨ ∃ k, k ∈ fs) ∧ keysPre md (restOpaq φ.d.graph s fun p => a (.inr p))
        (fun x => termPreG (A := A) φ.d.graph (φ.N + 1) (a (.inl x))) π = some gs := by
      cases hs : keyPos fs with
      | nil =>
          cases π with
          | nil => exact ⟨.inl rfl, by simpa [hs] using h⟩
          | cons s π => simp [hs] at h
      | cons k ks =>
          exact ⟨.inr ⟨k.1, k.2⟩, by simpa [hs] using h⟩
    obtain ⟨hπ, hkg⟩ := hroot
    let e := (Closed.viewToG τ .dual φ.d).e
    have hfix := (Closed.viewToG τ .dual φ.d).fix
    obtain ⟨hrest, hmd, hall⟩ := keysPre_exact
      (P := fun x A => ((storedAt τ φ.d.graph e (a (.inl x))).p A).isSome)
      (fun x π ys hy R => termPreG_exact τ φ.d.graph e hfix (φ.N + 1) (a (.inl x)) π ys hy R) hkg
    have hview : ∀ A, (((Closed.viewToG τ .dual φ.d).e φ.root).p A) =
        (storedAt τ φ.d.graph e (.node (.obj fs md s) a)).p A := fun A => by
      rw [← hg]; exact congrFun (congrFun (hfix φ.root) .dual) A
    refine Bool.eq_iff_iff.mpr ?_
    rw [hall R]
    unfold Rooted.admAt rowAt
    have hmap : (∀ x : {x // x ∈ fs}, rowAt (fun A => ((storedAt τ φ.d.graph e
        (a (.inl x))).p A).isSome) (π ++ [Seg.name x.1]) R = true) →
        ∃ A F keys g, readPath π R = some A ∧ Mean.map (B := S.sig) = some F ∧
          F.p.out A = some ⟨keys, g⟩ := fun hk => by
      rcases hπ with rfl | ⟨k, hk'⟩
      · obtain ⟨F, keys, g, hF, ho⟩ := hitem; exact ⟨R, F, keys, g, rfl, hF, ho⟩
      · obtain ⟨A, F, keys, g, hR, hF, ho, -⟩ := (rowAt_name _ π k R).mp (hk ⟨k, hk'⟩)
        exact ⟨A, F, keys, g, hR, hF, ho⟩
    constructor
    · intro hk
      obtain ⟨A, F, keys, g, hR, hF, ho⟩ := hmap hk
      simp only [hR]
      rw [hview, storedAt_obj τ _ _ hmd hF hfix hrest]
      refine ⟨keys, g, ho, fun x => ?_⟩
      obtain ⟨A', F', keys', g', he, hF', ho', hn, ha⟩ := (rowAt_name _ π x.1 R).mp (hk x)
      rw [hR] at he; cases he
      rw [hF] at hF'; cases hF'
      rw [ho] at ho'; cases ho'
      exact ⟨hn, ha⟩
    · intro hA
      cases hR : readPath π R with
      | none => rw [hR] at hA; exact nomatch hA
      | some A =>
          simp only [hR] at hA
          rw [hview] at hA
          cases hF : Mean.map (B := S.sig) with
          | none =>
            change ((TOp.run τ (.obj fs (fun x => SlotMode.view .dual (md x)) s)
              (fun p => storedAt τ φ.d.graph e (a p))).p A).isSome = true at hA
            simp only [TOp.run, hF] at hA; exact nomatch hA
          | some F =>
          rw [storedAt_obj τ _ _ hmd hF hfix hrest] at hA
          obtain ⟨keys, g, ho, hk⟩ := hA
          exact fun x => (rowAt_name _ π x.1 R).mpr ⟨A, F, keys, g, hR, hF, ho, hk x⟩
  · exact nomatch h

/-! ### The split -/

section Split
variable [DecidableEq A]

/-- The conjuncts of the pattern in the guard of a selection that splits an option: the
    precondition of the pattern, or its negation. -/
def splitClause (neg : Bool) (cs : List (Cnd A)) : List (F (Cnd A)) :=
  bif neg then [.not (F.allOf (cs.map .cond))] else cs.map .cond

/-- **The certificate of the guard of a selection that splits an option**: the guard holds the
    conjuncts of the pattern (`splitClause`), and the other conjuncts meet the certificate of the kept
    options. The split compares conditions
    as syntax, so only the split reads `DecidableEq A`. -/
def certSplitC [LeafLe S.sig] (cover : (x : Rooted S.sig) → Graph S.sig x.N → Option (Rooted S.sig))
    (os : List (Rooted S.sig)) (keep : Rooted S.sig → Bool) (φ : Rooted S.sig) (neg : Bool)
    (pre : List Seg) (gs : List (F (Cnd A))) : Bool :=
  match Rooted.preconditionOf (A := A) φ pre with
  | some cs => (splitClause neg cs).all (fun g => decide (g ∈ gs)) &&
      certC cover os keep pre (gs.filter fun g => decide (g ∉ splitClause neg cs))
  | none => false

/-- **The guard of a split is exact**: on an item whose value at the path the union reads, a guard
    that meets the certificate holds exactly where a kept option reads the value, and the pattern
    admits the item (`neg` false) or does not admit the item (`neg` true). -/
theorem certSplitC_exact [LeafLe S.sig] (τ : (s : Bool) → TableAt S.sig s) (slaws : SLaws S .dual)
    {cover : (x : Rooted S.sig) → Graph S.sig x.N → Option (Rooted S.sig)} (hcov : CoverSound τ cover)
    {os : List (Rooted S.sig)} {keep : Rooted S.sig → Bool} {φ : Rooted S.sig}
    {neg : Bool} {pre : List Seg} {gs : List (F (Cnd A))} (h : certSplitC cover os keep φ neg pre gs = true)
    {R v : S.V} (hR : readPath pre R = some v)
    (hA : preS (fun x : {x // x ∈ os} => x.1.meaning τ) (fun _ => True) v)
    (hitem : ∃ F keys g, Mean.map (B := S.sig) = some F ∧ F.p.out R = some ⟨keys, g⟩) :
    gs.all (·.eval (Cnd.eval S) R) = true ↔
      preS (fun x : {x // x ∈ os} => x.1.meaning τ) (fun x => keep x.1 = true) v ∧
        Rooted.admAt τ φ pre R = !neg := by
  unfold certSplitC at h
  split at h
  · next cs hcs =>
    rw [Bool.and_eq_true] at h
    rw [all_split _ h.1, Bool.and_eq_true, certC_exact τ slaws hcov h.2 hR hA,
      ← Rooted.preconditionOf_exact τ hcs R hitem]
    refine and_congr Iff.rfl ?_
    have hc : ((cs.map F.cond).all fun g => g.eval (Cnd.eval S) R) = cs.all (Cnd.eval S · R) := by
      rw [List.all_map]; rfl
    cases neg with
    | false => exact Iff.of_eq (congrArg (· = true) hc)
    | true =>
      simp only [splitClause, cond_true, List.all_cons, List.all_nil, Bool.and_true, F.eval,
        F.allOf_eval, hc]
      exact Bool.not_eq_eq_eq_not
  · exact nomatch h

end Split

end Calculus.Alg.Scoped
