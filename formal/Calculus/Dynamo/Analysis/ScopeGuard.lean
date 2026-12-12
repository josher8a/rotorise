import Calculus.Dynamo.Analysis.ScopeSlice
import Calculus.Dynamo.Analysis.ScopePrecondition
import Calculus.Dynamo.Analysis.ScopeBelow

/-!
# The guard of a selection over closed options

The guard of a selection is `preS o K` of `Alg/Select.lean`: the attributes that a kept option
reads. A selection keeps whole options, so its guard reads the options and not the pattern.

The host states the guard as a precondition (`Pre`): the Boolean algebra over the conditions.
`Closed.certC` checks the guard of the host on each member of the stored union of each option. The
guard holds on each item of a kept member. On a dropped option, the guard holds on no item of a
member; or the member is a closed object, the guard holds on no item that holds a declared name, and
a kept option reads the empty map (`emptyC`); or a kept option reads each attribute that the dropped
option reads (`Closed.belowAt`). On an attribute that the union reads, a guard that meets the certificate holds exactly where a kept option
reads the attribute (`Closed.certC_exact`).
-/

namespace Calculus

open Alg (Seg)
open Alg.Scoped (TOp viewG SlotMode keyPos)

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
on each item of each kept option, and on no item of a dropped option that no kept option covers. On
an attribute that the union reads, the precondition then holds exactly where a kept option reads the
attribute.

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

end Members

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

/-- The slot modes of an object with the name `n` required. -/
def reqAt {fs : Finset String} (md : {x // x ∈ fs} → SlotMode dynSig) (n : String) :
    {x // x ∈ fs} → SlotMode dynSig :=
  fun x => if x.1 = n then .req else md x

/-- The closed object with no name: the empty map. -/
def emptyC : Closed :=
  Closed.one (.object (.mk ∅ (fun x => absurd x.2 (Finset.notMem_empty x.1)) none))

/-- **The closed codec of one literal.** -/
def litC (k : GroundKind) (x : k.Carrier) : Closed :=
  Closed.one (.literal k x)

/-- Whether a kept option reads each item of a member whose stored view is one literal. -/
def litCoverC {N : Nat} (os : List Closed) (keep : Closed → Bool) (t : Alg.Scoped.Graph dynSig N) : Bool :=
  match storedLitG t with
  | some ⟨k, x⟩ => os.any fun o => keep o && (litC k x).belowAt .dual o
  | none => false

/-- Whether a dropped member is a closed object whose items, but the empty map, hold a declared name
    at which the guard cannot hold. -/
def Closed.splitC (x : Closed) (canHold : Alg.Scoped.Graph dynSig x.N → Bool) :
    Alg.Scoped.Graph dynSig x.N → Bool
  | .node (.obj fs md s) a => s.val == 0 &&
      (keyPos fs).all fun n => !canHold (.node (.obj fs (reqAt md n.1) s) a)
  | _ => false

/-- **The certificate of a guard**: the conjunction `gs` holds on each item of each member of each
    option that `keep` keeps. On another option, each member is one of three: the conjunction holds
    on no item of the member; or the member is a closed object, the conjunction holds on no item that
    holds a declared name, and a kept option reads the empty map (`emptyC`); or the stored view of the
    member is one literal, and a kept option reads the literal (`litC`); or a kept option stores
    each attribute that the option stores (`Closed.belowAt`). An item of a covered option is an item
    of a kept option, so the guard holds there by the exactness of the guard. -/
def Closed.certC (os : List Closed) (keep : Closed → Bool) (pre : List Seg) (gs : List Pre) : Bool :=
  os.all fun x =>
    let canHold := fun t => gs.all fun g => (g.bits (x.condBits t pre)).1
    let canFail := fun t => gs.any fun g => (g.bits (x.condBits t pre)).2
    bif keep x then x.membersC.all fun t => !canFail t
    else x.membersC.all (fun t => !canHold t ||
        (x.splitC canHold t && os.any fun k => keep k && emptyC.belowAt .dual k) ||
        litCoverC os keep t) ||
      os.any fun k => keep k && x.belowAt .dual k

/-! ## The certificate is sound -/

section Stored
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)

/-- The stored view of a refinement reads only what the stored view of its body reads. -/
theorem storedAt_refine {p pA} {a : (TOp.refine p pA).Pos → Alg.Scoped.Graph dynSig N} {A : Attr}
    (h : ((storedAt α sys e (.node (.refine p pA) a)).p A).isSome = true) :
    ((storedAt α sys e (a ())).p A).isSome = true := by
  unfold storedAt at h ⊢
  simp only [viewG] at h
  split at h
  all_goals
    change ((Alg.refine2 _ _ _).p A).isSome = true at h
    rw [Alg.refine2_p_isSome, Bool.and_eq_true] at h
    have hg := h.2
    unfold Alg.gate at hg
    split at hg
    · next y hy => rw [hy]; rfl
    · exact nomatch hg

/-- The stored view of `never` reads no attribute. -/
theorem storedAt_never {a : (TOp.never (B := dynSig)).Pos → Alg.Scoped.Graph dynSig N} {A : Attr}
    (h : ((storedAt α sys e (.node .never a)).p A).isSome = true) : False := by
  change ((Alg.Codec.empty).p A).isSome = true at h
  exact nomatch h

/-- The stored view of an object reads only a map. -/
theorem storedAt_obj_member {fs md s} {a : (TOp.obj fs md s).Pos → Alg.Scoped.Graph dynSig N} {A : Attr}
    (h : ((storedAt α sys e (.node (.obj fs md s) a)).p A).isSome = true) : A.member = .M := by
  obtain ⟨m, hm, -⟩ := (Alg.object_readable (sM := mS)).mp h
  exact Alg.Summand.member_of_out (s := mS) (by rw [hm]; rfl)

/-- The stored view of a list reads only a list. -/
theorem storedAt_list_member {n sp m'} {a : (TOp.list (B := dynSig) n sp m').Pos → Alg.Scoped.Graph dynSig N} {A : Attr}
    (h : ((storedAt α sys e (.node (.list n sp m') a)).p A).isSome = true) : A.member = .L := by
  obtain ⟨xs, -, hxs, -⟩ := (Alg.listCodec_p_isSome (sL := lS)).mp h
  exact Alg.Summand.member_of_out (s := lS) (by rw [hxs]; rfl)

/-- The stored view of a set reads only the set member of the member that its element reads. -/
theorem storedAt_set_member {a : (TOp.set (B := dynSig)).Pos → Alg.Scoped.Graph dynSig N} {m : Member}
    (hm : ∀ A, ((storedAt α sys e (a ())).p A).isSome = true → A.member = m) {A : Attr}
    (h : ((storedAt α sys e (.node .set a)).p A).isSome = true) : some A.member = setMember m := by
  change ((setCodec (storedAt α sys e (a ()))).p A).isSome = true at h
  cases A with
  | ss S =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x, hx⟩ := S.2
    rw [← hm _ (setAt_elem hv x hx)]; rfl
  | ns S =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x, hx⟩ := S.2
    rw [← hm _ (setAt_elem hv x hx)]; rfl
  | bs S =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x, hx⟩ := S.2
    rw [← hm _ (setAt_elem hv x hx)]; rfl
  | _ => exact nomatch h

/-- `oneMember` names a member that each listed member is. -/
theorem oneMember_mem : ∀ {ms : List (Option Member)} {m : Member}, oneMember ms = some m →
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

/-- **`memAt` is sound**: the member that it names is the member of each attribute that the stored view reads, where each entry is sound. -/
theorem memAt_sound {km : Fin N → Option Member}
    (hk : ∀ j m, km j = some m → ∀ A, ((storedAt α sys e (.leaf j)).p A).isSome = true →
      A.member = m) :
    ∀ (t : Alg.Scoped.Graph dynSig N) {m : Member}, memAt km t = some m →
      ∀ A, ((storedAt α sys e t).p A).isSome = true → A.member = m
  | .leaf j, _, h, A, hA => hk j _ h A hA
  | .node (.prim (.base k)) _, m, h, A, hA => by
      cases h
      exact of_decide_eq_true ((ground_reads (.base k) A).symm.trans hA)
  | .node (.prim (.literal k x)) _, m, h, A, hA => by
      cases h
      have h' : inL k x A = true := (ground_reads (.literal k x) A).symm.trans hA
      rw [inL_iff.mp h']; exact k.summand.hμ x
  | .node (.held false _ _) a, _, h, A, hA => memAt_sound hk (a true) h A hA
  | .node (.held true _ _) a, _, h, A, hA => memAt_sound hk (a false) h A hA
  | .node (.refine p pA) a, m, h, A, hA =>
      memAt_sound hk (a ()) h A (storedAt_refine α sys e hA)
  | .node (.legacy r) a, m, h, A, hA => by
      have hu := storedAt_union α sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      have hA' : ((storedAt α sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨t, ht, htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      have hm := oneMember_mem h
      cases hd : decide (p = 0)
      · rw [hd] at htA; exact memAt_sound hk (a false) (hm _ (by simp)) A htA
      · rw [hd] at htA; exact memAt_sound hk (a true) (hm _ (by simp)) A htA
  | .node (.union n) a, m, h, A, hA => by
      have hu := storedAt_union α sys e n a A
      have hA' : ((storedAt α sys e (.node (.union n) a)).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      clear hA; have hA := hA'
      obtain ⟨t, ht, htA⟩ := hA
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      exact memAt_sound hk (a p) (oneMember_mem h _ (List.mem_ofFn.mpr ⟨p, rfl⟩)) A htA
  | .node (.obj _ _ _) _, m, h, A, hA => by cases h; exact storedAt_obj_member α sys e hA
  | .node (.list _ _ _) _, m, h, A, hA => by cases h; exact storedAt_list_member α sys e hA
  | .node .set a, m, h, A, hA => by
      simp only [memAt] at h
      obtain ⟨m0, h0, hs⟩ := Option.bind_eq_some_iff.mp h
      exact Option.some.inj ((storedAt_set_member α sys e (memAt_sound hk (a ()) h0) hA).trans hs)
  | .node .opaq _, _, h, _, _ | .node .never _, _, h, _, _ => nomatch h

end Stored

/-- The two bits of a test at a path are sound on an attribute. -/
def BitsOK (A : Attr) (π : List Seg) (t : Test) (b : Bool × Bool) : Prop :=
  (b.1 = false → Cond.eval ⟨π, t⟩ A = false) ∧ (b.2 = false → Cond.eval ⟨π, t⟩ A = true)

/-- The bits `(true, true)` claim nothing. -/
theorem bitsOK_top {A π t} : BitsOK A π t (true, true) := ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- An attribute exists at the empty path. -/
theorem bitsOK_exists {A} : BitsOK A [] .exists (true, false) := ⟨fun h => (nomatch h), fun _ => rfl⟩

/-- The bits of a stored type are sound where the member is the member of the attribute. -/
theorem bitsOK_type {A : Attr} {mem : Option Member} (hm : ∀ m, mem = some m → A.member = m) (m : Member) :
    BitsOK A [] (.type m) (match (generalizing := false) mem with
      | some m' => (m' == m, m' != m)
      | none => (true, true)) := by
  cases mem with
  | none => exact bitsOK_top
  | some m' =>
    have h := hm m' rfl
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · show decide (A.member = m) = false
      rw [h]; simpa using h1
    · show decide (A.member = m) = true
      rw [h]; simpa using h2

/-- The bits of `in` are sound where the member is the member of the attribute: a literal of another member is no value of the attribute. -/
theorem bitsOK_in {A : Attr} {mem : Option Member} (hm : ∀ m, mem = some m → A.member = m)
    (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier) :
    BitsOK A [] (.in k x xs) (match (generalizing := false) mem with
      | some m => bif m == k.member then (true, true) else (false, true)
      | none => (true, true)) := by
  cases mem with
  | none => exact bitsOK_top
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
    · simp only [hb, cond_true]; exact bitsOK_top

/-- The bits of a path below a name are sound where the member is the member of the attribute: a member other than a map holds no name. -/
theorem bitsOK_name {A : Attr} {mem : Option Member} (hm : ∀ m, mem = some m → A.member = m)
    (n : String) (π : List Seg) (t : Test) :
    BitsOK A (.name n :: π) t (match (generalizing := false) mem with
      | some m => bif m == .M then (true, true) else (false, true)
      | none => (true, true)) := by
  cases mem with
  | none => exact bitsOK_top
  | some m =>
    cases hb : (m == .M)
    · refine ⟨fun _ => ?_, fun h => by simp [hb] at h⟩
      have := hm m rfl
      unfold Cond.eval
      simp only [readPath]
      cases A with
      | m keys g => rw [← this] at hb; simp at hb
      | _ => rfl
    · simp only [hb, cond_true]; exact bitsOK_top


section Entry
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)

/-- The codec of a field is the codec of its slot, at each mode. -/
theorem mkField_codec (m : SlotMode dynSig) (c : Codec) :
    (Alg.Scoped.mkField (B := dynSig) m c).codec = c := by
  cases m <;> rfl

/-- **The stored view of an object reads a map** whose present declared names hold entries that the slots read, whose required names are present, and that holds no undeclared name where the object is closed. -/
theorem storedAt_obj_entry {fs : Finset String} {md : {x // x ∈ fs} → SlotMode dynSig} {s : Fin 2}
    {a : (TOp.obj fs md s).Pos → Alg.Scoped.Graph dynSig N} {A : Attr}
    (h : ((storedAt α sys e (.node (.obj fs md s) a)).p A).isSome = true) :
    ∃ keys g, A = .m keys g ∧ ∀ n : String,
      (∀ (hf : n ∈ fs) (hk : n ∈ keys),
        ((storedAt α sys e (a (.inl ⟨n, hf⟩))).p (g ⟨n, hk⟩)).isSome = true) ∧
      (∀ hf : n ∈ fs, md ⟨n, hf⟩ = .req → n ∈ keys) ∧
      (n ∉ fs → s.val = 0 → n ∉ keys) := by
  obtain ⟨m, hm, hr⟩ := (Alg.object_readable (sM := mS)).mp h
  cases A with
  | m keys g =>
    obtain rfl : (⟨keys, g⟩ : MapOf Attr) = m := Option.some.inj hm
    refine ⟨keys, g, rfl, fun n => ⟨fun hf hk => ?_, fun hf hreq => ?_, fun hf hs hk => ?_⟩⟩
    · have hl := Alg.objAt_isSome_all.mp hr n
      rw [MapOf.at_eq_some.mpr ⟨hk, rfl⟩] at hl
      simp only [Alg.liftTable, Option.isSome_map, Alg.entryCodec,
        MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨n, hf⟩, Option.bind_some] at hl
      rw [mkField_codec] at hl
      exact hl
    · refine Decidable.byContradiction fun hk => ?_
      have hl := Alg.objAt_isSome_all.mp hr n
      rw [MapOf.at_none hk] at hl
      simp only [Alg.liftTable, MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨n, hf⟩] at hl
      simp only [hreq] at hl
      exact nomatch hl
    · have hl := Alg.objAt_isSome_all.mp hr n
      rw [MapOf.at_eq_some.mpr ⟨hk, rfl⟩] at hl
      revert hl
      match s, hs with
      | ⟨0, _⟩, _ =>
        intro hl
        simp only [Alg.liftTable, Option.isSome_map, Alg.entryCodec,
          MapOf.at_none (m := ⟨fs, _⟩) hf] at hl
        exact nomatch hl
      | ⟨1, _⟩, hs => exact nomatch hs
  | _ => exact nomatch hm

end Entry

section Variant
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)

/-- **The variant of an object with a present name required reads each attribute of the object that
    holds the name.** -/
theorem storedAt_reqAt {fs : Finset String} {md : {x // x ∈ fs} → SlotMode dynSig} {s : Fin 2}
    {a : (TOp.obj fs md s).Pos → Alg.Scoped.Graph dynSig N} {keys : Finset String}
    {g : {k // k ∈ keys} → Attr} {n : String} (hn : n ∈ keys)
    (h : ((storedAt α sys e (.node (.obj fs md s) a)).p (.m keys g)).isSome = true) :
    ((storedAt α sys e (.node (.obj fs (reqAt md n) s) a)).p (.m keys g)).isSome = true := by
  obtain ⟨m, hm, hr⟩ := (Alg.object_readable (sM := mS)).mp h
  refine (Alg.object_readable (sM := mS)).mpr ⟨m, hm, Alg.objAt_isSome_all.mpr fun k => ?_⟩
  have hl := Alg.objAt_isSome_all.mp hr k
  obtain rfl : (⟨keys, g⟩ : MapOf Attr) = m := Option.some.inj hm
  cases hv : ({ keys := keys, get := g } : MapOf Attr).at k with
  | some v =>
    rw [hv] at hl
    simp only [Alg.liftTable, Option.isSome_map] at hl ⊢
    rcases Decidable.em (k ∈ fs) with hf | hf
    · simp only [Alg.entryCodec, MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hf⟩, Option.bind_some] at hl ⊢
      rw [mkField_codec] at hl ⊢
      exact hl
    · simp only [Alg.entryCodec, MapOf.at_none (m := ⟨fs, _⟩) hf] at hl ⊢
      exact hl
  | none =>
    have hkn : k ≠ n := fun h => by
      subst h
      rw [MapOf.at_eq_some.mpr ⟨hn, rfl⟩] at hv
      exact nomatch hv
    rw [hv] at hl
    simp only [Alg.liftTable] at hl ⊢
    rcases Decidable.em (k ∈ fs) with hf | hf
    · rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hf⟩] at hl ⊢
      simp only [reqAt, if_neg hkn]
      exact hl
    · rw [MapOf.at_none (m := ⟨fs, _⟩) hf] at hl ⊢
      exact hl
end Variant



/-- The bits of `in` at a literal are exact: the attribute is the literal. -/
theorem bitsOK_lit {A : Attr} {g : GroundKind} {v : g.Carrier} (hA : A = g.prism.into v)
    (k : GroundKind) (x : k.Carrier) (xs : List k.Carrier) :
    BitsOK A [] (.in k x xs) ((x :: xs).any (fun y => inL k y (g.prism.into v)),
      !(x :: xs).any (fun y => inL k y (g.prism.into v))) := by
  subst hA
  refine ⟨fun h => h, fun h => ?_⟩
  show (x :: xs).any (fun y => inL k y (g.prism.into v)) = true
  revert h
  generalize (x :: xs).any (fun y => inL k y (g.prism.into v)) = b
  cases b <;> intro h
  · exact nomatch h
  · rfl

/-- The join of two pairs of bits is sound where one pair is sound. -/
theorem bitsOK_join {A : Attr} {π : List Seg} {t : Test} {b1 b2 : Bool × Bool}
    (h : BitsOK A π t b1 ∨ BitsOK A π t b2) : BitsOK A π t (bitsJoin b1 b2) := by
  simp only [BitsOK, bitsJoin, Bool.or_eq_false_iff] at h ⊢
  rcases h with h | h
  · exact ⟨fun h1 => h.1 h1.1, fun h2 => h.2 h2.1⟩
  · exact ⟨fun h1 => h.1 h1.2, fun h2 => h.2 h2.2⟩

/-- The join of a list of bits is the disjunction of each bit. -/
theorem foldr_bitsJoin : ∀ l : List (Bool × Bool),
    l.foldr bitsJoin (false, false) = (l.any (·.1), l.any (·.2))
  | [] => rfl
  | b :: l => by simp only [List.foldr, foldr_bitsJoin l, List.any_cons]; rfl

/-- A condition below a present name of a map is the condition on the entry. -/
theorem eval_name_mem {keys : Finset String} {g : {k // k ∈ keys} → Attr} {n : String}
    {π : List Seg} {t : Test} (hk : n ∈ keys) :
    Cond.eval ⟨.name n :: π, t⟩ (.m keys g) = Cond.eval ⟨π, t⟩ (g ⟨n, hk⟩) := by
  have h := (MapOf.at_eq_some (m := ⟨keys, g⟩)).mpr ⟨hk, rfl⟩
  show (match ((⟨keys, g⟩ : MapOf Attr).at n).bind (readPath π) with
    | some a => t.eval a
    | none => false) = _
  rw [h]; rfl

/-- A condition below an absent name of a map is false. -/
theorem eval_name_none {keys : Finset String} {g : {k // k ∈ keys} → Attr} {n : String}
    {π : List Seg} {t : Test} (hk : n ∉ keys) : Cond.eval ⟨.name n :: π, t⟩ (.m keys g) = false := by
  unfold Cond.eval
  simp only [readPath]
  rw [getSeg_name]
  simp only [MapOf.at_none (m := ⟨keys, g⟩) hk, Option.bind_none]

section Bits
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)

/-- **`bitsAt` is sound**: on each attribute that the stored view reads, a bit `false` fixes the value of the condition, where each entry is sound. -/
theorem bitsAt_sound {km : Fin N → Option Member} {kv : Fin N → List Seg → Test → Bool × Bool}
    (hkm : ∀ j m, km j = some m → ∀ A, ((storedAt α sys e (.leaf j)).p A).isSome = true →
      A.member = m)
    (hkv : ∀ j A, ((storedAt α sys e (.leaf j)).p A).isSome = true → ∀ π t, BitsOK A π t (kv j π t)) :
    ∀ (t : Alg.Scoped.Graph dynSig N) (π : List Seg) (test : Test) (A : Attr),
      ((storedAt α sys e t).p A).isSome = true → BitsOK A π test (bitsAt km kv t π test)
  | .leaf j, π, t, A, hA => hkv j A hA π t
  | .node .never _, _, _, _, hA => (storedAt_never α sys e hA).elim
  | .node (.held false _ _) a, π, t, A, hA => bitsAt_sound hkm hkv (a true) π t A hA
  | .node (.held true _ _) a, π, t, A, hA => bitsAt_sound hkm hkv (a false) π t A hA
  | .node (.refine _ _) a, π, t, A, hA =>
      bitsAt_sound hkm hkv (a ()) π t A (storedAt_refine α sys e hA)
  | .node (.legacy r) a, π, t, A, hA => by
      have hu := storedAt_union α sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      have hA' : ((storedAt α sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨u, hu', htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      show BitsOK A π t (bitsJoin (bitsAt km kv (a true) π t) (bitsAt km kv (a false) π t))
      cases hd : decide (p = 0)
      · rw [hd] at htA; exact bitsOK_join (.inr (bitsAt_sound hkm hkv (a false) π t A htA))
      · rw [hd] at htA; exact bitsOK_join (.inl (bitsAt_sound hkm hkv (a true) π t A htA))
  | .node (.union n) a, π, t, A, hA => by
      have hu := storedAt_union α sys e n a A
      have hA' : ((storedAt α sys e (.node (.union n) a)).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨u, hu', htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      have ih := bitsAt_sound hkm hkv (a p) π t A htA
      show BitsOK A π t ((List.ofFn fun p => bitsAt km kv (a p) π t).foldr bitsJoin (false, false))
      rw [foldr_bitsJoin]
      have hp : bitsAt km kv (a p) π t ∈ List.ofFn fun p => bitsAt km kv (a p) π t :=
        List.mem_ofFn.mpr ⟨p, rfl⟩
      refine ⟨fun h => ih.1 ?_, fun h => ih.2 ?_⟩
      · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h _ hp)
      · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h _ hp)
  | .node (.obj fs md s) a, .name n :: π, t, A, hA => by
      obtain ⟨keys, g, rfl, hent⟩ := storedAt_obj_entry α sys e hA
      obtain ⟨hch, hreq, hcl⟩ := hent n
      show BitsOK _ _ _ (if h : n ∈ fs then
        match md ⟨n, h⟩ with
        | .req => bitsAt km kv (a (.inl ⟨n, h⟩)) π t
        | _ => ((bitsAt km kv (a (.inl ⟨n, h⟩)) π t).1, true)
      else (s.val == 1, true))
      cases hf : decide (n ∈ fs) with
      | true =>
        have hf' := of_decide_eq_true hf
        rw [dif_pos hf']
        cases hm : md ⟨n, hf'⟩ with
        | req =>
          have hk := hreq hf' hm
          have ih := bitsAt_sound hkm hkv (a (.inl ⟨n, hf'⟩)) π t (g ⟨n, hk⟩) (hch hf' hk)
          rw [BitsOK, eval_name_mem hk]; exact ih
        | opt | fill _ =>
          refine ⟨fun h1 => ?_, fun h2 => (nomatch h2)⟩
          cases hk : decide (n ∈ keys) with
          | false => exact eval_name_none (of_decide_eq_false hk)
          | true =>
            have hk' := of_decide_eq_true hk
            rw [eval_name_mem hk']
            exact (bitsAt_sound hkm hkv (a (.inl ⟨n, hf'⟩)) π t (g ⟨n, hk'⟩) (hch hf' hk')).1 h1
      | false =>
        have hf' := of_decide_eq_false hf
        rw [dif_neg hf']
        refine ⟨fun h1 => ?_, fun h2 => (nomatch h2)⟩
        have hs : s.val = 0 := by
          obtain ⟨_ | _ | _, hlt⟩ := s
          · rfl
          · exact nomatch h1
          · omega
        exact eval_name_none (hcl hf' hs)
  | .node (.prim (.literal g v)) a, π, test, A, hA => by
      have hm := fun m (h : memAt km (.node (.prim (.literal g v)) a) = some m) =>
        memAt_sound α sys e hkm _ h A hA
      have hl : A = g.prism.into v := inL_iff.mp ((ground_reads (.literal g v) A).symm.trans hA)
      cases π with
      | nil => cases test with
        | «in» k x xs => exact bitsOK_lit hl k x xs
        | _ => (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
      | cons s π => cases s <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
  | .node (.prim (.base g)) a, π, test, A, hA => by
      have hm := fun m (h : memAt km (.node (.prim (.base g)) a) = some m) =>
        memAt_sound α sys e hkm _ h A hA
      cases π with
      | nil => cases test <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
      | cons s π => cases s <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
  | .node (.obj fs md s) a, [], test, A, hA => by
      have hm := fun m (h : memAt km (.node (.obj fs md s) a) = some m) =>
        memAt_sound α sys e hkm _ h A hA
      cases test <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
  | .node (.obj _ _ _) _, .pos _ :: _, _, _, _ => bitsOK_top
  | .node (.list n sp m') a, π, test, A, hA => by
      have hm := fun m (h : memAt km (.node (.list n sp m') a) = some m) =>
        memAt_sound α sys e hkm _ h A hA
      cases π with
      | nil => cases test <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
      | cons s π => cases s <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
  | .node .set a, [], .in k x xs, A, hA =>
      bitsOK_in (fun m h => memAt_sound α sys e hkm (.node .set a) h A hA) k x xs
  | .node .set a, [], .type m, A, hA =>
      bitsOK_type (fun m h => memAt_sound α sys e hkm (.node .set a) h A hA) m
  | .node .set _, [], .exists, _, _ => bitsOK_exists
  | .node .set a, .name n :: π, t, A, hA =>
      bitsOK_name (fun m h => memAt_sound α sys e hkm (.node .set a) h A hA) n π t
  | .node .set _, .pos _ :: _, _, _, _ => bitsOK_top
  | .node .opaq a, π, test, A, hA => by
      have hm := fun m (h : memAt km (.node .opaq a) = some m) => memAt_sound α sys e hkm _ h A hA
      cases π with
      | nil => cases test <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)
      | cons s π => cases s <;>
          (first | exact bitsOK_exists | exact bitsOK_type (by assumption) _ | exact bitsOK_in (by assumption) _ _ _ | exact bitsOK_name (by assumption) _ _ _ | exact bitsOK_top)

end Bits


section Fuel
variable (α : Table) {N : Nat} (sys : Fin N → Alg.Scoped.Graph dynSig N) (e : Fin N → Codec)
  (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp
    (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA)) e).f)
include hfix

/-- An entry reads what the body of the entry reads, at a fixed point of the stored view. -/
theorem storedAt_leaf (j : Fin N) (A : Attr) :
    ((storedAt α sys e (.leaf j)).p A).isSome = ((storedAt α sys e (sys j)).p A).isSome := by
  show ((e j).f .dual A).isSome = _
  rw [hfix j]

/-- **The bits are sound at each bound** of the unfoldings, at a fixed point of the stored view. -/
theorem bitsG_sound : ∀ (n : Nat) (t : Alg.Scoped.Graph dynSig N),
    (∀ m, (bitsG sys n t).1 = some m → ∀ A, ((storedAt α sys e t).p A).isSome = true → A.member = m) ∧
      ∀ A, ((storedAt α sys e t).p A).isSome = true → ∀ π test, BitsOK A π test ((bitsG sys n t).2 π test)
  | 0, _ => ⟨fun _ h => (nomatch h), fun _ _ _ _ => bitsOK_top⟩
  | n + 1, t => by
      have ih := fun j => bitsG_sound n (sys j)
      have hkm : ∀ j m, (bitsG sys n (sys j)).1 = some m → ∀ A,
          ((storedAt α sys e (.leaf j)).p A).isSome = true → A.member = m := fun j m h A hA =>
        (ih j).1 m h A ((storedAt_leaf α sys e hfix j A).symm.trans hA)
      have hkv : ∀ j A, ((storedAt α sys e (.leaf j)).p A).isSome = true → ∀ π test,
          BitsOK A π test ((bitsG sys n (sys j)).2 π test) := fun j A hA =>
        (ih j).2 A ((storedAt_leaf α sys e hfix j A).symm.trans hA)
      exact ⟨fun m h A hA => memAt_sound α sys e hkm t h A hA,
        fun A hA π test => bitsAt_sound α sys e hkm hkv t π test A hA⟩

/-- **The members cover the term**: each attribute that the stored view reads, the stored view of one member reads. -/
theorem membersAt_cover : ∀ (n : Nat) (t : Alg.Scoped.Graph dynSig N) (A : Attr),
    ((storedAt α sys e t).p A).isSome = true → ∃ u ∈ membersAt sys n t, ((storedAt α sys e u).p A).isSome = true
  | 0, t, _, hA => ⟨t, List.mem_singleton_self _, hA⟩
  | n + 1, .leaf j, A, hA =>
      membersAt_cover n (sys j) A ((storedAt_leaf α sys e hfix j A).symm.trans hA)
  | n + 1, .node (.held false _ _) a, A, hA => membersAt_cover n (a true) A hA
  | n + 1, .node (.held true _ _) a, A, hA => membersAt_cover n (a false) A hA
  | n + 1, .node (.legacy r) a, A, hA => by
      have hu := storedAt_union α sys e 2 (fun (p : Fin 2) => a (decide (p = 0))) A
      have hA' : ((storedAt α sys e (.node (.union 2) fun (p : Fin 2) => a (decide (p = 0)))).p A).isSome = true := hA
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
      have hu := storedAt_union α sys e m a A
      have hA' : ((storedAt α sys e (.node (.union m) a)).p A).isSome = true := hA
      rw [hu, List.any_eq_true] at hA'
      obtain ⟨u, hu', htA⟩ := hA'
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hu'
      obtain ⟨w, hw, hwA⟩ := membersAt_cover n (a p) A htA
      exact ⟨w, List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨p, rfl⟩, hw⟩, hwA⟩
  | _ + 1, .node .never _, _, hA => (storedAt_never α sys e hA).elim
  | _ + 1, .node (.prim _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.refine _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.obj _ _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node (.list _ _ _) _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node .set _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩
  | _ + 1, .node .opaq _, _, hA => ⟨_, List.mem_singleton_self _, hA⟩

end Fuel


/-- The bits of a test at a path are sound on an attribute. -/
def BitsSound (A : Attr) (b : List Seg → Test → Bool × Bool) : Prop :=
  ∀ π t, BitsOK A π t (b π t)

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

/-- A path read with a suffix reads the suffix after the path. -/
theorem readPath_append_all : ∀ (pre π : List Seg) (R : Attr),
    readPath (pre ++ π) R = (readPath pre R).bind (readPath π)
  | [], π, R => rfl
  | s :: pre, π, R => by
      simp only [List.cons_append, readPath]
      cases Alg.getSeg (S := dynSyn) s R <;> simp [readPath_append_all]

/-- The bits of a precondition are sound where the bits of each condition are sound. -/
theorem Pre.bits_sound {v : Cond → Bool × Bool} {R : Attr}
    (hv : ∀ c, ((v c).1 = false → c.eval R = false) ∧ ((v c).2 = false → c.eval R = true)) :
    ∀ p : Pre, ((p.bits v).1 = false → p.eval R = false) ∧ ((p.bits v).2 = false → p.eval R = true)
  | .cond c => hv c
  | .not p => by
      obtain ⟨h1, h2⟩ := Pre.bits_sound hv p
      exact ⟨fun h => by simp only [Pre.eval, h2 h, Bool.not_true],
        fun h => by simp only [Pre.eval, h1 h, Bool.not_false]⟩
  | .or p q => by
      obtain ⟨p1, p2⟩ := Pre.bits_sound hv p
      obtain ⟨q1, q2⟩ := Pre.bits_sound hv q
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Pre.bits, Bool.or_eq_false_iff] at h
        show (p.eval R || q.eval R) = false
        rw [p1 h.1, q1 h.2]; rfl
      · simp only [Pre.bits, Bool.and_eq_false_iff] at h
        show (p.eval R || q.eval R) = true
        rcases h with h | h
        · rw [p2 h]; rfl
        · rw [q2 h, Bool.or_true]
  | .and p q => by
      obtain ⟨p1, p2⟩ := Pre.bits_sound hv p
      obtain ⟨q1, q2⟩ := Pre.bits_sound hv q
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Pre.bits, Bool.and_eq_false_iff] at h
        show (p.eval R && q.eval R) = false
        rcases h with h | h
        · rw [p1 h]; rfl
        · rw [q1 h, Bool.and_false]
      · simp only [Pre.bits, Bool.or_eq_false_iff] at h
        show (p.eval R && q.eval R) = true
        rw [p2 h.1, q2 h.2]; rfl
  | .bot => ⟨fun _ => rfl, fun h => (nomatch h)⟩

/-- The bits of a condition on a member are sound on the item, where the bits of the member are
    sound on the attribute at the path of the option. -/
theorem Closed.condBits_sound {x : Closed} {t : Alg.Scoped.Graph dynSig x.N} {pre : List Seg}
    {R A : Attr} (hR : readPath pre R = some A)
    (hb : BitsSound A (bitsG x.scope.graph (x.N + 1) t).2) (c : Cond) :
    ((x.condBits t pre c).1 = false → c.eval R = false) ∧
      ((x.condBits t pre c).2 = false → c.eval R = true) := by
  unfold Closed.condBits
  cases hs : segsAfter pre c.path with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some π =>
    have hc : c.eval R = Cond.eval ⟨π, c.test⟩ A := by
      unfold Cond.eval
      rw [segsAfter_eq hs, readPath_append_all, hR, Option.bind_some]
    rw [hc]; exact hb π c.test

/-- **The stored view reads each attribute that the meaning reads**, at the root of a closed option. -/
theorem Closed.stored_of_meaning (α : Table) (x : Closed) {A : Attr}
    (h : ((x.meaning α).p A).isSome = true) :
    ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG (Alg.tables dynSyn.o α dynTableA) .dual
      x.scope).e (x.scope.graph x.root)).p A).isSome = true := by
  rw [← Closed.view_root α x rfl A]
  exact Alg.Scoped.view_entries (S := dynSyn) (o := .dual) x.scope _ x.root A (Nat.le_refl _) h

/-- **The empty closed object reads the empty map.** -/
theorem emptyC_reads (α : Table) (g : {k // k ∈ (∅ : Finset String)} → Attr) :
    ((emptyC.meaning α).p (.m ∅ g)).isSome = true := by
  have hf := (Alg.Scoped.Closed.toG (Alg.tables dynSyn.o α dynTableA) emptyC.scope).fix emptyC.root
  show (((Alg.Scoped.Closed.toG (Alg.tables dynSyn.o α dynTableA) emptyC.scope).e emptyC.root).f
    .dual (.m ∅ g)).isSome = true
  rw [hf]
  refine (Alg.object_readable (sM := mS)).mpr ⟨⟨∅, g⟩, rfl, Alg.objAt_isSome_all.mpr fun k => ?_⟩
  rw [MapOf.at_none (m := ⟨∅, g⟩) (Finset.notMem_empty k)]
  simp only [Alg.liftTable]
  rw [MapOf.at_none (Finset.notMem_empty k)]
  rfl

/-- **The closed codec of a literal reads where the literal holds.** -/
theorem litC_reads (α : Table) (k : GroundKind) (x : k.Carrier) (A : Attr) :
    (((litC k x).meaning α).p A).isSome = inL k x A := by
  show (((litC k x).meaning α).f .dual A).isSome = _
  rw [litC, Closed.one_fix]
  exact ground_reads (.literal k x) A

/-- **An option that reads an attribute has a member whose stored view reads it.** -/
theorem Closed.member_stored (α : Table) (x : Closed) {A : Attr}
    (h : ((x.meaning α).p A).isSome = true) :
    ∃ t ∈ x.membersC, ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG
      (Alg.tables dynSyn.o α dynTableA) .dual x.scope).e t).p A).isSome = true :=
  membersAt_cover α x.scope.graph _ (Alg.Scoped.Closed.viewToG (Alg.tables dynSyn.o α dynTableA)
    .dual x.scope).fix (x.N + 1) _ A (Closed.stored_of_meaning α x h)

/-- The bits of a term are sound on each attribute that its stored view reads. -/
theorem Closed.term_bits (α : Table) (x : Closed) {t : Alg.Scoped.Graph dynSig x.N} {A : Attr}
    (h : ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG
      (Alg.tables dynSyn.o α dynTableA) .dual x.scope).e t).p A).isSome = true) :
    BitsSound A (bitsG x.scope.graph (x.N + 1) t).2 := fun π test =>
  (bitsG_sound α x.scope.graph _ (Alg.Scoped.Closed.viewToG (Alg.tables dynSyn.o α dynTableA)
    .dual x.scope).fix (x.N + 1) t).2 A h π test

/-- **A literal member that a kept option reads is read by that option**: where the stored view of
    a member reads an attribute, and `litCoverC` holds, a kept option reads the attribute. -/
theorem litCover_reads (α : Table) {os : List Closed} {keep : Closed → Bool} {x : Closed}
    {t : Alg.Scoped.Graph dynSig x.N} {A : Attr} (h : litCoverC os keep t = true)
    (ht : ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG
      (Alg.tables dynSyn.o α dynTableA) .dual x.scope).e t).p A).isSome = true) :
    ∃ o : {o // o ∈ os}, keep o.1 = true ∧ ((o.1.meaning α).p A).isSome = true := by
  cases hs : storedLitG t with
  | none => simp only [litCoverC, hs] at h; exact nomatch h
  | some p =>
    obtain ⟨k, v⟩ := p
    simp only [litCoverC, hs] at h
    obtain ⟨o, ho, hk⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at hk
    have hin : inL k v A = true := (storedLitG_reads α _ _ hs A) ▸ ht
    exact ⟨⟨o, ho⟩, hk.1, Closed.belowAt_sound hk.2 α A ((litC_reads α k v A).trans hin)⟩

/-- **The guard is exact**: on an attribute that the union reads, a guard that meets the certificate
    holds exactly where a kept option reads the attribute. This is `preS` of the kept options, on the
    items of the union. -/
theorem Closed.certC_exact (α : Table) {os : List Closed} {keep : Closed → Bool} {pre : List Seg}
    {gs : List Pre} (h : Closed.certC os keep pre gs = true) {R A : Attr}
    (hR : readPath pre R = some A)
    (hA : Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun _ => True) A) :
    gs.all (·.eval R) = true ↔
      Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun x => keep x.1 = true) A := by
  have hall := List.all_eq_true.mp h
  have hsound : ∀ (x : Closed) (t : Alg.Scoped.Graph dynSig x.N),
      ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG
        (Alg.tables dynSyn.o α dynTableA) .dual x.scope).e t).p A).isSome = true → ∀ g : Pre,
      ((g.bits (x.condBits t pre)).1 = false → g.eval R = false) ∧
        ((g.bits (x.condBits t pre)).2 = false → g.eval R = true) := fun x t ht =>
    Pre.bits_sound (Closed.condBits_sound hR (Closed.term_bits α x ht))
  constructor
  · intro hg
    have noHold : ∀ (x : Closed) (t : Alg.Scoped.Graph dynSig x.N),
        ((storedAt α x.scope.graph (Alg.Scoped.Closed.viewToG
          (Alg.tables dynSyn.o α dynTableA) .dual x.scope).e t).p A).isSome = true →
        gs.all (fun g => (g.bits (x.condBits t pre)).1) = true := fun x t ht =>
      List.all_eq_true.mpr fun g hg' => by
        cases hb : (g.bits (x.condBits t pre)).1
        · have he := (hsound x t ht g).1 hb
          rw [List.all_eq_true.mp hg g hg'] at he
          exact nomatch he
        · rfl
    obtain ⟨⟨x, hx⟩, -, hxA⟩ := hA
    have hc := hall x hx
    cases hk : keep x with
    | true => exact ⟨⟨x, hx⟩, hk, hxA⟩
    | false =>
      simp only [hk, cond_false, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · obtain ⟨t, ht, htA⟩ := Closed.member_stored α x hxA
        have hn := List.all_eq_true.mp hc t ht
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hn
        rcases hn with (hn | ⟨hsplit, hcov⟩) | hlit
        · rw [noHold x t htA] at hn
          exact nomatch hn
        · obtain ⟨k, hk', hkk⟩ := List.any_eq_true.mp hcov
          rw [Bool.and_eq_true] at hkk
          cases t with
          | leaf _ => exact nomatch hsplit
          | node op a =>
            cases op with
            | obj fs md s =>
              simp only [Closed.splitC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsplit
              obtain ⟨hs0, hvar⟩ := hsplit
              obtain ⟨keys, g, rfl, hent⟩ := storedAt_obj_entry α _ _ htA
              cases hany : (keyPos fs).any (fun n => decide (n.1 ∈ keys)) with
              | true =>
                obtain ⟨n, hnf, hnk⟩ := List.any_eq_true.mp hany
                have hv := storedAt_reqAt α _ _ (of_decide_eq_true hnk) htA
                have hno := hvar n hnf
                rw [noHold x _ hv] at hno
                exact nomatch hno
              | false =>
                have hkeys : keys = ∅ := Finset.ext fun n => ⟨fun hn => absurd hn fun hn => by
                  rcases Decidable.em (n ∈ fs) with hf | hf
                  · have h' := List.any_eq_false.mp hany ⟨n, hf⟩ (Alg.Scoped.keyPos_complete fs _)
                    exact h' (decide_eq_true hn)
                  · exact (hent n).2.2 hf hs0 hn,
                  fun h => absurd h (Finset.notMem_empty n)⟩
                subst hkeys
                exact ⟨⟨k, hk'⟩, hkk.1, Closed.belowAt_sound hkk.2 α _ (emptyC_reads α g)⟩
            | _ => exact nomatch hsplit
        · obtain ⟨o, hko, hoA⟩ := litCover_reads α hlit htA
          exact ⟨o, hko, hoA⟩
      · obtain ⟨k, hk', hkk⟩ := List.any_eq_true.mp hc
        rw [Bool.and_eq_true] at hkk
        exact ⟨⟨k, hk'⟩, hkk.1, Closed.belowAt_sound hkk.2 α A hxA⟩
  · rintro ⟨⟨x, hx⟩, hk, hxA⟩
    have hc := hall x hx
    simp only [hk, cond_true] at hc
    obtain ⟨t, ht, htA⟩ := Closed.member_stored α x hxA
    have hn := List.all_eq_true.mp hc t ht
    simp only [Bool.not_eq_true', List.any_eq_false] at hn
    exact List.all_eq_true.mpr fun g hg => (hsound x t htA g).2 (by simpa using hn g hg)

/-! ## The guard of a selection that splits an option -/

/-- The equality of two tests is decidable: the literals compare at one base. -/
def Test.decEq : (a b : Test) → Decidable (a = b)
  | .in k x xs, .in k' x' xs' =>
      if h : k = k' then by
        subst h
        exact if hx : x = x' ∧ xs = xs' then isTrue (by rw [hx.1, hx.2])
          else isFalse fun e => hx (by cases e; exact ⟨rfl, rfl⟩)
      else isFalse fun e => h (by cases e; rfl)
  | .type m, .type m' => if h : m = m' then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .exists, .exists => isTrue rfl
  | .in .., .type _ | .in .., .exists | .type _, .in .. | .type _, .exists
  | .exists, .in .. | .exists, .type _ => isFalse fun e => by cases e

instance : DecidableEq Test := Test.decEq
deriving instance DecidableEq for Seg
deriving instance DecidableEq for Cond
deriving instance DecidableEq for Pre

/-- The conjunction of a list of preconditions, as the host prints a conjunction: right nested,
    one precondition alone, and the empty conjunction as `not bot`. -/
def Pre.allOf : List Pre → Pre
  | [] => .not .bot
  | [p] => p
  | p :: q :: ps => .and p (Pre.allOf (q :: ps))

/-- The conjunction evaluates as the conjunction of its list. -/
theorem Pre.allOf_eval (R : Attr) : ∀ ps : List Pre, (Pre.allOf ps).eval R = ps.all (·.eval R)
  | [] => rfl
  | [p] => by simp [Pre.allOf]
  | p :: q :: ps => by
      show (p.eval R && (Pre.allOf (q :: ps)).eval R) = _
      rw [Pre.allOf_eval R (q :: ps)]; rfl

/-- A conjunction that holds each conjunct of `cl` is the conjunction of `cl` and of the rest. -/
theorem all_split {β : Type} [DecidableEq β] (f : β → Bool) {cl gs : List β}
    (h : cl.all (fun g => decide (g ∈ gs)) = true) :
    gs.all f = ((gs.filter fun g => decide (g ∉ cl)).all f && cl.all f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at h ⊢
  constructor
  · intro hg; exact ⟨fun x hx => hg x hx.1, fun x hx => hg x (h x hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    cases hm : decide (x ∈ cl) with
    | true => exact h2 x (of_decide_eq_true hm)
    | false => exact h1 x ⟨hx, of_decide_eq_false hm⟩

/-- The conjuncts of the pattern in the guard of a selection that splits an option: the
    precondition of the pattern, or its negation. -/
def splitClause (neg : Bool) (cs : List Cond) : List Pre :=
  bif neg then [.not (Pre.allOf (cs.map .cond))] else cs.map .cond

/-- **The certificate of the guard of a selection that splits an option**: the guard holds the
    conjuncts of the pattern (`splitClause`), and the other conjuncts meet the certificate of the
    options that `keep` keeps. -/
def Closed.certSplitC (os : List Closed) (keep : Closed → Bool) (φ : Closed) (neg : Bool)
    (pre : List Seg) (gs : List Pre) : Bool :=
  match φ.preconditionOfC pre with
  | some cs => (splitClause neg cs).all (fun g => decide (g ∈ gs)) &&
      Closed.certC os keep pre (gs.filter fun g => decide (g ∉ splitClause neg cs))
  | none => false

/-- **The guard of a split is exact**: on an item whose attribute at the path the union reads, a
    guard that meets the certificate holds exactly where a kept option reads the attribute, and the
    pattern admits the item (`neg` false) or does not admit the item (`neg` true). -/
theorem Closed.certSplitC_exact (α : Table) {os : List Closed} {keep : Closed → Bool} {φ : Closed}
    {neg : Bool} {pre : List Seg} {gs : List Pre} (h : Closed.certSplitC os keep φ neg pre gs = true)
    {R A : Attr} (hR : readPath pre R = some A)
    (hA : Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun _ => True) A)
    (hitem : ∃ keys g, R = .m keys g) :
    gs.all (·.eval R) = true ↔
      Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun x => keep x.1 = true) A ∧
        φ.admAt α pre R = !neg := by
  unfold Closed.certSplitC at h
  split at h
  · next cs hcs =>
    rw [Bool.and_eq_true] at h
    rw [all_split _ h.1, Bool.and_eq_true, Closed.certC_exact α h.2 hR hA,
      ← Closed.preconditionOfC_exact α hcs R hitem]
    refine and_congr Iff.rfl ?_
    have hc : ((cs.map Pre.cond).all fun g => g.eval R) = cs.all (·.eval R) := by
      rw [List.all_map]; rfl
    cases neg with
    | false => exact Iff.of_eq (congrArg (· = true) hc)
    | true =>
      simp only [splitClause, cond_true, List.all_cons, List.all_nil, Bool.and_true, Pre.eval,
        Pre.allOf_eval, hc]
      exact Bool.not_eq_eq_eq_not
  · exact nomatch h

end Calculus
