import Calculus.Lang.Scope
import Calculus.Alg.Shape

/-!
# The shape of each container operation of the term

The set, the list and the object each hold a shape: the codec of each position reads the elements at
an index. `TOp.shape` is the one case on the former, and each law of a container operation of the
term follows from it.
-/

namespace Calculus.Alg.Scoped

variable {B : Sig}

/-- An operation that reads its argument through caller code: a `held`, a `legacy`, or an
    object with a `fill`. -/
def TOp.adapts : TOp B → Bool
  | .held _ _ _ | .legacy => true
  | .obj fs md _ => (keyPos fs).any fun x => match md x with
    | .fill _ => true
    | _ => false
  | _ => false

/-- The optional spread of a list, mapped at the positions, is the mapped optional spread. -/
theorem optOf_mapX {X Y : Type} (g : X → Y) : ∀ (s : Fin 2) (f : Fin s → X),
    optOf s (fun p => g (f p)) = (optOf s f).map g
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl

/-- The positions of a list node, at any codomain. -/
def listPartsX {X : Type} {a : Nat} {s : Fin 2} {b : Nat}
    (g : TOp.Pos (B := B) (.list a s b) → X) : List X × Option X × List X :=
  (List.ofFn fun p => g (.inl p), optOf s (fun p => g (.inr (.inl p))),
    List.ofFn fun p => g (.inr (.inr p)))

/-- The codec row of a list node is the map of the position row through the codecs of the
    positions. -/
theorem rowOfG_listPartsX {X : Type} {n m : Nat} {s : Fin 2}
    (g : (TOp.list n s m (B := B)).Pos → X) (k : Nat) :
    rowOfG (listPartsX g).1 (listPartsX g).2.1 (listPartsX g).2.2 k =
      (rowOfG (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).1
        (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).2.1
        (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).2.2 k).map (List.map g) := by
  rw [← rowOfG_map]
  have e1 : (List.ofFn fun p : Fin n => g (Sum.inl p)) =
      List.map g (List.ofFn fun p : Fin n => (Sum.inl p : (TOp.list n s m (B := B)).Pos)) :=
    List.map_ofFn.symm
  have e2 : (List.ofFn fun p : Fin m => g (Sum.inr (Sum.inr p))) =
      List.map g (List.ofFn fun p : Fin m =>
        (Sum.inr (Sum.inr p) : (TOp.list n s m (B := B)).Pos)) :=
    List.map_ofFn.symm
  simp only [listPartsX, e1, e2]
  rw [optOf_mapX g s (fun p => Sum.inr (Sum.inl p))]

variable [Mean B]

/-- **The typing of a fill**: the codec of each `fill` slot writes the constant of the slot. -/
def TOp.fills : (o : TOp B) → (o.Pos → Mean.C B) → Bool
  | .obj fs md _, a => (keyPos fs).all fun x => match md x with
    | .fill v => ((a (.inl x)).e (Mean.const v)).isSome
    | _ => true
  | _, _ => true

/-! ## The set -/

/-- The shape of a set: one position reads each element. -/
def setShape (L : SetF (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d) :
    Shape (Elems.ofMem L.elem L.ext).present (TOp.set (B := B)).Pos :=
  ⟨fun _ => True, fun _ => some (), fun _ _ => none⟩

/-- **The lift of a set holds the shape of a set.** The sort of an element is its member,
    because the elements of one set hold one member. -/
theorem setShape_holds (L : SetF (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d) :
    (setShape L).Holds Mean.mem Mean.d (fun a => L.lift (a ())) Mean.mem where
  lift a o x y := by
    rw [L.lift_f]
    exact L.graph.trans (Elems.lift_present fun _ u w' =>
      ⟨fun ⟨_, v, _, hv, e⟩ => ⟨v, hv, e⟩, fun ⟨v, hv, e⟩ => ⟨(), v, rfl, hv, e⟩⟩)
  under := by rintro _ _ _ ⟨_, e, hu⟩; cases e; exact L.d_lt hu
  stamp {a m y} hμ hy h := by
    rw [L.lift_μ] at hμ
    obtain ⟨m₀, h₀, hm⟩ := Option.bind_eq_some_iff.mp hμ
    obtain ⟨u, hu⟩ := hy
    obtain ⟨_, -, hw⟩ := h () u ⟨u, rfl, hu⟩
    have := L.mem_of hu
    rw [hw m₀ h₀, hm] at this; exact (Option.some.inj this).symm
  free {a o x y} hx hy _ h := by
    rw [L.lift_f]
    refine L.tot hy hx fun u hu => ?_
    obtain ⟨_, ⟨_, v, -, hv, rfl⟩, hh⟩ := h () (some u) ⟨u, rfl, hu⟩
    exact ⟨v, hv, fun u' hu' => hh u' v ⟨u', rfl, hu'⟩ rfl⟩
  one := by rintro _ _ _ _ ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩; exact congrArg some (L.one h h')
  opt h := nomatch h
  fill h := nomatch h

/-- **A set answers exactly where it has an element and each element answers**, where the element
    keeps the member. -/
theorem runSet_answers (L : SetF (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d) {c : Mean.C B}
    {o : Orient} (hc : ∀ u v, c.f o u = some v → Mean.mem v = Mean.mem u) {X : Mean.V (B := B)} :
    ((L.lift c).f o X).isSome = true ↔
      (∃ u, L.elem u X) ∧ ∀ u, L.elem u X → (c.f o u).isSome = true := by
  refine ((setShape_holds L).answers (a := fun _ => c) fun _ => hc).trans
    ⟨fun ⟨⟨h, _⟩, A⟩ => ⟨h, fun u hu => ?_⟩, fun ⟨h, A⟩ => ⟨⟨h, trivial⟩, ?_⟩⟩
  · obtain ⟨_, _, v, -, hv, -⟩ := A () _ ⟨u, rfl, hu⟩; rw [hv]; rfl
  · rintro _ _ ⟨u, rfl, hu⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (A u hu); exact ⟨_, (), v, rfl, hv, rfl⟩

/-! ## The list -/

/-- The row of positions that a list operation assigns to a length. -/
abbrev listRow (n : Nat) (t : Fin 2) (m : Nat) (l : Nat) : Option (List (TOp.list (B := B) n t m).Pos) :=
  rowOfG (listPartsX (B := B) (a := n) (s := t) (b := m) fun p => p).1
    (listPartsX (B := B) (a := n) (s := t) (b := m) fun p => p).2.1
    (listPartsX (B := B) (a := n) (s := t) (b := m) fun p => p).2.2 l

/-- The shape of a list: the index is the length and the place, and the row of the length reads the
    place. -/
def listShape (L : ListA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d) (n : Nat) (t : Fin 2)
    (m : Nat) : Shape (listElems L.toSummand).present (TOp.list (B := B) n t m).Pos where
  admits v := ∃ xs r, v = L.p.into xs ∧ listRow (B := B) n t m xs.length = some r
  row k := (listRow n t m k.1).bind (·[k.2]?)
  absent _ _ := none

variable {L : ListA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d} {n : Nat} {t : Fin 2} {m : Nat}

/-- The list codec over the positions of a list operation. -/
abbrev runList (L : ListA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d)
    (a : (TOp.list (B := B) n t m).Pos → Mean.C B) : Mean.C B :=
  listCodec L.toSummand (List.ofFn fun p => a (.inl p)) (optOf t fun p => a (.inr (.inl p)))
    (List.ofFn fun p => a (.inr (.inr p)))

/-- The codec row of a list operation is the map of the row of positions. -/
theorem slotsL_listRow (a : (TOp.list (B := B) n t m).Pos → Mean.C B) (l : Nat) :
    slotsL (List.ofFn fun p => a (.inl p)) (optOf t fun p => a (.inr (.inl p)))
      (List.ofFn fun p => a (.inr (.inr p))) l = (listRow n t m l).map (List.map a) :=
  (slotsL_eq_rowOfG _ _ _ _).trans (rowOfG_listPartsX a l)

/-- The list codec admits the lengths that the shape admits. -/
theorem listShape_admits (a : (TOp.list (B := B) n t m).Pos → Mean.C B) (v : Mean.V (B := B)) :
    listAdmits L.toSummand (List.ofFn fun p => a (.inl p)) (optOf t fun p => a (.inr (.inl p)))
      (List.ofFn fun p => a (.inr (.inr p))) v ↔ (listShape L n t m).admits v := by
  simp only [listAdmits, listShape, slotsL_listRow, Option.map_eq_some_iff]
  exact ⟨fun ⟨xs, _, hv, r, hr, _⟩ => ⟨xs, r, hv, hr⟩, fun ⟨xs, r, hv, hr⟩ => ⟨xs, _, hv, r, hr, rfl⟩⟩

/-- The slot of a place is the codec that the list assigns to the place. -/
theorem listShape_slot (a : (TOp.list (B := B) n t m).Pos → Mean.C B) (o : Orient) (k : Nat × Nat)
    (u : Mean.V (B := B)) (w' : Option (Mean.V (B := B))) :
    (listShape L n t m).slot a o k (some u) w' ↔
      ∃ w, listRel (List.ofFn fun p => a (.inl p)) (optOf t fun p => a (.inr (.inl p)))
        (List.ofFn fun p => a (.inr (.inr p))) o k u w ∧ w' = some w := by
  simp only [listRel, listShape, Shape.slot, slotsL_listRow, Option.map_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p, v, ⟨r, hr, hp⟩, hv, rfl⟩; exact ⟨v, ⟨_, a p, ⟨r, hr, rfl⟩, by simp [hp], hv⟩, rfl⟩
  · rintro ⟨w, ⟨_, c, ⟨r, hr, rfl⟩, hc, hw⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hc)
    exact ⟨p, w, ⟨r, hr, hp⟩, hw, rfl⟩

/-- **The list codec holds the shape of a list**, at the trivial sort. -/
theorem listShape_holds : (listShape L n t m).Holds Mean.mem Mean.d (runList L) fun _ => () where
  lift a o x y := (list_isLift o x y).trans ((Elems.lift_iff (listShape_admits a) fun _ _ _ => Iff.rfl).trans
    (Elems.lift_present (listShape_slot a o)))
  under := by rintro _ _ _ ⟨_, e, xs, rfl, -, hu⟩; cases e; exact L.d_lt xs _ (List.mem_of_getElem? hu)
  stamp := by rintro _ _ _ hμ ⟨xs, rfl⟩ -; exact (L.hμ xs).trans (Option.some.inj hμ)
  free {a o _ y} _ hy hφ h := list_total o y hy ((listShape_admits a y).2 hφ) fun k u hu =>
    let ⟨_, hr, _⟩ := h k _ ⟨u, rfl, hu⟩; let ⟨w, hw, _⟩ := (listShape_slot a o k u _).1 hr; ⟨w, hw⟩
  one := by rintro _ _ _ _ ⟨_, rfl, -⟩ ⟨_, rfl, -⟩; rfl
  opt h := nomatch h
  fill h := nomatch h

/-- **A list answers exactly where its row answers**, place by place. -/
theorem runList_answers {a : (TOp.list (B := B) n t m).Pos → Mean.C B} {o : Orient}
    {xs : List (Mean.V (B := B))} : ((runList L a).f o (L.p.into xs)).isSome = true ↔
      ∃ r, listRow (B := B) n t m xs.length = some r ∧
        List.Forall₂ (fun p x => ((a p).f o x).isSome = true) r xs := by
  refine (listShape_holds.answers fun _ _ _ _ => rfl).trans ⟨?_, ?_⟩
  · rintro ⟨⟨-, ys, r, e, hr⟩, h⟩
    cases L.p.into_inj e
    refine ⟨r, hr, (forall₂_idx _ _).2 ⟨rowOfG_length hr, fun i p u hp hu => ?_⟩⟩
    obtain ⟨_, q, w, hq, hw, -⟩ := h (xs.length, i) (some u) ⟨u, rfl, xs, rfl, rfl, hu⟩
    simp only [listShape, hr, Option.bind_some] at hq
    cases hp.symm.trans hq
    exact Option.isSome_iff_exists.mpr ⟨w, hw⟩
  · rintro ⟨r, hr, hF⟩
    obtain ⟨hl, hi⟩ := (forall₂_idx _ _).1 hF
    refine ⟨⟨⟨xs, rfl⟩, xs, r, rfl, hr⟩, ?_⟩
    rintro ⟨_, i⟩ _ ⟨u, rfl, zs, hz, rfl, hu⟩
    cases L.p.into_inj hz
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hu
    have hp := List.getElem?_eq_getElem (l := r) (i := i) (hl ▸ hlt)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hi i _ _ hp hu)
    exact ⟨_, _, w, by simp only [listShape, hr, Option.bind_some]; exact hp, hw, rfl⟩

/-! ## The object -/

/-- The position that reads a name of an object: a declared name reads its position, and the open
    block reads each other name. -/
def objRow (fs : Finset String) (md : {x // x ∈ fs} → SlotMode B) (t : Fin 2) (k : String) :
    Option (TOp.obj fs md t).Pos :=
  if h : k ∈ fs then some (.inl ⟨k, h⟩) else optOf t fun p => .inr p

/-- The shape of an object: the index is the name. -/
def objShape (F : MapA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d) (fs : Finset String)
    (md : {x // x ∈ fs} → SlotMode B) (t : Fin 2) : Shape (mapElems F.toSummand) (TOp.obj fs md t).Pos where
  admits _ := True
  row := objRow fs md t
  absent o k := absentOf o (if h : k ∈ fs then some (mkField (md ⟨k, h⟩) .empty) else none)

variable {F : MapA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d} {fs : Finset String}
  {md : {x // x ∈ fs} → SlotMode B}

/-- The object codec over the positions of an object operation. -/
abbrev runObj (F : MapA (Mean.V (B := B)) (Mean.Mem (B := B)) Mean.mem Mean.d)
    (a : (TOp.obj fs md t).Pos → Mean.C B) : Mean.C B :=
  objectCodec F.toSummand ⟨fs, fun x => mkField (md x) (a (.inl x))⟩ (restOf t fun p => a (.inr p))

/-- The slot of a name is the slot that the field table and the open block give the name. -/
theorem objShape_slot (a : (TOp.obj fs md t).Pos → Mean.C B) (o : Orient) (k : String)
    (u w : Option (Mean.V (B := B))) :
    objRel ⟨fs, fun x => mkField (md x) (a (.inl x))⟩ (rcOf (restOf t fun p => a (.inr p))) o k u w ↔
      (objShape F fs md t).slot a o k u w := by
  rcases Decidable.em (k ∈ fs) with hk | hk
  · have e : (⟨fs, fun x => mkField (md x) (a (.inl x))⟩ : MapOf (FieldSem (Mean.V (B := B)) (Mean.Mem (B := B)))).at k =
        some (mkField (md ⟨k, hk⟩) (a (.inl ⟨k, hk⟩))) := MapOf.at_of_mem ⟨k, hk⟩
    cases u with
    | none => simp only [objRel, liftTable, e, Shape.slot, objShape, dif_pos hk]; cases md ⟨k, hk⟩ <;> exact Iff.rfl
    | some u =>
      simp only [objRel, liftTable, entryCodec, e, Option.bind_some, Shape.slot, objShape, objRow, dif_pos hk,
        Option.map_eq_some_iff]
      have hc : (mkField (md ⟨k, hk⟩) (a (.inl ⟨k, hk⟩))).codec = a (.inl ⟨k, hk⟩) := by cases md ⟨k, hk⟩ <;> rfl
      rw [hc]
      exact ⟨fun ⟨v, hv, e⟩ => ⟨_, v, rfl, hv, e.symm⟩, fun ⟨_, v, hp, hv, e⟩ => ⟨v, by cases hp; exact hv, e.symm⟩⟩
  · have e : (⟨fs, fun x => mkField (md x) (a (.inl x))⟩ : MapOf (FieldSem (Mean.V (B := B)) (Mean.Mem (B := B)))).at k =
        none := MapOf.at_none hk
    cases u with
    | none => simp only [objRel, liftTable, e, Shape.slot, objShape, dif_neg hk]
    | some u =>
      simp only [objRel, liftTable, entryCodec, e, Shape.slot, objShape, objRow, dif_neg hk, Option.map_eq_some_iff]
      match t, a with
      | ⟨0, _⟩, _ => exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, _, h, _⟩ => (nomatch h)⟩
      | ⟨1, _⟩, a => exact ⟨fun ⟨v, hv, e⟩ => ⟨_, v, rfl, hv, e.symm⟩,
          fun ⟨_, v, hp, hv, e⟩ => ⟨v, by cases hp; exact hv, e.symm⟩⟩

/-- **The object codec holds the shape of an object**, at the trivial sort. -/
theorem objShape_holds : (objShape F fs md t).Holds Mean.mem Mean.d (runObj F) fun _ => () where
  lift a o x y := (obj_isLift o x y).trans (Elems.lift_iff (fun _ => Iff.rfl) (objShape_slot a o))
  under := by
    rintro k u _ ⟨m, rfl, hu⟩; obtain ⟨hk, rfl⟩ := MapOf.at_eq_some.mp hu; exact F.d_lt m ⟨k, hk⟩
  stamp := by rintro _ _ _ hμ ⟨xs, rfl⟩ -; exact (F.hμ xs).trans (Option.some.inj hμ)
  free {a o _ y} _ hy hφ h := obj_total o y hy hφ fun k u hu =>
    let ⟨w, hw, _⟩ := h k u hu; ⟨w, (objShape_slot a o k u w).2 hw⟩
  one := by rintro _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, e, rfl⟩; cases F.p.into_inj e; rfl
  opt {o k} h o' := by
    simp only [objShape] at h ⊢
    split at h
    · next hk =>
      rw [dif_pos hk]
      cases hm : md ⟨k, hk⟩ with
      | req => rw [hm] at h; exact nomatch h
      | opt => rfl
      | fill v => rw [hm] at h; simp only [mkField, absentOf] at h; cases hc : o.c <;> rw [hc] at h <;> exact nomatch h
    · next hk => rw [dif_neg hk]; rfl
  fill {o k v} h := by
    simp only [objShape] at h
    split at h
    · next hk =>
      cases hm : md ⟨k, hk⟩ with
      | fill v => rw [hm] at h; simp only [mkField, absentOf] at h; cases hc : o.c <;> rw [hc] at h <;> first | rfl | exact nomatch h
      | _ => rw [hm] at h; exact nomatch h
    · exact nomatch h

/-- **An object answers exactly where the slot of each name answers.** -/
theorem runObj_answers {a : (TOp.obj fs md t).Pos → Mean.C B} {o : Orient}
    {x : MapOf (Mean.V (B := B))} : ((runObj F a).f o (F.p.into x)).isSome = true ↔
      ∀ k, ∃ w, (objShape F fs md t).slot a o k (x.at k) w := by
  refine (objShape_holds.answers fun _ _ _ _ => rfl).trans
    ⟨fun h k => h.2 k _ ⟨x, rfl, rfl⟩, fun h => ⟨⟨⟨x, rfl⟩, trivial⟩, ?_⟩⟩
  rintro k _ ⟨y, e, rfl⟩
  cases F.p.into_inj e; exact h k

/-! ## Each container operation -/

variable (τ : (s : Bool) → TableAt B s)

/-- **The obligation of an operation for the core laws**: the cancellation of a `held`, the
    agreement of the options of a union at both orientations, and a migration that keeps the
    observation that the operation reads. A `legacy` owes nothing. The obligation of a union
    keeps both halves of agreement, because the obligation states that the join of the options
    exists, and the join exists exactly under agreement at both orientations. Without the write
    half, a typed union reads the order of its options (`altCodec_order`). An object owes nothing:
    a stage below the solution can lose a write, so no stage owes that a write exists. -/
def TOp.oblCore : (o : TOp B) → (o.Pos → Mean.C B) → Prop
  | .held s k₀ ks, a => Obl1 Mean.mem (a true) s ((τ s).word (k₀ :: ks)) ∧
      MigKeeps (adapt2 (a true) (PairAt.one s ((τ s).word (k₀ :: ks))))
        fun x => (true != s || ((a false).p x).isSome) = true
  | .union _, a => ∀ p q, Agree .host (a p) (a q) ∧ Agree .dual (a p) (a q)
  | .refine _ pA, a => MigKeeps (a ()) (Mean.eval true pA · = true)
  | .set, a => ∀ m, MigKeeps (a ()) (Mean.mem · = m)
  | _, _ => True

/-- **Each container operation of the term holds a shape**, or denotes the bottom. The one case on
    the former. The core obligation keeps the sort of the elements at each position. A position of a
    filled name writes the constant where the fills are typed. -/
theorem TOp.shape (op : TOp B) (hk : op.kind = .down) :
    (∀ a, TOp.run τ op a = .empty) ∨ ∃ (K : Type) (D : Elems (Mean.V (B := B)) (Option (Mean.V (B := B))) K)
      (s : Shape D op.Pos) (T : Type) (sort : Mean.V (B := B) → T), s.Holds Mean.mem Mean.d (TOp.run τ op) sort ∧
      (∀ a, TOp.oblCore τ op a → ∀ p t, MigKeeps (a p) (sort · = t)) ∧
      ∀ o k v, s.absent o k = some (some v) → op.adapts = true ∧ ∃ p, s.row k = some p ∧
        ∀ b, TOp.fills op b = true → ((b p).e v).isSome = true := by
  cases op with
  | prim _ | opaq | never | refine _ _ | held _ _ _ | legacy | union _ => exact nomatch hk
  | set =>
    cases hL : Mean.set (B := B) with
    | none => exact .inl fun a => by simp only [TOp.run, hL]
    | some L =>
      have e : TOp.run τ (.set (B := B)) = fun a => L.lift (a ()) := by funext a; simp only [TOp.run, hL]
      rw [e]
      exact .inr ⟨_, _, setShape L, _, Mean.mem, setShape_holds L, fun _ h _ => h, fun _ _ _ h => nomatch h⟩
  | list n t m =>
    cases hL : Mean.list (B := B) with
    | none => exact .inl fun a => by simp only [TOp.run, hL]
    | some L =>
      have e : TOp.run τ (.list (B := B) n t m) = runList L := by funext a; simp only [TOp.run, hL]
      rw [e]
      exact .inr ⟨_, _, listShape L n t m, _, _, listShape_holds, fun _ _ _ _ _ _ h _ => h, fun _ _ _ h => nomatch h⟩
  | obj fs md t =>
    cases hF : Mean.map (B := B) with
    | none => exact .inl fun a => by simp only [TOp.run, hF]
    | some F =>
      have e : TOp.run τ (.obj fs md t) = runObj F := by funext a; simp only [TOp.run, hF]
      rw [e]
      refine .inr ⟨_, _, objShape F fs md t, _, _, objShape_holds, fun _ _ _ _ _ _ h _ => h, fun o k v h => ?_⟩
      simp only [objShape] at h ⊢
      split at h
      · next hk' =>
        cases hm : md ⟨k, hk'⟩ with
        | req => rw [hm] at h; exact nomatch h
        | opt => rw [hm] at h; exact nomatch h
        | fill c =>
          refine ⟨List.any_eq_true.mpr ⟨⟨k, hk'⟩, keyPos_complete fs _, by rw [hm]⟩, _, dif_pos hk', fun b hb => ?_⟩
          have := List.all_eq_true.mp hb ⟨k, hk'⟩ (keyPos_complete fs _)
          rw [hm] at this h; simp only [mkField, absentOf] at h
          cases hc : o.c with
          | false => rw [hc] at h; exact nomatch h
          | true => rw [hc] at h; cases h; exact this
      · exact nomatch h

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
    | legacy => exact nomatch hk
    | obj _ _ _ => exact nomatch hk
  down o hk _ a₁ a₂ h := (TOp.shape τ o hk).elim
    (fun he => ⟨fun o' x _ => congrArg (fun c : Mean.C B => c.f o' x) ((he a₁).trans (he a₂).symm)⟩)
    fun ⟨_, _, _, _, _, H, _⟩ => H.agreeLe h

end Calculus.Alg.Scoped
