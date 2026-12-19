import Calculus.Alg.Retract.Fix
import Calculus.Dynamo.Alg.Retract.Bound
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The meaning of a scope is the solution of its frame

The frame of a scope reads each entry from its normal form (`nf`), so an alias entry is the body
of the entry that it names, and each entry is guarded. The frame is a system of retracts over the
entries of the scope, and the solution of the system is `Retract.solve`.

* `Scoped.frame_cls`: on the fragment of the grounds, `opaque`, `never`, the list and the object,
  each entry of the frame is a guarded operator of `Retract.Cls`, so one derivation bounds the
  frame (`Scoped.frame_bounded`).
* `Scoped.frame_square`: entry `i` of the frame at an environment has the maps of the body of entry
  `i` over the encodings of the environment and of the frame at the earlier entries. A child of a
  `down` node is an entry, and no `keep` node of the fragment has a child, so the square needs no
  congruence. The object needs the fill typing of its children (`Scoped.SFills`).
* `Scoped.fragment_meaning`: under the fill typing at the limit of the frame, each entry of the
  solution of the scope is the solution of the frame, as a codec, at every table. The limit is a
  fixed point of the frame (`Retract.limit_fix`), the square carries the fixed point to the body
  of the scope, `scope_solution` gives each fixed point the maps of the solution of the scope, and
  `SSys.sol_eq` recovers the held set and the member from the maps.

`kidsClosed_meaning`, `petStore_meaning` and `aliasClosed_meaning` are three instances: one
recursive entry, two names that reach each other, and an alias above every guard.
-/

namespace Calculus

open Alg

/-- **The retract of a ground**: the base, or the literal. -/
def groundRetract : Ground → Retract Attr
  | .base k => baseRetract k
  | .literal k v => literalRetract k v

/-- The square of a ground: the two rows of `groundCodec`. -/
theorem groundRetract_square :
    ∀ g, ((groundRetract g).codec (M := Member)).f = (groundCodec g).f
  | .base k => baseRetract_square k
  | .literal k v => literalRetract_square k v

namespace Scoped

open Alg.Scoped

/-! ## The frame of a scope -/

/-- The prefix positions of a list. -/
def listPre (a : Nat) (s : Fin 2) (b : Nat) : List (Fin a ⊕ Fin s ⊕ Fin b) :=
  List.ofFn fun p => .inl p

/-- The spread position of a list. -/
def listSpread (a : Nat) (s : Fin 2) (b : Nat) : Option (Fin a ⊕ Fin s ⊕ Fin b) :=
  optOf s fun p => .inr (.inl p)

/-- The suffix positions of a list. -/
def listSuf (a : Nat) (s : Fin 2) (b : Nat) : List (Fin a ⊕ Fin s ⊕ Fin b) :=
  List.ofFn fun p => .inr (.inr p)

/-- The field of a slot mode at a position. -/
def modeField {ι : Type} : SlotMode dynSig → ι → Field ι
  | .req, i => .req i
  | .opt, i => .opt i
  | .fill c, i => .fill i c

/-- The table of an object over its positions. -/
def objTable (fs : Finset String) (md : {x // x ∈ fs} → SlotMode dynSig) (s : Fin 2) :
    MapOf (Field ({x // x ∈ fs} ⊕ Fin s)) :=
  ⟨fs, fun x => modeField (md x) (.inl x)⟩

/-- The rest of an object over its positions. -/
def objRest (fs : Finset String) (s : Fin 2) : Option ({x // x ∈ fs} ⊕ Fin s) :=
  optOf s fun p => .inr p

/-- **The former of an operation of the fragment** over the retracts of its positions. An
    operation out of the fragment gives the empty retract. -/
def former : (o : TOp dynSig) → (o.Pos → Retract Attr) → Retract Attr
  | .prim g, _ => groundRetract g
  | .opaq, _ => idRetract
  | .never, _ => Retract.empty
  | .list a s b, rs =>
    listRetract ((listPre a s b).map rs) ((listSpread a s b).map rs) ((listSuf a s b).map rs)
  | .obj fs md s, rs => objectRetract ((objTable fs md s).map (Field.map rs)) ((objRest fs s).map rs)
  | _, _ => Retract.empty

/-- A wall gives the empty retract. -/
theorem former_wall {o : TOp dynSig} (h : (TSig dynSig).kind o = .wall)
    (rs : o.Pos → Retract Attr) : former o rs = Retract.empty := by
  cases o <;> first | rfl | exact nomatch h

/-- **The frame of a flat term** over an environment of `n` entries. -/
def frameFlat {n : Nat} :
    Flat (TSig dynSig).Op (TSig dynSig).Pos n → (Fin n → Retract Attr) → Retract Attr
  | .leaf j, ρ => ρ j
  | .node o args, ρ => former o fun p => frameFlat (args p) ρ

/-- **The frame of a stratified term**: a child of a `down` node is an entry of `ρw`, and a leaf
    is an entry of `ρk`. -/
def frameSFlat {w k : Nat} :
    SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k → (Fin w → Retract Attr) →
      (Fin k → Retract Attr) → Retract Attr
  | .leaf j, _, ρk => ρk j
  | .node o _ args, ρw, ρk => former o fun p => frameSFlat (args p) ρw ρk
  | .down o _ args, ρw, _ => former o fun p => ρw (args p)
  | .wall _ _ _, _, _ => Retract.empty

/-- The frame of an inlined term is the frame of the stratified term over the frames of the
    inlined terms. -/
theorem frameFlat_inl {n w k : Nat} (ρ : Fin n → Retract Attr) :
    ∀ (t : SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k)
      (σw : Fin w → Flat (TSig dynSig).Op (TSig dynSig).Pos n)
      (σk : Fin k → Flat (TSig dynSig).Op (TSig dynSig).Pos n),
    frameFlat (t.inl σw σk) ρ =
      frameSFlat t (fun j => frameFlat (σw j) ρ) (fun j => frameFlat (σk j) ρ)
  | .leaf _, _, _ => rfl
  | .node o _ args, σw, σk =>
    congrArg (former o) (funext fun p => frameFlat_inl ρ (args p) σw σk)
  | .down _ _ _, _, _ => rfl
  | .wall _ h _, _, _ => former_wall h _

/-- **The frame of a scope**: entry `i` is the frame of the normal form of entry `i`. -/
def frame {N : Nat} (sc : SSys (TSig dynSig) N) (ρ : Fin N → Retract Attr) :
    Fin N → Retract Attr := fun i =>
  frameFlat (nf (TSig dynSig) sc i) ρ

/-- Entry `i` of the frame is the frame of its body over the frames of the earlier entries. -/
theorem frame_eq {N : Nat} (sc : SSys (TSig dynSig) N) (ρ : Fin N → Retract Attr) (i : Fin N) :
    frame sc ρ i = frameSFlat (sc i) ρ fun j => frame sc ρ (Fin.castLE (Nat.le_of_lt i.isLt) j) :=
  (congrArg (frameFlat · ρ) (nf_eq sc i)).trans (frameFlat_inl ρ (sc i) Flat.leaf _)

/-! ## The fragment, and the class -/

/-- The operations of the fragment, with the fill constants bounded by `D`. -/
def FragOp (D : Nat) : TOp dynSig → Prop
  | .prim _ => True
  | .opaq => True
  | .never => True
  | .list _ _ _ => True
  | .obj _ md _ => ∀ x c, md x = .fill c → Attr.depth c ≤ D
  | _ => False

/-- A flat term of the fragment. -/
def FragFlat (D : Nat) {n : Nat} : Flat (TSig dynSig).Op (TSig dynSig).Pos n → Prop
  | .leaf _ => True
  | .node o args => FragOp D o ∧ ∀ p, FragFlat D (args p)

/-- **A stratified term of the fragment**: no wall. -/
def FragSFlat (D : Nat) {w k : Nat} :
    SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k → Prop
  | .leaf _ => True
  | .node o _ args => FragOp D o ∧ ∀ p, FragSFlat D (args p)
  | .down o _ _ => FragOp D o
  | .wall _ _ _ => False

/-- An inlined term of the fragment is in the fragment. -/
theorem fragFlat_inl {D n w k : Nat} :
    ∀ (t : SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k)
      (σw : Fin w → Flat (TSig dynSig).Op (TSig dynSig).Pos n)
      (σk : Fin k → Flat (TSig dynSig).Op (TSig dynSig).Pos n),
    FragSFlat D t → (∀ j, FragFlat D (σw j)) → (∀ j, FragFlat D (σk j)) →
      FragFlat D (t.inl σw σk)
  | .leaf j, _, _, _, _, hk => hk j
  | .node _ _ args, σw, σk, ⟨ho, ha⟩, hw, hk =>
    ⟨ho, fun p => fragFlat_inl (args p) σw σk (ha p) hw hk⟩
  | .down _ _ args, _, _, ho, hw, _ => ⟨ho, fun p => hw (args p)⟩
  | .wall _ _ _, _, _, h, _, _ => h.elim

/-- Each entry of the normal form of a scope of the fragment is in the fragment. -/
theorem frag_nf {D N : Nat} (sc : SSys (TSig dynSig) N) (h : ∀ i, FragSFlat D (sc i)) :
    ∀ i, FragFlat D (nf (TSig dynSig) sc i) := by
  intro ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [nf_eq]
    exact fragFlat_inl _ _ _ (h _) (fun _ => trivial) fun j => ih j.val j.isLt _

/-- The flag of a flat term: a node is guarded. -/
def flagFlat {n : Nat} : Flat (TSig dynSig).Op (TSig dynSig).Pos n → Bool
  | .leaf _ => false
  | .node _ _ => true

/-- A guarded flat term has the flag. -/
theorem flagFlat_of_guarded {n : Nat} :
    ∀ t : Flat (TSig dynSig).Op (TSig dynSig).Pos n, t.Guarded (TSig dynSig) → flagFlat t = true
  | .leaf _, h => nomatch h
  | .node _ _, _ => rfl

/-- The fill constants of the table of an object are bounded by `D`. -/
theorem objTable_fill {D : Nat} {fs : Finset String} {md : {x // x ∈ fs} → SlotMode dynSig}
    {s : Fin 2} (ho : ∀ x c, md x = .fill c → Attr.depth c ≤ D) :
    ∀ k i c, (objTable fs md s).at k = some (.fill i c) → Attr.depth c ≤ D := by
  intro k i c h
  obtain ⟨hk, hg⟩ := MapOf.at_eq_some.mp h
  have hg' : modeField (md ⟨k, hk⟩) (Sum.inl ⟨k, hk⟩) = Field.fill i c := hg
  revert hg'
  rcases hm : md ⟨k, hk⟩ with _ | _ | c'
  · intro hg'; exact nomatch hg'
  · intro hg'; exact nomatch hg'
  · intro hg'; rw [← (Field.fill.inj hg').2]; exact ho _ _ hm

/-- **Each flat term of the fragment is an operator of the class**, with its flag. -/
theorem frag_cls (D : Nat) {n : Nat} (t : Flat (TSig dynSig).Op (TSig dynSig).Pos n)
    (ht : FragFlat D t) : Retract.Cls Attr.depth D (κ := Fin n) (flagFlat t) (frameFlat t) := by
  induction t with
  | leaf j => exact Retract.Cls.ref j
  | node o args ih =>
    obtain ⟨ho, ha⟩ := ht
    cases o with
    | prim g => exact Retract.Cls.const (groundRetract g)
    | opaq => exact Retract.Cls.const idRetract
    | never => exact Retract.Cls.const Retract.empty
    | list a s b =>
      exact Retract.Cls.guard (fun rs => listRetract ((listPre a s b).map rs)
          ((listSpread a s b).map rs) ((listSuf a s b).map rs))
        (Retract.contractive_of_guarded (listRetract_guarded _ _ _ D)) (listRetract_monoFormer _ _ _)
        (E := fun p => frameFlat (args p)) (fun p => ih p (ha p))
    | obj fs md s =>
      exact Retract.Cls.guard (fun rs => objectRetract ((objTable fs md s).map (Field.map rs))
          ((objRest fs s).map rs))
        (Retract.contractive_of_guarded (objectRetract_guarded _ _ D (objTable_fill ho)))
        (objectRetract_monoFormer _ _)
        (E := fun p => frameFlat (args p)) (fun p => ih p (ha p))
    | _ => exact ho.elim

/-- **Each entry of the frame of a scope of the fragment is a guarded operator of the class**
    over the entries of the scope. -/
theorem frame_cls {N : Nat} (sc : SSys (TSig dynSig) N) (D : Nat) (h : ∀ i, FragSFlat D (sc i))
    (i : Fin N) : Retract.Cls Attr.depth D (κ := Fin N) true fun s => frame sc s i := by
  have hc := frag_cls D (nf (TSig dynSig) sc i) (frag_nf sc h i)
  rw [flagFlat_of_guarded _ (nf_guarded sc i)] at hc
  exact hc

/-! ## The square of each body at an environment -/

/-- **The fill typing of an operation at its children**: each fill child writes its constant. -/
def fillsOp : (o : TOp dynSig) → (o.Pos → Retract Attr) → Prop
  | .obj _ md _, rs => ∀ x c, md x = .fill c → (rs (.inl x)).A c = true
  | _, _ => True

/-- **The fill typing of a stratified term** at the environment of its `down` children. -/
def SFills {w k : Nat} (ρw : Fin w → Retract Attr) :
    SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k → Prop
  | .leaf _ => True
  | .node _ _ args => ∀ p, SFills ρw (args p)
  | .down o _ args => fillsOp o fun p => ρw (args p)
  | .wall _ _ _ => True

/-- The field of a slot mode over a family of retracts is the field of the meaning. -/
theorem sem_modeField {ι : Type} (rs : ι → Retract Attr) :
    ∀ (m : SlotMode dynSig) (i : ι),
      FieldRetract.sem (Field.map rs (modeField m i)) = mkField (B := dynSig) m (rs i).codec
  | .req, _ => rfl
  | .opt, _ => rfl
  | .fill _, _ => rfl

/-- The square of the list over a family of positions. -/
theorem list_square (a : Nat) (s : Fin 2) (b : Nat) (rs : Fin a ⊕ Fin s ⊕ Fin b → Retract Attr) :
    ((listRetract ((listPre a s b).map rs) ((listSpread a s b).map rs)
        ((listSuf a s b).map rs)).codec (M := Member)).f =
      (listCodec (List.ofFn fun p => (rs (.inl p)).codec)
        (optOf s fun p => (rs (.inr (.inl p))).codec)
        (List.ofFn fun p => (rs (.inr (.inr p))).codec)).f := by
  rw [listRetract_square, List.map_map, List.map_map, Option.map_map]
  rw [listPre, listSuf, listSpread, List.map_ofFn, List.map_ofFn, ← optOf_map]
  rfl

/-- The square of the object over a family of positions, under the fill typing of the children. -/
theorem obj_square (fs : Finset String) (md : {x // x ∈ fs} → SlotMode dynSig) (s : Fin 2)
    (rs : {x // x ∈ fs} ⊕ Fin s → Retract Attr)
    (hf : ∀ x c, md x = .fill c → (rs (.inl x)).A c = true) :
    ((objectRetract ((objTable fs md s).map (Field.map rs)) ((objRest fs s).map rs)).codec
        (M := Member)).f =
      (objectCodec ⟨fs, fun x => mkField (B := dynSig) (md x) (rs (.inl x)).codec⟩
        (restOf (B := dynSig) s fun p => (rs (.inr p)).codec)).f := by
  have hsem : objectRetract.semT ((objTable fs md s).map (Field.map rs)) =
      ⟨fs, fun x => mkField (B := dynSig) (md x) (rs (.inl x)).codec⟩ :=
    congrArg (MapOf.mk fs) (funext fun x => sem_modeField rs (md x) (.inl x))
  have hrest : objectRetract.restSem ((objRest fs s).map rs) =
      restOf (B := dynSig) s fun p => (rs (.inr p)).codec := by
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hty : FillWrites (objectRetract.semT ((objTable fs md s).map (Field.map rs))) := by
    rw [hsem]
    intro k c v h
    obtain ⟨hk, hg⟩ := MapOf.at_eq_some.mp h
    have hg' : mkField (B := dynSig) (md ⟨k, hk⟩) (rs (.inl ⟨k, hk⟩)).codec = FieldSem.fill c v :=
      hg
    revert hg'
    rcases hm : md ⟨k, hk⟩ with _ | _ | c'
    · intro hg'; exact nomatch hg'
    · intro hg'; exact nomatch hg'
    · intro hg'
      obtain ⟨rfl, rfl⟩ := FieldSem.fill.inj hg'
      rw [Retract.codec_e_isSome]
      exact hf _ _ hm
  rw [objectRetract_square _ _ hty, hsem, hrest]

variable (τ : (s : Bool) → TableAt dynSig s)

/-- **The square of a former of the fragment**: the encoding of the former has the maps of the run
    of the operation over the encodings of its children, under the fill typing of the children. -/
theorem former_square {D : Nat} (o : TOp dynSig) (ho : FragOp D o) (rs : o.Pos → Retract Attr)
    (hf : fillsOp o rs) :
    ((former o rs).codec (M := Member)).f = (TOp.run τ o fun p => (rs p).codec).f := by
  cases o with
  | prim g => exact groundRetract_square g
  | opaq => exact idRetract_square
  | never => exact never_square
  | list a s b => exact list_square a s b rs
  | obj fs md s => exact obj_square fs md s rs hf
  | _ => exact ho.elim

/-- **The square of a body at an environment**: the encoding of the frame of a stratified term of
    the fragment has the maps of the interpretation of the term over the encodings, under the fill
    typing at the environment. -/
theorem frameSFlat_square {D w k : Nat} (ρw : Fin w → Retract Attr) (ρk : Fin k → Retract Attr) :
    ∀ t : SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k, FragSFlat D t →
      SFills ρw t →
      ((frameSFlat t ρw ρk).codec (M := Member)).f =
        (t.interp (TStep τ) (fun j => (ρw j).codec) (fun j => (ρk j).codec)).f
  | .leaf _, _, _ => rfl
  | .node o h _, ⟨ho, _⟩, _ => by
    cases o with
    | prim g => exact groundRetract_square g
    | opaq => exact idRetract_square
    | never => exact never_square
    | list _ _ _ => exact nomatch h
    | obj _ _ _ => exact nomatch h
    | _ => exact ho.elim
  | .down o _ args, ho, hf => former_square τ o ho (fun p => ρw (args p)) hf
  | .wall _ _ _, h, _ => h.elim

/-- **The square at the scope**: entry `i` of the frame at `ρ` has the maps of the body of entry
    `i` over the encodings of `ρ` and of the frame at the earlier entries. -/
theorem frame_square {D N : Nat} (sc : SSys (TSig dynSig) N) (hfrag : ∀ i, FragSFlat D (sc i))
    (ρ : Fin N → Retract Attr) (hf : ∀ i, SFills ρ (sc i)) (i : Fin N) :
    ((frame sc ρ i).codec (M := Member)).f =
      ((sc i).interp (TStep τ) (fun j => (ρ j).codec)
        fun j => (frame sc ρ (Fin.castLE (Nat.le_of_lt i.isLt) j)).codec).f := by
  rw [frame_eq]
  exact frameSFlat_square τ ρ _ (sc i) (hfrag i) (hf i)

/-! ## The meaning of a scope of the fragment -/

/-- **The frame of a scope of the fragment is monotone and bounded** at `depth v + D + 1`, by one
    derivation. -/
theorem frame_bounded {N D : Nat} (sc : SSys (TSig dynSig) N) (hfrag : ∀ i, FragSFlat D (sc i)) :
    (∀ i, Retract.MonoFormer fun s => frame sc s i) ∧
      Retract.Bounded (frame sc) fun v => Attr.depth v + D + 1 :=
  Retract.bounded_of_cls (frame_cls sc D hfrag)

/-- **The limit of the frame** of a scope of the fragment. -/
def frameLimit {N D : Nat} (sc : SSys (TSig dynSig) N) (hfrag : ∀ i, FragSFlat D (sc i)) :
    Fin N → Retract Attr :=
  Retract.limit (frame_bounded sc hfrag).1 (frame_bounded sc hfrag).2 (fun _ => Member.L)

/-- The limit has the maps of the frame at the limit. -/
theorem frameLimit_f {N D : Nat} (sc : SSys (TSig dynSig) N) (hfrag : ∀ i, FragSFlat D (sc i))
    (i : Fin N) :
    ((frameLimit sc hfrag i).codec (M := Member)).f =
      ((frame sc (frameLimit sc hfrag) i).codec (M := Member)).f :=
  (Retract.limit_codec_f _ _ _ i).trans
    (Retract.limit_fix (frame_cls sc D hfrag) (frame_bounded sc hfrag).1
      (frame_bounded sc hfrag).2 _ i).symm

/-- **The meaning of a scope of the fragment is the solution of its frame**: under the fill typing
    at the limit, each entry of the solution of the scope is the solution of the frame, as a
    codec, at every table. -/
theorem fragment_meaning {N D : Nat} (sc : SSys (TSig dynSig) N)
    (hfrag : ∀ i, FragSFlat D (sc i)) (hty : ∀ i, SFills (frameLimit sc hfrag) (sc i))
    (i : Fin N) :
    sc.sol (TStep τ) Mean.d i = Retract.solve (frame sc) (fun v => Attr.depth v + D + 1) i := by
  have hfix : SIsFix (TStep τ) sc fun j => (frameLimit sc hfrag j).codec := by
    intro j
    rw [frameLimit_f sc hfrag j, frame_square τ sc hfrag _ hty j]
    exact SFlat.interp_f_congr (TStep_lawful τ) (sc j) (fun _ => rfl)
      fun l => (frameLimit_f sc hfrag _).symm
  have h0 := (scope_solution Mean.d_pos (TStep_lawful τ) sc).2 _
    ((sisFix_iff_graph sc _).mp hfix) i
  exact SSys.sol_eq sc i
    (fun v => congrArg (· = true) (Retract.codec_e_isSome (M := Member)
      (r := Retract.stage (frame sc) (Attr.depth v + D + 1) i) (v := v)).symm)
    rfl (h0.symm.trans (Retract.limit_codec_f _ _ _ i))

end Scoped

/-- **The meaning of a closed codec of the fragment is the solution of its frame** at the root,
    at each caller table. -/
theorem Closed.meaning_frame {D : Nat} (t : Closed) (hfrag : ∀ i, Scoped.FragSFlat D (t.scope i))
    (hty : ∀ i, Scoped.SFills (Scoped.frameLimit t.scope hfrag) (t.scope i)) (α : Table) :
    t.meaning α = Retract.solve (Scoped.frame t.scope) (fun v => Attr.depth v + D + 1) t.root :=
  Scoped.fragment_meaning _ t.scope hfrag hty t.root

/-! ## The instances -/

/-- **The recursive scope**: entry `0` is an object with one fill field `kids` over entry `1`, with
    the empty list as its constant, and entry `1` is the array of entry `0`. -/
def kidsClosed : Closed :=
  Closed.two (.object (Scoped.Body.mk {"kids"} (fun _ => .fill 1 (.l [])) none)) (.array 0)

/-- The scope of `kidsClosed` is in the fragment, with `D = 2`. -/
theorem kidsClosed_frag : ∀ i, Scoped.FragSFlat 2 (kidsClosed.scope i)
  | ⟨0, _⟩ => fun _ c h => by rw [← Alg.Scoped.SlotMode.fill.inj h]; exact Nat.le_refl _
  | ⟨1, _⟩ => trivial

/-- The array of `kidsClosed` writes the empty list at the limit. -/
theorem kidsClosed_fill :
    (Scoped.frameLimit kidsClosed.scope kidsClosed_frag ⟨1, by decide⟩).A (.l []) = true := by
  have h1 : ((Scoped.frameLimit kidsClosed.scope kidsClosed_frag ⟨1, by decide⟩).codec
      (M := Member)).e (.l []) = ((Scoped.frame kidsClosed.scope
        (Scoped.frameLimit kidsClosed.scope kidsClosed_frag) ⟨1, by decide⟩).codec
          (M := Member)).e (.l []) :=
    congrFun (congrFun (Scoped.frameLimit_f kidsClosed.scope kidsClosed_frag _) .host) (.l [])
  have h2 := congrArg Option.isSome h1
  rw [Retract.codec_e_isSome] at h2
  rw [h2]
  decide

/-- The fill of `kidsClosed` is typed at the limit. -/
theorem kidsClosed_typed : ∀ i, Scoped.SFills (Scoped.frameLimit kidsClosed.scope kidsClosed_frag)
    (kidsClosed.scope i)
  | ⟨0, _⟩ => fun _ c h => by rw [← Alg.Scoped.SlotMode.fill.inj h]; exact kidsClosed_fill
  | ⟨1, _⟩ => trivial

/-- **The meaning of the recursive scope is the solution of its frame**, as a codec: each field,
    at each caller table. -/
theorem kidsClosed_meaning (α : Table) :
    kidsClosed.meaning α =
      Retract.solve (Scoped.frame kidsClosed.scope) (fun v => Attr.depth v + 2 + 1) kidsClosed.root :=
  Closed.meaning_frame kidsClosed kidsClosed_frag kidsClosed_typed α

/-- A map with the one name `kids`. -/
def kidsOf (x : Attr) : Attr := .m {"kids"} fun _ => x

/-- **The meaning writes a map of the empty list of kids**: the control of `kidsClosed_meaning`. The
    kernel decides the write of the frame. -/
theorem kidsClosed_writes (α : Table) :
    ((kidsClosed.meaning α).e (kidsOf (.l []))).isSome = true := by
  rw [kidsClosed_meaning]; decide

/-- Entry `0` of `petStore`: a pet with a fill field `owners`, the list of entry `1`, with the empty
    list as its constant. -/
def petScope0 : Scoped.Term 4 0 := .object (Scoped.Body.mk {"owners"} (fun _ => .fill 1 (.l [])) none)

/-- Entry `2` of `petStore`: an owner with a required field `pets`, the list of entry `3`. -/
def petScope2 : Scoped.Term 4 2 := .object (Scoped.Body.mk {"pets"} (fun _ => .req 3) none)

/-- **A scope with two names that reach each other**: a pet, the list of its owners, an owner, and
    the list of the pets of the owner. -/
def petScope : SSys (Scoped.TSig dynSig) 4 := fun i => match i with
  | ⟨0, _⟩ => petScope0
  | ⟨1, _⟩ => (.array 2 : Scoped.Term 4 1)
  | ⟨2, _⟩ => petScope2
  | ⟨3, _⟩ => (.array 0 : Scoped.Term 4 3)

/-- The PetStore codec: the pet at its root. -/
def petStore : Closed := ⟨4, petScope, 0⟩

/-- The scope of `petStore` is in the fragment, with `D = 2`. -/
theorem petStore_frag : ∀ i, Scoped.FragSFlat 2 (petScope i)
  | ⟨0, _⟩ => fun _ c h => by rw [← Alg.Scoped.SlotMode.fill.inj h]; exact Nat.le_refl _
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => fun _ _ h => nomatch h
  | ⟨3, _⟩ => trivial

/-- The list of owners of `petStore` writes the empty list at the limit. -/
theorem petStore_fill : (Scoped.frameLimit petScope petStore_frag 1).A (.l []) = true := by
  have h1 : ((Scoped.frameLimit petScope petStore_frag 1).codec (M := Member)).e (.l []) =
      ((Scoped.frame petScope (Scoped.frameLimit petScope petStore_frag) 1).codec
        (M := Member)).e (.l []) :=
    congrFun (congrFun (Scoped.frameLimit_f petScope petStore_frag 1) .host) (.l [])
  have h2 := congrArg Option.isSome h1
  rw [Retract.codec_e_isSome] at h2
  rw [h2]
  decide

/-- The fill of `petStore` is typed at the limit. -/
theorem petStore_typed : ∀ i, Scoped.SFills (Scoped.frameLimit petScope petStore_frag) (petScope i)
  | ⟨0, _⟩ => fun _ c h => by rw [← Alg.Scoped.SlotMode.fill.inj h]; exact petStore_fill
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => fun _ _ h => nomatch h
  | ⟨3, _⟩ => trivial

/-- **The meaning of the PetStore scope is the solution of its frame** at the pet. -/
theorem petStore_meaning (α : Table) :
    petStore.meaning α = Retract.solve (Scoped.frame petScope) (fun v => Attr.depth v + 2 + 1) 0 :=
  Closed.meaning_frame petStore petStore_frag petStore_typed α

/-- A pet with the list `x` of owners. -/
def petOf (x : Attr) : Attr := .m {"owners"} fun _ => x

/-- An owner with the list `x` of pets. -/
def ownerOf (x : Attr) : Attr := .m {"pets"} fun _ => x

/-- **The controls of `petStore_meaning`**, decided by the kernel through the frame: a pet with an
    empty list of owners, and a pet with one owner who has no pet, are written; a pet whose list of
    owners holds a string is not. -/
theorem petStore_writes (α : Table) :
    ((petStore.meaning α).e (petOf (.l []))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [ownerOf (.l [])]))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [.s "x"]))).isSome = false := by
  rw [petStore_meaning]; decide

/-- **A scope with an alias**: entry `0` is the array of entry `1`, and entry `1` names entry `0`
    above every guard. The frame of entry `1` is read from its normal form, the array of entry
    `1`. -/
def aliasScope : SSys (Scoped.TSig dynSig) 2 := fun i => match i with
  | ⟨0, _⟩ => (.array 1 : Scoped.Term 2 0)
  | ⟨1, _⟩ => (.ref 0 : Scoped.Term 2 1)

/-- The alias codec: the alias entry at its root. -/
def aliasClosed : Closed := ⟨2, aliasScope, 1⟩

/-- The scope of `aliasClosed` is in the fragment, with `D = 0`. -/
theorem aliasClosed_frag : ∀ i, Scoped.FragSFlat 0 (aliasScope i)
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial

/-- The scope of `aliasClosed` has no fill. -/
theorem aliasClosed_typed :
    ∀ i, Scoped.SFills (Scoped.frameLimit aliasScope aliasClosed_frag) (aliasScope i)
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial

/-- **The alias entry has the meaning of the solution of the frame** at entry `1`. -/
theorem aliasClosed_meaning (α : Table) :
    aliasClosed.meaning α =
      Retract.solve (Scoped.frame aliasScope) (fun v => Attr.depth v + 0 + 1) 1 :=
  Closed.meaning_frame aliasClosed aliasClosed_frag aliasClosed_typed α

/-- **The controls of `aliasClosed_meaning`**: the alias writes a list of lists, and refuses a list
    of a string. -/
theorem aliasClosed_writes (α : Table) :
    ((aliasClosed.meaning α).e (.l [.l [], .l [.l []]])).isSome = true ∧
      ((aliasClosed.meaning α).e (.l [.s "x"])).isSome = false := by
  rw [aliasClosed_meaning]; decide

end Calculus
