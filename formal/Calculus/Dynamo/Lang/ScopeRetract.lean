import Calculus.Dynamo.Alg.Retract.Grounds
import Calculus.Dynamo.Alg.Retract.Lists
import Calculus.Dynamo.Alg.Retract.Objects
import Calculus.Dynamo.Lang.ScopeSound

/-!
# The frame of a scope, and the core of its meaning

The frame of a scope reads each entry from its normal form (`nf`), so an alias entry is the body
of the entry that it names, and each entry is guarded. The frame is a system of retracts over the
entries of the scope.

* `Scoped.frame_square`: entry `i` of the frame at an environment has the maps of the body of entry
  `i` over the encodings of the environment and of the frame at the earlier entries. A child of a
  `down` node is an entry, and no `keep` node of the fragment has a child, so the square needs no
  congruence. The object needs the fill typing of its children (`Scoped.SFills`).
* `kidsClosed_core`, `petStore_core` and `aliasClosed_core`: the maps of the core of the meaning
  are the maps of the meaning, from `Closed.soundCore` and `Retract.core_maps_iff`. The three
  scopes are one recursive entry, two names that reach each other, and an alias above every guard.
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

/-! ## The fragment -/

/-- The operations of the fragment, with the fill constants bounded by `D`. -/
def FragOp (D : Nat) : TOp dynSig → Prop
  | .prim _ => True
  | .opaq => True
  | .never => True
  | .list _ _ _ => True
  | .obj _ md _ => ∀ x c, md x = .fill c → Attr.depth c ≤ D
  | _ => False

/-- **A stratified term of the fragment**: no wall. -/
def FragSFlat (D : Nat) {w k : Nat} :
    SFlat (TSig dynSig).Op (TSig dynSig).Pos (TSig dynSig).kind w k → Prop
  | .leaf _ => True
  | .node o _ args => FragOp D o ∧ ∀ p, FragSFlat D (args p)
  | .down o _ _ => FragOp D o
  | .wall _ _ _ => False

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

end Scoped

/-! ## The instances -/

/-- **The recursive scope**: entry `0` is an object with one fill field `kids` over entry `1`, with
    the empty list as its constant, and entry `1` is the array of entry `0`. -/
def kidsClosed : Closed :=
  Closed.two (.object (Scoped.Body.mk {"kids"} (fun _ => .fill 1 (.l [])) none)) (.array 0)

/-- A map with the one name `kids`. -/
def kidsOf (x : Attr) : Attr := .m {"kids"} fun _ => x

/-- **The core of the meaning of the recursive scope has the maps of the meaning**, at each caller
    table. -/
theorem kidsClosed_core (α : Table) :
    ((Retract.core (kidsClosed.meaning α)).codec (M := Member)).f = (kidsClosed.meaning α).f := by
  have hL := Closed.soundCore (α := α) (t := kidsClosed)
    (fun i => match i with
      | ⟨0, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨1, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩)
    ⟨rfl, fun _ _ i => match i with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial⟩
  exact (Retract.core_maps_iff _).mpr ⟨hL.retract, hL.canon⟩

/-- **The meaning writes a map of the empty list of kids**: the control of `kidsClosed_core`. The
    kernel decides the write of the meaning. -/
theorem kidsClosed_writes (α : Table) :
    ((kidsClosed.meaning α).e (kidsOf (.l []))).isSome = true := rfl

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

/-- A pet with the list `x` of owners. -/
def petOf (x : Attr) : Attr := .m {"owners"} fun _ => x

/-- An owner with the list `x` of pets. -/
def ownerOf (x : Attr) : Attr := .m {"pets"} fun _ => x

/-- **The core of the meaning of the PetStore scope has the maps of the meaning** at the pet, at
    each caller table. -/
theorem petStore_core (α : Table) :
    ((Retract.core (petStore.meaning α)).codec (M := Member)).f = (petStore.meaning α).f := by
  have hL := Closed.soundCore (α := α) (t := petStore)
    (fun i => match i with
      | ⟨0, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨1, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨2, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨3, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩)
    ⟨rfl, fun _ _ i => match i with
      | ⟨0, _⟩ => trivial
      | ⟨1, _⟩ => trivial
      | ⟨2, _⟩ => trivial
      | ⟨3, _⟩ => trivial⟩
  exact (Retract.core_maps_iff _).mpr ⟨hL.retract, hL.canon⟩

/-- **The controls of `petStore_core`**, decided by the kernel on the meaning: a pet with an empty
    list of owners, and a pet with one owner who has no pet, are written; a pet whose list of
    owners holds a string is not. -/
theorem petStore_writes (α : Table) :
    ((petStore.meaning α).e (petOf (.l []))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [ownerOf (.l [])]))).isSome = true ∧
      ((petStore.meaning α).e (petOf (.l [.s "x"]))).isSome = false := ⟨rfl, rfl, rfl⟩

/-- **A scope with an alias**: entry `0` is the array of entry `1`, and entry `1` names entry `0`
    above every guard. The frame of entry `1` is read from its normal form, the array of entry
    `1`. -/
def aliasScope : SSys (Scoped.TSig dynSig) 2 := fun i => match i with
  | ⟨0, _⟩ => (.array 1 : Scoped.Term 2 0)
  | ⟨1, _⟩ => (.ref 0 : Scoped.Term 2 1)

/-- The alias codec: the alias entry at its root. -/
def aliasClosed : Closed := ⟨2, aliasScope, 1⟩

/-- **The core of the meaning of the alias entry has the maps of the meaning**, at each caller
    table. -/
theorem aliasClosed_core (α : Table) :
    ((Retract.core (aliasClosed.meaning α)).codec (M := Member)).f = (aliasClosed.meaning α).f := by
  have hL := Closed.soundCore (α := α) (t := aliasClosed)
    (fun i => match i with
      | ⟨0, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) rfl⟩
      | ⟨1, _⟩ => ⟨_, _, Alg.Scoped.Typed.ref (B := dynSig) _⟩)
    ⟨rfl, fun _ _ i => match i with | ⟨0, _⟩ => trivial | ⟨1, _⟩ => trivial⟩
  exact (Retract.core_maps_iff _).mpr ⟨hL.retract, hL.canon⟩

/-- **The controls of `aliasClosed_core`**: the alias writes a list of lists, and refuses a list
    of a string. -/
theorem aliasClosed_writes (α : Table) :
    ((aliasClosed.meaning α).e (.l [.l [], .l [.l []]])).isSome = true ∧
      ((aliasClosed.meaning α).e (.l [.s "x"])).isSome = false := ⟨rfl, rfl⟩

end Calculus
