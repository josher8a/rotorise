import Calculus.Dynamo.Analysis.ScopeCompat
import Calculus.Dynamo.Analysis.ScopeOrthogonality
import Calculus.Dynamo.Lang.ScopeEquations

/-!
# Compatibility of closed codecs, at the witnesses

The witnesses of agreement as closed codecs. Two pairs, `shout | string('X')` and
`boolean | flipBool`, read one attribute to two values, and without agreement the order of the
options is observable.

The adapter of each witness cancels over the codec of the inner term, and `Closed.sound` carries
that cancellation to the lawfulness of the closed codec. `Closed.compatPair` decides each pair at
the term, with no oracle.

An older reading of `shoutClosed` below the field of an object (`shoutField`) is typed, and
`Closed.soundCore` proves its core laws. Its migration moves the stored `"X"` to the current `"x"`,
so it is not lawful.
-/

namespace Calculus

variable {α : Table}

/-- **A closed primitive is typed.** -/
theorem Scoped.typedC_prim (τ : (s : Bool) → Alg.TableAt dynSig s) (g : Ground) :
    ∃ T μ, Alg.Scoped.TypedC τ (Scoped.Graph.Term.prim g : Scoped.Graph.Term 0) T μ :=
  ⟨_, _, Alg.Scoped.TypedC.node (B := dynSig) (o := .prim g) (T := Empty.elim) (μ := Empty.elim)
    (fun p => p.elim) rfl⟩

/-- **A `held` of two primitives is typed** at every environment. -/
theorem Scoped.typed_heldPrim {w k : Nat} (τ : (s : Bool) → Alg.TableAt dynSig s)
    (ρw : Fin w → Codec) (ρk : Fin k → Codec) (g g' : Ground)
    (k₀ : DynGen × Bool) (ks : List (DynGen × Bool)) :
    ∃ T μ, Alg.Scoped.Typed τ ρw ρk
      (Scoped.Term.held false (.prim g) (.prim g') k₀ ks : Scoped.Term w k) T μ := by
  obtain ⟨T1, μ1, h1⟩ := Scoped.typedC_prim τ g
  obtain ⟨T2, μ2, h2⟩ := Scoped.typedC_prim τ g'
  exact ⟨_, _, Alg.Scoped.Typed.wall (B := dynSig) (o := .held false k₀ ks)
    (T := fun p => match p with | true => T1 | false => T2)
    (μ := fun p => match p with | true => μ1 | false => μ2)
    (fun p => match p with
      | true => h1
      | false => h2) rfl⟩

/-- **A closed `held` of two primitives is typed.** -/
theorem Closed.typed_heldPrim (g g' : Ground) (k₀ : DynGen × Bool) (ks : List (DynGen × Bool)) :
    (Closed.one (.held false (.prim g) (.prim g') k₀ ks)).Typed α :=
  fun i => match i with | ⟨0, _⟩ => Scoped.typed_heldPrim _ _ _ g g' k₀ ks

/-- **A closed `held` of two primitives meets its obligations** where its adapter cancels over the
    codec of the inner primitive. -/
theorem Closed.obligations_heldPrim (g g' : Ground) (k₀ : DynGen × Bool) (ks : List (DynGen × Bool))
    (h : IsoCancels (groundCodec g) (α.word (k₀ :: ks)).1 (α.word (k₀ :: ks)).2) :
    (Closed.one (.held false (.prim g) (.prim g') k₀ ks)).Obligations α :=
  fun _ _ i => match i with
    | ⟨0, _⟩ => ⟨fun p => match p with
        | true => ⟨fun p => p.elim, trivial⟩
        | false => ⟨fun p => p.elim, trivial⟩, h, trivial⟩

/-! ## An incompatible pair: `shout | string('X')`

The held holds `"x"` and stores `"X"`, beside the literal `"X"`. The adapter swaps `"x"` and
`"X"`, so the adapter is an involution. -/

/-- The adapter that swaps `"x"` and `"X"`, and fixes every other value. -/
def swX : Value → Value := fun v =>
  match v with
  | .str s => if s = "x" then .str "X" else if s = "X" then .str "x" else v
  | _ => v

/-- **`swX` is an involution.** -/
theorem swX_invol (v : Value) : swX (swX v) = v := by
  cases v with
  | s s =>
      simp only [swX]
      split_ifs with h1 h2 <;> first | (subst h1; rfl) | (subst h2; rfl) | simp only [h1, h2, if_false]
  | _ => rfl

/-- The table that gives each generator the pair `swX`, `swX`. -/
def swTable : Table := fun _ => (swX, swX)

/-- The held that holds `"x"` and stores `"X"`, as a closed codec. -/
def shoutClosed : Closed :=
  Closed.one (.held false (.literal .string "X") (.literal .string "x") (.caller 0, false) [])

/-- The literal `"X"`, as a closed codec. -/
def litXClosed : Closed := Closed.one (.literal .string "X")

/-- **`shoutClosed` reads `"X"` as `"x"`.** -/
theorem Closed.shout_p : (shoutClosed.meaning swTable).p (.s "X") = some (.str "x") := rfl
/-- **`litXClosed` reads `"X"` as `"X"`.** -/
theorem Closed.litX_p : (litXClosed.meaning swTable).p (.s "X") = some (.str "X") := rfl

/-- **The `shoutClosed` adapter cancels over the literal**, at the codec of the literal. -/
theorem Closed.iso_shout : IsoCancels (groundCodec (.literal .string "X")) swX swX :=
  ⟨fun v _ => swX_invol v, fun v _ => swX_invol v⟩

/-- **The shout pair does not agree at the dual**: the two options read `"X"` to two values. -/
theorem Closed.not_agree_shout :
    ¬ Alg.Agree .dual (shoutClosed.meaning swTable) (litXClosed.meaning swTable) :=
  fun h => absurd (Attr.s.inj (h _ _ _ Closed.shout_p Closed.litX_p)) (by decide)

/-! ## An incompatible pair: `boolean | flipBool` -/

/-- Boolean negation, and the identity on every other value. -/
def notV : Value → Value := fun v =>
  match v with
  | .bool b => .bool (!b)
  | _ => v

/-- The table that gives each generator the pair `notV`, `notV`. -/
def flipTable : Table := fun _ => (notV, notV)

/-- The held that stores the negation of a boolean, as a closed codec. -/
def flipBoolClosed : Closed := Closed.one (.held false .boolean .boolean (.caller 0, false) [])

/-- **The `flipBoolClosed` adapter cancels over `boolean`**, at the codec of `boolean`. -/
theorem Closed.iso_flip : IsoCancels (groundCodec (.base .boolean)) notV notV := by
  refine ⟨fun v _ => ?_, fun v _ => ?_⟩ <;> cases v <;> simp [notV]

/-- **`flipBoolClosed` is lawful.** -/
theorem Closed.lawful_flip : Lawful (flipBoolClosed.meaning flipTable) :=
  Closed.sound (Closed.typed_heldPrim _ _ _ _) (Closed.obligations_heldPrim _ _ _ _ Closed.iso_flip)

/-- **`boolean` and `flipBoolClosed` do not agree at the dual**: the two read `true` to two
    values. -/
theorem Closed.not_agree_flip :
    ¬ Alg.Agree .dual ((Closed.one .boolean).meaning flipTable) (flipBoolClosed.meaning flipTable) := by
  intro h
  have hb : ((Closed.one .boolean).meaning flipTable).p (.bool true) = some (.bool true) := rfl
  have hf : (flipBoolClosed.meaning flipTable).p (.bool true) = some (.bool false) := rfl
  exact absurd (Attr.bool.inj (h _ _ _ hb hf)) (by decide)

/-- **Without agreement, the order of the options is observable**: the union writes `true`
    through the first option that writes it. -/
theorem Closed.flip_order_observable :
    (altCodec [(Closed.one .boolean).meaning flipTable, flipBoolClosed.meaning flipTable] none).e
        (.bool true)
      ≠ (altCodec [flipBoolClosed.meaning flipTable, (Closed.one .boolean).meaning flipTable]
        none).e (.bool true) := by
  show some (Attr.bool true) ≠ some (Attr.bool false); simp

/-! ## An older reading below a field -/

/-- The entry of an older reading: the literal `"x"`, which reads the older `"X"` through `swX`. -/
def shoutOlderBody : Scoped.Term 2 1 :=
  Scoped.Term.legacyFrom (Scoped.Graph.Term.literal .string "x")
    (Scoped.Graph.Term.held false (.literal .string "X") (.literal .string "x") (.caller 0, false) [])

/-- The root entry: an object whose one required field `a` is the older reading. -/
def shoutFieldBody : Scoped.Term 2 0 :=
  Scoped.Term.object ⟨{"a"}, fun _ => Alg.Scoped.ObjectSlot.req 1, none⟩

/-- A closed codec with an older reading below a field. -/
def shoutField : Closed := Closed.two shoutFieldBody shoutOlderBody

/-- The entry of the older reading is typed: `legacy` has a rule. -/
theorem typed_shoutOlderBody (τ : (s : Bool) → Alg.TableAt dynSig s)
    (ρw : Fin 2 → Codec) (ρk : Fin 1 → Codec) :
    ∃ T μ, Alg.Scoped.Typed τ ρw ρk shoutOlderBody T μ := by
  obtain ⟨Tx, μx, hx⟩ : ∃ T μ, Alg.Scoped.TypedC τ (Scoped.Graph.Term.literal .string "x") T μ :=
    ⟨_, _, Alg.Scoped.TypedC.node (B := dynSig) (o := .prim (Ground.literal .string "x"))
      (T := Empty.elim) (μ := Empty.elim) (fun p => p.elim) rfl⟩
  obtain ⟨TX, μX, hX⟩ : ∃ T μ, Alg.Scoped.TypedC τ (Scoped.Graph.Term.literal .string "X") T μ :=
    ⟨_, _, Alg.Scoped.TypedC.node (B := dynSig) (o := .prim (Ground.literal .string "X"))
      (T := Empty.elim) (μ := Empty.elim) (fun p => p.elim) rfl⟩
  obtain ⟨Th, μh, hh⟩ : ∃ T μ, Alg.Scoped.TypedC τ
      (Scoped.Graph.Term.held false (.literal .string "X") (.literal .string "x") (.caller 0, false) []) T μ :=
    ⟨_, _, Alg.Scoped.TypedC.node (B := dynSig) (o := .held false (.caller 0, false) [])
      (T := fun | true => TX | false => Tx) (μ := fun | true => μX | false => μx)
      (fun | true => hX | false => hx) rfl⟩
  exact ⟨_, _, Alg.Scoped.Typed.wall (B := dynSig) (o := .legacy)
    (T := fun | true => Th | false => Tx) (μ := fun | true => μh | false => μx)
    (fun | true => hh | false => hx) rfl⟩

/-- `shoutField` is typed at every table. -/
theorem Closed.typed_shoutField {α : Table} : shoutField.Typed α := fun i => match i with
  | ⟨0, _⟩ => ⟨_, _, Alg.Scoped.Typed.down (B := dynSig) (o := .obj _ _ 0) rfl⟩
  | ⟨1, _⟩ => typed_shoutOlderBody _ _ _

/-- `shoutField` meets its core obligations: the adapter of the stored `held` cancels over the
    literal, a `legacy` and an object owe nothing at a stage, and no slot is a fill. -/
theorem Closed.obligationsCore_shoutField : shoutField.ObligationsCore swTable :=
  ⟨rfl,
   fun _ _ i => match i with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => ⟨fun p => by
        cases p
        · exact ⟨fun q => q.elim, trivial, rfl⟩
        · exact ⟨fun p => by cases p <;> exact ⟨fun q => q.elim, trivial, rfl⟩,
            ⟨⟨Closed.iso_shout, trivial⟩, fun _ _ => rfl⟩, rfl⟩, trivial⟩⟩

/-- **An older reading below a field keeps the core laws**: `Closed.soundCore` reaches a `legacy`
    below the top of the codec. -/
theorem Closed.lawfulCore_shoutField : LawfulCore (shoutField.meaning swTable) :=
  Closed.soundCore Closed.typed_shoutField Closed.obligationsCore_shoutField

/-- The stored map whose field `a` holds the older `"X"`. -/
def olderX : Value := .m {"a"} fun _ => .s "X"

/-- The field `a` of a map. -/
def fieldA : Value → Option Value
  | .m ks f => if h : "a" ∈ ks then some (f ⟨"a", h⟩) else none
  | _ => none

/-- **The migration of `shoutField` moves the field**: the read of `olderX` writes the field `a`
    as the current `"x"`. -/
theorem Closed.shoutField_migrates :
    (((shoutField.meaning swTable).p olderX).bind (shoutField.meaning swTable).e).bind fieldA =
      some (.s "x") := rfl

/-- **`shoutField` is not lawful**: it reads `olderX`, and writes the value that it reads to
    another map. So the core judgement covers a codec that `Closed.sound` cannot. -/
theorem Closed.shoutField_not_lawful : ¬ Lawful (shoutField.meaning swTable) := by
  intro h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (show ((shoutField.meaning swTable).p olderX).isSome = true from rfl)
  have hm := Closed.shoutField_migrates
  rw [ht, Option.bind_some, h.canon ht] at hm
  exact absurd (Attr.s.inj (Option.some.inj hm)) (by decide)

end Calculus
