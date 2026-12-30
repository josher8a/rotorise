import Calculus.Lang.ScopeBelow
import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Dynamo.Lang.ScopeSound

/-!
# Containment of closed codecs at DynamoDB

`Closed.belowAt` is the scoped decision of containment over the graph at DynamoDB, at an orientation. DynamoDB supplies
the order of two primitives (`dynLeafLe`, through `Ground.le`), and the split of the boolean base
into its two literals (`Ground.split`), as the host normal form splits it. The law that the
decision reads holds at each orientation (`dynSLaws`, `dynLaws`), so each datum that the left meaning accepts,
the right meaning accepts too (`Closed.belowAt_sound`).

The kernel checks the verdict of `Closed.belowAt` on concrete pairs at the end of this file. An
object is below an object where, at each name, the left slot is below the right slot at presence
and at absence, and the left block is below the right block. The open block of a pattern is `opaq`,
as the host opens a pattern. An object or a tuple whose positions hold the boolean base is also
below a union where each choice of a literal at those positions is below one option. A set, and the
stored side of a `held` and of a `legacy`, also ask that two parts agree.
-/

namespace Calculus

/-- **The order of two primitives.** A base is below its own base. A literal is below its own base,
    and below the literal of the same value. A base is below no literal. -/
def Ground.le : Ground → Ground → Bool
  | .base k, .base k' => decide (k' = k)
  | .base _, .literal _ _ => false
  | .literal k _, .base k' => decide (k' = k)
  | .literal k v, .literal k' v' => if h : k' = k then decide (v = h ▸ v') else false

/-- **The split of a primitive**, as the host normal form splits it: the boolean base is the join
    of its two literals. The host splits no other base. -/
def Ground.split : Ground → Option (List Ground)
  | .base .boolean => some [.literal .boolean true, .literal .boolean false]
  | _ => none

/-- **The order of DynamoDB primitives**: `Ground.le`, and the split `Ground.split`. -/
instance dynLeafLe : Alg.Scoped.LeafLe dynSig where
  primLe := Ground.le
  split := Ground.split

/-- **The boolean base is the join of its two literals**: each value of the base is one of the two
    literals, at the primitive rows. -/
theorem admV_split : ∀ g gs, Ground.split g = some gs → ∀ v,
    Alg.PrimAdm.admV (S := dynSyn) g v = true →
      ∃ g' ∈ gs, Alg.PrimAdm.admV (S := dynSyn) g' v = true
  | .base .boolean, _, rfl, v, h => by
      cases v with
      | bool b =>
        cases b
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl⟩
      | _ => exact nomatch h
  | .base .string, _, h, _, _ | .base .number, _, h, _, _ | .base .binary, _, h, _, _
  | .base .null, _, h, _, _ | .literal _ _, _, h, _, _ => nomatch h

/-- **A primitive below another writes no value outside the other**, at the primitive rows. -/
theorem admV_prim_le : ∀ g g' : Ground, Ground.le g g' = true →
    ∀ v, Alg.PrimAdm.admV (S := dynSyn) g v = true → Alg.PrimAdm.admV (S := dynSyn) g' v = true
  | .base _, .base _, hp, _, h => by
      obtain rfl := of_decide_eq_true hp; exact h
  | .base _, .literal _ _, hp, _, _ => nomatch hp
  | .literal _ x, .base _, hp, v, h => by
      obtain rfl := of_decide_eq_true hp; exact inBase_of_inL (h : inL _ x v = true)
  | .literal k x, .literal k' x', hp, _, h => by
      simp only [Ground.le] at hp
      split at hp
      · next he =>
        subst he
        obtain rfl := of_decide_eq_true hp
        exact h
      · exact nomatch hp

open Alg in
/-- **The law that containment reads holds at DynamoDB**, at each orientation. -/
theorem dynSLaws (o : Orient) : Alg.Scoped.SLaws dynSyn o where
  prim g g' hp v := by
    have e : ∀ g'' : Ground, PrimAdm.admV (S := dynSyn) g'' v =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Bool.eq_iff_iff.mpr (PrimAdm.admV_exact (S := dynSyn) g'' v)
    have h := admV_prim_le g g' hp v
    rw [e, e] at h
    clear e
    revert v
    refine Orient.both (P := fun o => ∀ v, (((Mean.ground (B := dynSig) g).f .host v).isSome = true →
      ((Mean.ground (B := dynSig) g').f .host v).isSome = true) →
        ((Mean.ground (B := dynSig) g).f o v).isSome = true →
          ((Mean.ground (B := dynSig) g').f o v).isSome = true)
      (fun _ h => h) (fun v h => ?_) o
    have h1 : (Mean.ground (B := dynSig) g).f .host v = (Mean.ground (B := dynSig) g).f .dual v :=
      congrFun (ground_selfdual g) v
    have h2 : (Mean.ground (B := dynSig) g').f .host v = (Mean.ground (B := dynSig) g').f .dual v :=
      congrFun (ground_selfdual g') v
    rw [← h1, ← h2]; exact h
  top := Ω_topLaws .host
  split g gs hs v := by
    have e : ∀ g'' : Ground, PrimAdm.admV (S := dynSyn) g'' v =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Bool.eq_iff_iff.mpr (PrimAdm.admV_exact (S := dynSyn) g'' v)
    have hd : ∀ g'' : Ground, ((Mean.ground (B := dynSig) g'').f o v).isSome =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Orient.both (P := fun o => ((Mean.ground (B := dynSig) g'').f o v).isSome =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome) rfl
        (congrArg Option.isSome (congrFun (ground_selfdual g'') v).symm) o
    intro hg
    rw [hd, ← e] at hg
    obtain ⟨g', hg', h⟩ := admV_split g gs hs v hg
    exact ⟨g', hg', by rw [hd, ← e]; exact h⟩

/-- **Whether each datum of a closed codec is a datum of another at one orientation**: the
    decision over the graphs. -/
def Closed.belowAt (o : Alg.Orient) (x y : Closed) : Bool :=
  Alg.Scoped.belowAt o x.scope x.root y.scope y.root

/-- **The decision at one orientation is sound**: where it answers `true`, each datum that the left
    meaning accepts at that orientation, the right meaning accepts too. -/
theorem Closed.belowAt_sound {o : Alg.Orient} {x y : Closed} (h : x.belowAt o y = true) (α : Table)
    (v : Value) : ((x.meaning α).f o v).isSome = true → ((y.meaning α).f o v).isSome = true :=
  Alg.Scoped.belowAt_sound (S := dynSyn) dynLaws dynSLaws h v

/-! ## Worked pairs -/

/-- An object with one required name `"k"` that holds the literal `"a"`. -/
def objKA : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .req 1) none)) (.literal .string "a")

/-- An object with one name `"k"` that a `fill` reads as the text `"a"` where the name is absent,
    and that holds the literal `"a"` where the name is present. -/
def objKAfill : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .fill 1 (.str "a")) none))
    (.literal .string "a")

/-- **A `fill` slot is below a required slot at the write**: the write of a `fill` requires the
    name, as the write of a required slot does. -/
theorem Closed.belowAt_host_fill_required : objKAfill.belowAt .host objKA = true := by
  decide

/-- A `held` at the caller side over the union of the numbers `1` and `2.5`, with the outer union
    of the texts `"1"` and `"2.5"`, and the text adapter. -/
def heldLits : Closed :=
  Closed.one (.held false
    (Scoped.Graph.Term.union [Scoped.Graph.Term.literal .number (WFNumeral.of "1"),
      Scoped.Graph.Term.literal .number (WFNumeral.of "2.5")])
    (Scoped.Graph.Term.union [Scoped.Graph.Term.literal .string "1",
      Scoped.Graph.Term.literal .string "2.5"]) (.decimalText, false) [])

/-- A `held` at the caller side over `number`, with the outer `string`, and the text adapter. -/
def heldNS : Closed :=
  Closed.one
    (.held false Scoped.Graph.Term.number Scoped.Graph.Term.string (.decimalText, false) [])

/-- **A `held` over less is below a `held` over more at the write**: at the host the caller side is
    the side of the `held`, so the inner and the outer are each below at the host. -/
theorem Closed.belowAt_host_heldLits_heldNS : heldLits.belowAt .host heldNS = true := by
  decide

/-- **A `held` over more is not below a `held` over less at the write**: the inner `number` writes
    numbers that the union of two literals does not write. -/
theorem Closed.not_belowAt_host_heldNS_heldLits : heldNS.belowAt .host heldLits = false := by
  decide

/-! ### Agreement of the parts, and the flipped orientation

At a set, and at the stored side of a `held` and of a `legacy`, containment also asks that two parts
agree, and it asks the outer term or the current term at the flipped orientation. Each pair with the
answer `false` fails one of these premises alone. -/

/-- A `held` at the caller side with the text adapter. -/
abbrev heldText {N k : Nat} (inner outer : Scoped.Graph.Term 0) : Scoped.Term N k :=
  .held false inner outer (.decimalText, false) []

/-- The literal number `1` with the outer text `"1"`: the host codec `decimal('1')`. -/
abbrev decimalOne {N k : Nat} : Scoped.Term N k :=
  heldText (Scoped.Graph.Term.literal .number (WFNumeral.of "1"))
    (Scoped.Graph.Term.literal .string "1")

/-- Each number with the outer `string`: the host codec `decimal`. -/
abbrev decimalAll {N k : Nat} : Scoped.Term N k :=
  heldText Scoped.Graph.Term.number Scoped.Graph.Term.string

/-- `decimalOne` as a graph with no leaf, at the older term of a `legacy`. -/
abbrev decimalOneG : Scoped.Graph.Term 0 :=
  Scoped.Graph.Term.held false (Scoped.Graph.Term.literal .number (WFNumeral.of "1"))
    (Scoped.Graph.Term.literal .string "1") (.decimalText, false) []

/-- `decimalAll` as a graph with no leaf, at the older term of a `legacy`. -/
abbrev decimalAllG : Scoped.Graph.Term 0 :=
  Scoped.Graph.Term.held false Scoped.Graph.Term.number Scoped.Graph.Term.string
    (.decimalText, false) []

/-- A `held` of a caller function over an inner term, with the outer `string`. -/
abbrev heldCall (inner : Scoped.Graph.Term 0) : Closed :=
  Closed.one (.held false inner Scoped.Graph.Term.string (.caller 0, false) [])

/-- An object with one name `"k"` at a mode, over the literal `"a"`, below a `legacy` whose older term
    is one adapter. -/
def legacyK (m : Alg.Scoped.SlotMode dynSig) : Closed :=
  Closed.one (.legacyFrom
    (Scoped.Graph.Term.object ⟨{"k"}, fun _ => (m, Scoped.Graph.Term.literal .string "a"), none⟩)
    (Scoped.Graph.Term.held false Scoped.Graph.Term.null Scoped.Graph.Term.opaq (.caller 0, false) []))

/-- **A set of one literal is below the set of its base through one adapter**, at each side: the
    elements are below, and they agree. -/
theorem Closed.belowAt_set_decimalOne_decimalAll :
    (Closed.two (.set 1) decimalOne).belowAt .host (Closed.two (.set 1) decimalAll) = true ∧
      (Closed.two (.set 1) decimalOne).belowAt .dual (Closed.two (.set 1) decimalAll) = true := by
  decide

/-- **Containment of the element is not enough for a set**: the union holds each text, and it sends
    the text `"1"` to a number, so two members of one set go to two kinds of set. -/
theorem Closed.not_belowAt_host_set_disagrees :
    (Closed.two (.set 1) .string).belowAt .host
      (Closed.two (.set 1) (.union [decimalOne, .string])) = false := by
  decide

/-- **A `held` over a literal is below the `held` over its base at the read**: the inner terms are
    below and agree, and the outer literal is below the outer base at the write. -/
theorem Closed.belowAt_dual_decimalOne_decimalAll :
    (Closed.one decimalOne).belowAt .dual (Closed.one decimalAll) = true := by
  decide

/-- **Containment of the inner term is not enough at the read**: `opaq` holds the number, and it
    gives the adapter another value than the inner `held` gives. -/
theorem Closed.not_belowAt_dual_held_disagrees :
    (heldCall decimalOneG).belowAt .dual (heldCall Scoped.Graph.Term.opaq) = false := by
  decide

/-- **The outer term is read at the write**: the left `held` reads the number `2.5` as a text that the
    right outer literal refuses. -/
theorem Closed.not_belowAt_dual_held_outer :
    (Closed.one decimalAll).belowAt .dual (Closed.one (heldText Scoped.Graph.Term.number
      (Scoped.Graph.Term.literal .string "1"))) = false := by
  decide

/-- **A `legacy` is below a `legacy` at the read** where both terms are below, the older terms agree,
    and the current terms are below at the write. -/
theorem Closed.belowAt_dual_legacy :
    (Closed.one (.legacyFrom (Scoped.Graph.Term.literal .string "1") decimalOneG)).belowAt .dual
      (Closed.one (.legacyFrom Scoped.Graph.Term.string decimalAllG)) = true := by
  decide

/-- **Containment of the older term is not enough at the read**: `opaq` reads the number `1` as a
    number, and the current term does not write a number. -/
theorem Closed.not_belowAt_dual_legacy_disagrees :
    (Closed.one (.legacyFrom (Scoped.Graph.Term.literal .string "1") decimalOneG)).belowAt .dual
      (Closed.one (.legacyFrom (Scoped.Graph.Term.literal .string "1") Scoped.Graph.Term.opaq)) =
        false := by
  decide

/-- **The current term is read at the write too**: a `fill` slot refuses to write an object
    without the name, and an `optional` slot writes that object. So the right `legacy` refuses an older
    object that the left `legacy` reads. -/
theorem Closed.not_belowAt_dual_legacy_current :
    (legacyK .opt).belowAt .dual (legacyK (.fill (.str "a"))) = false := by
  decide

end Calculus
