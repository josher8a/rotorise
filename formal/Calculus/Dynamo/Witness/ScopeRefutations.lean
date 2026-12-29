import Calculus.Dynamo.Lang.ScopeSound
import Calculus.Dynamo.Analysis.ScopeExact

/-!
# The "Do not hold" table of `≡`, over closed codecs

The rows of `≡` that fail, refuted at small closed codecs. The meaning of a closed codec
holds exactly its write domain, so each refutation is a held-set separation: one side writes a
value that the other side does not write.

The member of the meaning of a closed codec is `⊤`. So the set obligation reads the member of the
term of the entry, at every table and environment: that term is the element that `set`
lifts.
-/

namespace Calculus

variable {α : Table}

/-! ## `refine(held(c, P, k), q) ≢ held(refine(c, q), P, k)` -/

/-- A constant-on-strings iso half, and a predicate that tells `"A"` from `"B"`. -/
def isoF : Value → Value
  | .str _ => .str "A"
  | v => v

def predA : Value → Bool
  | .str s => s == "A"
  | _ => false

/-- The table that gives each generator the pair `isoF`, `id`. -/
def isoTable : Table := fun _ => (isoF, id)

/-- At `"B"`: the outer refinement refuses `"B"`, and the inner refinement reads `"A"`. -/
theorem Closed.not_equiv_refine_held :
    ¬ Codec.Equiv
        ((Closed.one (Scoped.Term.refine
          (Scoped.Term.held false .string .string (.caller 0, false) [])
            (.closure predA) ())).meaning isoTable)
        ((Closed.one (Scoped.Term.held false (Scoped.Graph.Term.refine .string (.closure predA) ())
          .string (.caller 0, false) [])).meaning isoTable) :=
  fun h => Bool.false_ne_true ((h.heldSet (.str "B")).mpr rfl)

/-! ## A test that answers `false` at the bottom -/

/-- Break of `Scoped.shares_of_famOf` without its premise at the bottom: the family of an object that
    requires a name answers `false` at the closed object with no name, and the two nodes share no datum. -/
theorem never_needed {B : Alg.Sig} [Alg.Leaf B] :
    Alg.Scoped.famOf (B := B) (NR := 0) (.obj {"a"} (fun _ => .req) 0) (fun _ _ => false)
      (.node (.obj ∅ (fun _ => .opt) 0) fun p => match p with
        | .inl k => absurd k.2 (Finset.notMem_empty _)
        | .inr q => nomatch q) = false ∧
    ¬ Alg.Scoped.TOp.Shares (B := B) (.obj {"a"} (fun _ => .req) 0) (.obj ∅ (fun _ => .opt) 0) fun _ _ => True := by
  refine ⟨Bool.eq_false_iff.mpr fun h => ?_, fun h => ?_⟩
  · simp only [Alg.Scoped.famOf, Alg.Scoped.famObjG, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, _, _, h⟩ | ⟨x, _⟩
    · exact nomatch h
    · exact absurd x.2 (Finset.notMem_empty _)
  · obtain ⟨_, q, -, hq, -⟩ := h "a" (Bool.or_eq_true_iff.mpr
      (.inl (dif_pos (Finset.mem_singleton.mpr rfl))))
    exact nomatch hq

/-! ## `set(union(c₁, c₂))`: typed, and refused by the store -/

section Set
variable {w k : Nat} (τ : (s : Bool) → Alg.TableAt dynSig s)

/-- **A heterogeneous union fails the DynamoDB set obligation**, over a scope term. -/
theorem Scoped.setElem_union_refused (ρw : Fin w → Codec) (ρk : Fin k → Codec) :
    ¬ SetElem (Alg.SFlat.interp (Alg.Scoped.TStep τ)
      (Scoped.Term.union [.string, .boolean] : Scoped.Term w k) ρw ρk) :=
  Bool.false_ne_true

/-- **A set of booleans accepts no datum**, at each orientation, and the primitive of a boolean
    accepts one. So two sets whose elements share a datum can share none, and the exactness of the
    disjointness reads the primitives that a set holds (`Scoped.setOk`). -/
theorem set_boolean_empty (o : Alg.Orient) :
    (∃ u : Value, ((Alg.Mean.ground (B := dynSig) (.base .boolean)).f o u).isSome = true) ∧
      ∀ X, ¬ ((dSet.lift (Alg.Mean.ground (B := dynSig) (.base .boolean))).f o X).isSome = true :=
  ⟨⟨baseWit .boolean, (base_acc o .boolean _).trans rfl⟩, fun _ h =>
    let ⟨⟨u, hu⟩, hA⟩ := (Alg.Scoped.runSet_answers (B := dynSig) dSet
      fun _ _ h => (Alg.ground_mem _ h).2).1 h
    have hm : u.member = Member.BOOL :=
      of_decide_eq_true ((base_acc o .boolean u).symm.trans (hA u hu))
    Option.some_ne_none _ ((dSet.mem_of hu).symm.trans (congrArg setMember hm))⟩

/-- The union on its own is typed at a scope, at the member `none`. -/
theorem Scoped.typed_union_string_boolean (ρw : Fin w → Codec) (ρk : Fin k → Codec) :
    Alg.Scoped.Typed τ ρw ρk (Scoped.Term.union [.string, .boolean] : Scoped.Term w k)
      (Alg.HUnion [fun v : Value => v.member = Member.S, fun v : Value => v.member = Member.BOOL])
      none :=
  Alg.Scoped.Typed.node (B := dynSig) (o := .union 2)
    (T := [fun v : Value => v.member = Member.S, fun v : Value => v.member = Member.BOOL].get)
    (μ := [some Member.S, some Member.BOOL].get)
    (r := (Alg.HUnion [fun v : Value => v.member = Member.S,
      fun v : Value => v.member = Member.BOOL], none))
    (fun p => match p with
      | ⟨0, _⟩ => Alg.Scoped.Typed.node (B := dynSig) (o := .prim (Ground.base .string))
          (T := Empty.elim) (μ := Empty.elim) (fun p => p.elim) rfl
      | ⟨1, _⟩ => Alg.Scoped.Typed.node (B := dynSig) (o := .prim (Ground.base .boolean))
          (T := Empty.elim) (μ := Empty.elim) (fun p => p.elim) rfl) rfl

end Set

end Calculus
