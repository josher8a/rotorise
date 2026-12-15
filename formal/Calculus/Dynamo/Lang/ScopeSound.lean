import Calculus.Dynamo.Lang.Scope
import Calculus.Lang.ScopeSound

/-!
# Soundness of a closed codec at DynamoDB

`Closed.Typed` and `Closed.Obligations` are the judgement and the obligations of a closed codec at
the DynamoDB tables. `Closed.sound` states `Alg.Scoped.Closed.sound` at the root of the codec.

The meaning of a closed codec is an entry of a solution, and the held set of a solution entry is
its write domain. So a lawful meaning is on its carrier, with no second walk of the derivation.
-/

namespace Calculus

/-- **The judgement of a closed codec** at DynamoDB: each entry is typed at the solution of the
    scope. -/
def Closed.Typed (α : Table) (t : Closed) : Prop :=
  Alg.Scoped.Closed.Typed (Alg.tables dynSyn.o α dynTableA) t.scope

/-- **The obligations of a closed codec** at DynamoDB: each entry meets them at each stage after a
    lawful stage. -/
def Closed.Obligations (α : Table) (t : Closed) : Prop :=
  Alg.Scoped.Closed.Obligations (Alg.tables dynSyn.o α dynTableA) t.scope

/-- **Soundness at DynamoDB**: a typed closed codec that meets its obligations is lawful. -/
theorem Closed.sound {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.Obligations α) :
    Lawful (t.meaning α) :=
  Alg.Scoped.Closed.meaning_lawful _ t.scope hty hob t.root

/-- **The core obligations of a closed codec** at DynamoDB: each entry meets them at each stage
    after a stage with the core laws. -/
def Closed.ObligationsCore (α : Table) (t : Closed) : Prop :=
  Alg.Scoped.Closed.ObligationsCore (Alg.tables dynSyn.o α dynTableA) t.scope

/-- **Core soundness at DynamoDB**: a typed closed codec that meets its core obligations keeps the
    core laws, with a `legacy` at any depth. -/
theorem Closed.soundCore {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.ObligationsCore α) :
    LawfulCore (t.meaning α) :=
  Alg.Scoped.Closed.soundCore _ t.scope hty hob t.root

/-- **A typed closed codec is on its carrier**: it writes and reads only values of its held set. -/
theorem Closed.carrier {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.Obligations α) :
    Carrier (t.meaning α) := by
  have e := congrArg Alg.Codec.T (Alg.SSys.sol_eq (R := Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA))
    (depth := Alg.Mean.d) t.scope t.root
    (c := ⟨fun v => ((t.meaning α).e v).isSome = true, none, (t.meaning α).f⟩) (fun _ => rfl) rfl rfl)
  refine ⟨fun {v a} he => ?_, fun {a v} hp => ?_⟩
  · exact (congrFun e v).mpr (Option.isSome_iff_exists.mpr ⟨a, he⟩)
  · exact (congrFun e v).mpr (Option.isSome_iff_exists.mpr ⟨a, (Closed.sound hty hob).canon hp⟩)

/-- **The rule `(alternate reader)`** over a typed closed codec keeps the three core laws. -/
theorem Closed.extendRead_lawfulCore {α : Table} {t : Closed} (hty : t.Typed α)
    (hob : t.Obligations α) (r : Attr → Option Value) : LawfulCore ((t.meaning α).extendRead r) :=
  Alg.LawfulCore.extendRead (Closed.sound hty hob).core

/-- **A closed codec of one entry**: one scope of one entry. -/
def Closed.one (t : Scoped.Term 1 0) : Closed :=
  ⟨1, fun i => match i with | ⟨0, _⟩ => t, 0⟩

/-- **A closed codec of two entries**, rooted at the first. The first entry names the second at
    the child of a container. -/
def Closed.two (t₀ : Scoped.Term 2 0) (t₁ : Scoped.Term 2 1) : Closed :=
  ⟨2, fun i => match i with | ⟨0, _⟩ => t₀ | ⟨1, _⟩ => t₁, 0⟩

/-- **The fixpoint law of a closed codec of one entry**: the meaning moves what its term moves over
    the meaning. -/
theorem Closed.one_fix (α : Table) (t : Scoped.Term 1 0) (o : Alg.Orient) (v : Value) :
    ((Closed.one t).meaning α).f o v =
      (Alg.SFlat.interp (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA))
        t (fun _ => (Closed.one t).meaning α) Fin.elim0).f o v := by
  have hfix := Alg.solve_fix Alg.Mean.d_pos (Alg.nf_contractive
    (Alg.Scoped.TStep_lawful (Alg.tables dynSyn.o α dynTableA))
    (fun i => match i with | ⟨0, _⟩ => t)) 0 o v
  refine hfix.trans ?_
  rw [Alg.sysB, Alg.interp_nf]
  congr 2
  · funext j
    rw [Fin.fin_one_eq_zero j]
    rfl
  · funext j
    exact j.elim0

/-- **The codec of an entry of a closed codec** at the caller table `α`: the solution of its scope
    at the entry. The meaning is the codec of the root. -/
def Closed.entry (α : Table) (t : Closed) (i : Fin t.N) : Codec :=
  Alg.Scoped.Closed.meaning (Alg.tables dynSyn.o α dynTableA) t.scope i

/-- **The fixpoint law of an entry of a closed codec**: the entry moves what its term moves over
    the entries. -/
theorem Closed.entry_fix (α : Table) (t : Closed) (i : Fin t.N) (o : Alg.Orient) (v : Value) :
    (t.entry α i).f o v =
      (Alg.SFlat.interp (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA))
        (t.scope i) (t.entry α) fun j => t.entry α (Fin.castLE (Nat.le_of_lt i.isLt) j)).f o v := by
  have hS := Alg.Scoped.TStep_lawful (Alg.tables dynSyn.o α dynTableA)
  have hfix : ∀ j, (t.entry α j).f = ((Alg.nf (Alg.Scoped.TSig dynSig) t.scope j).interp
      (Alg.Scoped.TStep (Alg.tables dynSyn.o α dynTableA)) (t.entry α)).f := fun j =>
    funext fun o => funext fun v => Alg.solve_fix Alg.Mean.d_pos (Alg.nf_contractive hS t.scope) j o v
  rw [hfix i, Alg.interp_nf]
  exact congrFun (congrFun (Alg.SFlat.interp_f_congr hS (t.scope i) (fun _ => rfl)
    fun _ => (hfix _).symm) o) v

end Calculus
