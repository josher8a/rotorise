import Calculus.Dynamo.Analysis.ScopeSlice
import Calculus.Dynamo.Analysis.ScopePrecondition
import Calculus.Dynamo.Analysis.ScopeBelow
import Calculus.Lang.ScopeGuard

/-!
# The guard of a selection over closed options

The guard of a selection is `preS o K` of `Alg/Select.lean`: the attributes that a kept option
reads. A selection keeps whole options, so its guard reads the options and not the pattern.

The host states the guard as a precondition (`Pre`): the free Boolean algebra over the conditions.
The certificate of a guard is generic over the signature and over the condition language
(`Alg.Scoped.certC`). DynamoDB supplies the printer of its tests (`dynPrinter`) and the literal cover
(`litCover`). `Closed.certC` is the generic certificate at the printer. On an attribute that the union
reads, a guard that meets the certificate holds exactly where a kept option reads the attribute
(`Closed.certC_exact`).
-/

namespace Calculus

open Alg (Seg OK)
open Alg.Scoped (TOp viewG SlotMode keyPos Graph Rooted Printer)


/-! ## The guard of a narrowing -/

/-- **Whether a narrowing keeps an option**: `narrowC` at the host orientation, before the option is
    rooted. -/
def Closed.narrowKeepsC (φ x : Closed) : Bool :=
  !Alg.Scoped.decG (Alg.Scoped.viewSys φ.scope.graph .host)
    (Alg.Scoped.viewSys x.scope.graph .host) (Alg.Scoped.fuel φ.N x.N) [] (.leaf φ.root)
    (.leaf x.root)

/-! ## The certificate of a guard -/

/-- Whether a ground is a literal. -/
def isLit : Ground → Bool
  | .literal _ _ => true
  | .base _ => false

/-- **The cover of DynamoDB**: a member whose stored view is one literal is covered by the literal. -/
abbrev litCover := Alg.Scoped.primFilter (S := dynSyn) isLit

/-- **The certificate of a guard**: the generic certificate at the printer of DynamoDB and the
    literal cover, over the options as rooted codecs. -/
def Closed.certC (os : List Closed) (keep : Closed → Bool) (pre : List Seg) (gs : List Pre) : Bool :=
  Alg.Scoped.certC litCover (os.map Closed.rooted) (fun r => keep ⟨r.N, r.d, r.root⟩) pre gs

/-- The guard of the options over closed codecs is the guard of the options as rooted codecs. -/
theorem preS_rooted (α : Table) (os : List Closed) (K : Closed → Prop) (K' : Rooted dynSig → Prop)
    (hK : ∀ x, K' x.rooted ↔ K x) (A : Attr) :
    Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun x => K x.1) A ↔
      Alg.preS (fun x : {x // x ∈ os.map Closed.rooted} =>
        x.1.meaning (S := dynSyn) (Alg.tables dynSyn.o α dynTableA)) (fun x => K' x.1) A := by
  constructor
  · rintro ⟨⟨x, hx⟩, hk, hr⟩
    exact ⟨⟨x.rooted, List.mem_map_of_mem hx⟩, (hK x).mpr hk, hr⟩
  · rintro ⟨⟨r, hr⟩, hk, hm⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact ⟨⟨x, hx⟩, (hK x).mp hk, hm⟩

/-- **The guard is exact**: on an attribute that the union reads, a guard that meets the certificate
    holds exactly where a kept option reads the attribute. This is `preS` of the kept options, on the
    items of the union. -/
theorem Closed.certC_exact (α : Table) {os : List Closed} {keep : Closed → Bool} {pre : List Seg}
    {gs : List Pre} (h : Closed.certC os keep pre gs = true) {R A : Attr}
    (hR : readPath pre R = some A)
    (hA : Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun _ => True) A) :
    gs.all (·.eval R) = true ↔
      Alg.preS (fun x : {x // x ∈ os} => x.1.meaning α) (fun x => keep x.1 = true) A := by
  have hG := Alg.Scoped.certC_exact (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) (dynSLaws .dual)
    (Alg.Scoped.primFilter_sound (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) isLit) h
    (R := R) (v := A) hR ((preS_rooted α os (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) A).mp hA)
  exact hG.trans (preS_rooted α os (fun x => keep x = true) (fun r => keep ⟨r.N, r.d, r.root⟩ = true)
    (fun _ => Iff.rfl) A).symm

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

/-- **The certificate of the guard of a selection that splits an option**: the generic split
    certificate at the printer of DynamoDB and the literal cover. -/
def Closed.certSplitC (os : List Closed) (keep : Closed → Bool) (φ : Closed) (neg : Bool)
    (pre : List Seg) (gs : List Pre) : Bool :=
  Alg.Scoped.certSplitC litCover (os.map Closed.rooted) (fun r => keep ⟨r.N, r.d, r.root⟩) φ.rooted neg
    pre gs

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
  obtain ⟨keys, g, rfl⟩ := hitem
  have hG := Alg.Scoped.certSplitC_exact (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) (dynSLaws .dual)
    (Alg.Scoped.primFilter_sound (S := dynSyn) (Alg.tables dynSyn.o α dynTableA) isLit) h
    (R := .m keys g) (v := A) hR ((preS_rooted α os (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) A).mp hA)
    ⟨_, keys, g, rfl, rfl⟩
  exact hG.trans (and_congr (preS_rooted α os (fun x => keep x = true)
    (fun r => keep ⟨r.N, r.d, r.root⟩ = true) (fun _ => Iff.rfl) A).symm Iff.rfl)

end Calculus
