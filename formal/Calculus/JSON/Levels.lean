import Calculus.Lang.ScopeRetract
import Calculus.Lang.ScopeCompat
import Calculus.JSON.Guard

/-!
# Each generic level at JSON

JSON is the witness target of the domain model. The host has no JSON target: no bridge row, no
vector and no module of `src/` reads JSON. JSON is the second reader of each generic level, so
the gate checks that each level holds at a second target. Each theorem below states its type at
JSON, and its proof is the generic theorem at the JSON fields with no new proof.

* L0, the meaning: `Closed.sound`, `Closed.soundCore` and `Closed.meaning_core`.
* L1, the selection of options: `disjoint_sound`, `disjoint_exact`, `belowAt_sound` and
  `compatPair_sound`.
* L2, the guard: `bitsAt_sound`, `certC_exact`, `termPreAt_exact`, `Rooted.preconditionOf_exact`
  and `certSplitC_exact`.
* L3, the paths: `narrowC_law` and `Closed.strong_law`.
-/

namespace Calculus.JSON

open Alg Alg.Scoped

/-! ## L0: the meaning -/

/-- **A typed closed codec at JSON that meets its obligations is lawful** at each entry. -/
theorem Closed.sound (τ : (s : Bool) → TableAt jsonSig s) {N : Nat} (d : Scoped.Closed jsonSig N)
    (hty : Scoped.Closed.Typed τ d) (hob : Scoped.Closed.Obligations τ d) (i : Fin N) :
    Lawful Mean.mem (d.sol (TStep τ) Mean.d i) :=
  Alg.Scoped.Closed.sound τ d hty hob i

/-- **A typed closed codec at JSON that meets its core obligations keeps the core laws** at each
    entry. -/
theorem Closed.soundCore (τ : (s : Bool) → TableAt jsonSig s) {N : Nat} (d : Scoped.Closed jsonSig N)
    (hty : Scoped.Closed.Typed τ d) (hob : Scoped.Closed.ObligationsCore τ d) (i : Fin N) :
    LawfulCore Mean.mem (d.sol (TStep τ) Mean.d i) :=
  Alg.Scoped.Closed.soundCore τ d hty hob i

/-- **The maps of the core of the meaning are the maps of the meaning** at JSON. -/
theorem Closed.meaning_core (τ : (s : Bool) → TableAt jsonSig s) {N : Nat} (d : Scoped.Closed jsonSig N)
    (hty : Scoped.Closed.Typed τ d) (hob : Scoped.Closed.ObligationsCore τ d) (i : Fin N) :
    ((@Retract.core Json JMember instDecidableEqJson (Scoped.Closed.meaning τ d i)).codec (M := JMember)).f =
      (Scoped.Closed.meaning τ d i).f :=
  @Alg.Scoped.Closed.meaning_core jsonSig _ instDecidableEqJson τ N d hty hob i

/-! ## L1: the selection of options -/

/-- **The disjointness is sound at JSON**: two closed codecs that it separates share no value. -/
theorem disjoint_sound {τ : (s : Bool) → TableAt jsonSig s} (o : Orient) {NL NR : Nat}
    {dL : Scoped.Closed jsonSig NL} {dR : Scoped.Closed jsonSig NR} {rL : Fin NL} {rR : Fin NR}
    (h : disjoint dL rL dR rR = true) (v : Json) :
    (((Scoped.Closed.meaning τ dL rL).f o v).isSome &&
      ((Scoped.Closed.meaning τ dR rR).f o v).isSome) = false :=
  Alg.Scoped.disjoint_sound (S := jsonSyn) (jsonLaws o) h v

/-- **The disjointness is exact at JSON** over the fragment. -/
theorem disjoint_exact {τ : (s : Bool) → TableAt jsonSig s} (o : Orient) (setOk : JGround → Bool)
    {NL NR : Nat} {dL : Scoped.Closed jsonSig NL} {dR : Scoped.Closed jsonSig NR} {rL : Fin NL}
    {rR : Fin NR} (hL : ∀ i, Frag (S := jsonSyn) setOk (dL.graph i) = true)
    (hR : ∀ j, Frag (S := jsonSyn) setOk (dR.graph j) = true) :
    disjoint dL rL dR rR = true ↔ ∀ v : Json,
      (((Scoped.Closed.meaning τ dL rL).f o v).isSome &&
        ((Scoped.Closed.meaning τ dR rR).f o v).isSome) = false :=
  Alg.Scoped.disjoint_exact (S := jsonSyn) (jsonLaws o) (jsonWLaws o setOk) hL hR

/-- **The containment is sound at JSON**: each value that the left meaning accepts, the right
    meaning accepts. -/
theorem belowAt_sound {τ : (s : Bool) → TableAt jsonSig s} (o : Orient) {NL NR : Nat}
    {dL : Scoped.Closed jsonSig NL} {dR : Scoped.Closed jsonSig NR} {rL : Fin NL} {rR : Fin NR}
    (h : belowAt o dL rL dR rR = true) (v : Json) :
    ((Scoped.Closed.meaning τ dL rL).f o v).isSome = true →
      ((Scoped.Closed.meaning τ dR rR).f o v).isSome = true :=
  Alg.Scoped.belowAt_sound (S := jsonSyn) (jsonSLaws o) h v

/-- **The compatibility is sound at JSON**: two compatible closed codecs agree at both
    orientations. -/
theorem compatPair_sound {τ : (s : Bool) → TableAt jsonSig s} {NL NR : Nat}
    {dL : Scoped.Closed jsonSig NL} {dR : Scoped.Closed jsonSig NR} {rL : Fin NL} {rR : Fin NR}
    {ι : Fin NL → Fin NR → Bool} (hι : IdentSound (S := jsonSyn) (τ := τ) dL dR ι)
    (h : compatPair ι dL rL dR rR = true) :
    Agree .host (Scoped.Closed.meaning τ dL rL) (Scoped.Closed.meaning τ dR rR) ∧
      Agree .dual (Scoped.Closed.meaning τ dL rL) (Scoped.Closed.meaning τ dR rR) :=
  Alg.Scoped.compatPair_sound (S := jsonSyn) jsonLaws hι h

/-! ## L2: the guard -/

/-- **The bits of a JSON test below a graph term are sound** on each value that the term
    stores. -/
theorem bitsAt_sound (τ : (s : Bool) → TableAt jsonSig s) {N : Nat} (sys : Fin N → Graph jsonSig N)
    (e : Fin N → Mean.C jsonSig) {km : Fin N → Option JMember}
    {kv : Fin N → List Seg → JTest → Bool × Bool}
    (hkm : ∀ j m, km j = some m → ∀ v, ((storedAt (S := jsonSyn) τ sys e (.leaf j)).p v).isSome = true →
      Json.member v = m)
    (hkv : ∀ j v, ((storedAt (S := jsonSyn) τ sys e (.leaf j)).p v).isSome = true → ∀ π x,
      OK (kv j π x) (Cnd.eval jsonSyn ⟨π, x⟩ v)) :
    ∀ (t : Graph jsonSig N) (π : List Seg) (x : JTest) (v : Json),
      ((storedAt (S := jsonSyn) τ sys e t).p v).isSome = true →
        OK (bitsAt (S := jsonSyn) km kv t π x) (Cnd.eval jsonSyn ⟨π, x⟩ v) :=
  Alg.Scoped.bitsAt_sound (S := jsonSyn) τ sys e hkm hkv

/-- **The certificate of a JSON guard is exact**: the guard holds on an item exactly where the
    kept options read the value at the prefix. -/
theorem certC_exact (τ : (s : Bool) → TableAt jsonSig s)
    {cover : (x : Rooted jsonSig) → Graph jsonSig x.N → Option (Rooted jsonSig)}
    (hcov : CoverSound (S := jsonSyn) τ cover)
    {os : List (Rooted jsonSig)} {keep : Rooted jsonSig → Bool} {pre : List Seg}
    {gs : List (F (Cnd JTest))} (h : certC (S := jsonSyn) cover os keep pre gs = true) {R v : Json}
    (hR : readPath (S := jsonSyn) pre R = some v)
    (hA : preS (fun x : {x // x ∈ os} => Scoped.Rooted.meaning (S := jsonSyn) τ x.1) (fun _ => True) v) :
    gs.all (·.eval (Cnd.eval jsonSyn) R) = true ↔
      preS (fun x : {x // x ∈ os} => Scoped.Rooted.meaning (S := jsonSyn) τ x.1) (fun x => keep x.1 = true) v :=
  Alg.Scoped.certC_exact (S := jsonSyn) τ (jsonSLaws .dual) hcov h hR hA

/-- **The precondition of a graph term is exact at JSON**: the JSON conditions hold on an item
    exactly where the term reads the value at the path. -/
theorem termPreAt_exact (τ : (s : Bool) → TableAt jsonSig s) {N : Nat} (sys : Fin N → Graph jsonSig N)
    (e : Fin N → Mean.C jsonSig)
    (hfix : ∀ j, (e j).f = ((viewG sys .dual (sys j)).interp (TStep τ) e).f)
    {k : Fin N → List Seg → Option (List (Cnd JTest))}
    (hk : ∀ j π gs, k j π = some gs →
      ∀ R, gs.all (Cnd.eval jsonSyn · R) =
        rowAt (S := jsonSyn) (fun v => ((storedAt (S := jsonSyn) τ sys e (.leaf j)).p v).isSome) π R) :
    ∀ (t : Graph jsonSig N) (π : List Seg) (gs : List (Cnd JTest)),
    termPreAt (S := jsonSyn) sys k t π = some gs →
      ∀ R, gs.all (Cnd.eval jsonSyn · R) =
        rowAt (S := jsonSyn) (fun v => ((storedAt (S := jsonSyn) τ sys e t).p v).isSome) π R :=
  Alg.Scoped.termPreAt_exact (S := jsonSyn) τ sys e hfix hk

/-- **The precondition of a rooted codec is exact at JSON** on each object. -/
theorem Rooted.preconditionOf_exact (τ : (s : Bool) → TableAt jsonSig s) {φ : Rooted jsonSig}
    {π : List Seg} {gs : List (Cnd JTest)} (h : Scoped.Rooted.preconditionOf (S := jsonSyn) φ π = some gs) (R : Json)
    (hitem : ∃ F keys g, Mean.map (B := jsonSig) = some F ∧ F.p.out R = some ⟨keys, g⟩) :
    gs.all (Cnd.eval jsonSyn · R) = Scoped.Rooted.admAt (S := jsonSyn) τ φ π R :=
  Alg.Scoped.Rooted.preconditionOf_exact (S := jsonSyn) τ h R hitem

/-- **The certificate of a split JSON guard is exact**: the guard holds on an item exactly where
    the kept options read the value at the prefix, and the admission of `φ` at the prefix is the
    sign of the split. -/
theorem certSplitC_exact (τ : (s : Bool) → TableAt jsonSig s)
    {cover : (x : Rooted jsonSig) → Graph jsonSig x.N → Option (Rooted jsonSig)}
    (hcov : CoverSound (S := jsonSyn) τ cover)
    {os : List (Rooted jsonSig)} {keep : Rooted jsonSig → Bool} {φ : Rooted jsonSig}
    {neg : Bool} {pre : List Seg} {gs : List (F (Cnd JTest))}
    (h : certSplitC (S := jsonSyn) cover os keep φ neg pre gs = true)
    {R v : Json} (hR : readPath (S := jsonSyn) pre R = some v)
    (hA : preS (fun x : {x // x ∈ os} => Scoped.Rooted.meaning (S := jsonSyn) τ x.1) (fun _ => True) v)
    (hitem : ∃ F keys g, Mean.map (B := jsonSig) = some F ∧ F.p.out R = some ⟨keys, g⟩) :
    gs.all (·.eval (Cnd.eval jsonSyn) R) = true ↔
      preS (fun x : {x // x ∈ os} => Scoped.Rooted.meaning (S := jsonSyn) τ x.1) (fun x => keep x.1 = true) v ∧
        Scoped.Rooted.admAt (S := jsonSyn) τ φ pre R = !neg :=
  Alg.Scoped.certSplitC_exact (S := jsonSyn) τ (jsonSLaws .dual) hcov h hR hA hitem

/-! ## L3: the paths -/

/-- **The narrowing of a guarded update is lawful at JSON**: each option that the narrowing drops
    refuses the item, and a write at the path keeps the item in the union. -/
theorem narrowC_law {τ : (s : Bool) → TableAt jsonSig s} {φ : Rooted jsonSig} {os : List (Rooted jsonSig)}
    (hg : guardedC (S := jsonSyn) φ os = true)
    (hty : ∀ x ∈ narrowC (S := jsonSyn) .host φ os,
      Scoped.Closed.Typed τ x.d ∧ Scoped.Closed.Obligations τ x.d)
    (π : List Seg) (res : List (GFrame jsonSig))
    (hat : atG GFrame.child π ((narrowC (S := jsonSyn) .host φ os).map Scoped.Rooted.frame) = some res)
    (w : Mean.C jsonSig) (hw : ∀ g ∈ res, ∀ x a, w.e x = some a → ((GFrame.sem (S := jsonSyn) τ g).p a).isSome)
    {A A' x a : Json} (hφ : (((Scoped.Closed.viewToG (S := jsonSyn) τ .dual φ.d).e φ.root).p A).isSome = true)
    (hA : (select (os.map (Scoped.Rooted.meaning (S := jsonSyn) τ ·)) (·.p) A).isSome) (hx : w.e x = some a)
    (hput : putPath (S := jsonSyn) π a A = some A') :
    (∀ y ∈ os, y ∉ narrowC (S := jsonSyn) .host φ os →
      (Scoped.Rooted.meaning (S := jsonSyn) τ y).p A = none) ∧
      (select (os.map (Scoped.Rooted.meaning (S := jsonSyn) τ ·)) (·.p) A').isSome :=
  Alg.Scoped.narrowC_law (S := jsonSyn) (jsonLaws .dual) hg hty π res hat w hw hφ hA hx hput

/-- **The strong path law at JSON**: a write at a path that reaches frames which accept the
    written value keeps the item in the meaning. -/
theorem Closed.strong_law {τ : (s : Bool) → TableAt jsonSig s} (r : Rooted jsonSig)
    (hty : Scoped.Closed.Typed τ r.d) (hob : Scoped.Closed.Obligations τ r.d) (π : List Seg)
    (res : List (GFrame jsonSig)) (hat : Scoped.Rooted.at (S := jsonSyn) r π = some res) (w : Mean.C jsonSig)
    (hw : ∀ g ∈ res, ∀ x a, w.e x = some a → ((GFrame.sem (S := jsonSyn) τ g).p a).isSome)
    {A A' x a : Json} (hA : ((Scoped.Rooted.meaning (S := jsonSyn) τ r).p A).isSome) (hx : w.e x = some a)
    (hput : putPath (S := jsonSyn) π a A = some A') : ((Scoped.Rooted.meaning (S := jsonSyn) τ r).p A').isSome :=
  Alg.Scoped.Closed.strong_law (S := jsonSyn) r hty hob π res hat w hw hA hx hput

end Calculus.JSON
