import Calculus.Lang.ScopeDisjoint

/-!
# Soundness of a closed codec

The judgement `Typed` types a term of a scope. Each operation has one rule, `TOp.rule`, and the
rule answers `none` for a container without its former. `Obligations` holds the semantic premises
of the inverse law: the cancellation of a `held`, the agreement of the options of a union at both
orientations, a `legacy` whose stored reader adds no pair, and an object with no `fill`.
`ObligationsCore` holds the premises of the core laws: the cancellation of a `held`, the agreement
of the options of a union, and a migration that keeps what a constructor reads. The typing of a
`fill`, `TOp.fills`, is owed at the solution.

A closed codec owes the obligations of its scope at each stage of the normal form of the scope,
given that the stage before is lawful. `Closed.sound` proves that a typed closed codec that meets
its obligations is lawful at each entry. Each stage is lawful by the soundness of the terms, and
`lawful_strat` carries the laws to the solution. For the core laws, each stage meets the invariant
`LawfulLe` at its grade, and `lawfulCore_of_slocApprox` carries the invariant to the solution. The
proofs are structural on the derivation.
-/

namespace Calculus.Alg.Scoped

variable {B : Sig} [Mean B] (τ : (s : Bool) → TableAt B s)

/-- A slot mode is a `fill`. -/
def SlotMode.isFill : SlotMode B → Bool
  | .fill _ => true
  | _ => false

/-- The held set and the member of an operation from its positions, or `none` with no rule. A
    `fill` slot holds the held set of a required slot: the write refuses absence. -/
def TOp.rule : (o : TOp B) → (o.Pos → Mean.C B) → (o.Pos → Mean.V (B := B) → Prop) →
    (o.Pos → Option (Mean.Mem (B := B))) →
    Option ((Mean.V (B := B) → Prop) × Option (Mean.Mem (B := B)))
  | .prim g, _, _, _ => some ((Mean.ground g).T, (Mean.ground g).μ)
  | .opaq, _, _, _ => some (fun _ => True, none)
  | .never, _, _, _ => some (HNever, none)
  | .set, _, T, μ => (Mean.set (B := B)).map fun L => (L.held (T ()), (μ ()).bind L.member)
  | .list _ s _, _, T, _ => (Mean.list (B := B)).map fun L =>
      (HList L.p (List.ofFn fun p => T (.inl p)) (optOf s fun p => T (.inr (.inl p)))
        (List.ofFn fun p => T (.inr (.inr p))), some L.μ)
  | .refine p _, _, T, μ => some (fun v => T () v ∧ Mean.eval false p v, μ ())
  | .held s k₀ ks, cod, T, μ => some (fun v =>
      T true ((PairAt.one s ((τ s).word (k₀ :: ks)) false).1 v) ∧
        (false != s || ((cod false).e v).isSome), μ true)
  | .legacy, _, T, μ => some (T false, unanimous [μ false, μ true])
  | .obj fs md s, _, T, _ => (Mean.map (B := B)).map fun F =>
      (HObject F.p fs (fun x => ((md x).isReq || (md x).isFill, T (.inl x)))
        (optOf s fun p => T (.inr p)), some F.μ)
  | .union _, _, T, μ => some (HUnion (List.ofFn T), unanimous (List.ofFn μ))

section Term

/-- **The judgement** over a closed graph term, the child of a wall. -/
inductive TypedC : Graph B 0 → (Mean.V (B := B) → Prop) → Option (Mean.Mem (B := B)) → Prop where
  | node {o : TOp B} {args : o.Pos → Graph B 0}
      {T : o.Pos → Mean.V (B := B) → Prop} {μ : o.Pos → Option (Mean.Mem (B := B))} {r}
      (h : ∀ p, TypedC (args p) (T p) (μ p))
      (hr : TOp.rule τ o (fun p => (args p).interp (TStep τ) Fin.elim0) T μ = some r) :
      TypedC (.node o args) r.1 r.2

/-- **The judgement** over a term of a scope: an entry reads its held set from its codec. -/
inductive Typed {w k : Nat} (ρw : Fin w → Mean.C B) (ρk : Fin k → Mean.C B) : Term B w k →
    (Mean.V (B := B) → Prop) → Option (Mean.Mem (B := B)) → Prop where
  | ref (i : Fin k) : Typed ρw ρk (.leaf i) (ρk i).T (ρk i).μ
  | node {o : TOp B} {h} {args : o.Pos → Term B w k}
      {T : o.Pos → Mean.V (B := B) → Prop} {μ : o.Pos → Option (Mean.Mem (B := B))} {r}
      (hc : ∀ p, Typed ρw ρk (args p) (T p) (μ p))
      (hr : TOp.rule τ o (fun p => SFlat.interp (TStep τ) (args p) ρw ρk) T μ = some r) :
      Typed ρw ρk (.node o h args) r.1 r.2
  | down {o : TOp B} {h} {args : o.Pos → Fin w} {r}
      (hr : TOp.rule τ o (fun p => ρw (args p)) (fun p => (ρw (args p)).T)
        (fun p => (ρw (args p)).μ) = some r) :
      Typed ρw ρk (.down o h args) r.1 r.2
  | wall {o : TOp B} {h} {args : o.Pos → Graph B 0}
      {T : o.Pos → Mean.V (B := B) → Prop} {μ : o.Pos → Option (Mean.Mem (B := B))} {r}
      (hc : ∀ p, TypedC τ (args p) (T p) (μ p))
      (hr : TOp.rule τ o (fun p => (args p).interp (TStep τ) Fin.elim0) T μ = some r) :
      Typed ρw ρk (.wall o h args) r.1 r.2

/-! ## Obligations -/

/-- **The typing of a fill**: the codec of each `fill` slot writes the constant of the slot. -/
def TOp.fills : (o : TOp B) → (o.Pos → Mean.C B) → Bool
  | .obj fs md _, a => (keyPos fs).all fun x => match md x with
    | .fill v => ((a (.inl x)).e (Mean.const v)).isSome
    | _ => true
  | _, _ => true

/-- An operation that is no container types its fills. -/
theorem TOp.fills_of_ne_down {o : TOp B} (h : o.kind ≠ .down) (a : o.Pos → Mean.C B) :
    TOp.fills o a = true := by
  cases o <;> first | rfl | exact absurd rfl h

/-- The obligation of an operation: the cancellation of a `held`, the agreement of the options
    of a union at both orientations, which makes the union their join, and an object with no
    `fill`. -/
def TOp.obl : (o : TOp B) → (o.Pos → Mean.C B) → Prop
  | .held s k₀ ks, a => Obl1 Mean.mem (a true) s ((τ s).word (k₀ :: ks))
  | .union _, a => ∀ p q, Agree .host (a p) (a q) ∧ Agree .dual (a p) (a q)
  | .legacy, a => ∀ x t, (a true).p x = some t → ((a false).e t).isSome → (a false).e t = some x
  | .obj _ md _, _ => ∀ x, (md x).isFill = false
  | _, _ => True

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

/-- **The obligations of a closed graph term**: the obligation of each operation. -/
def ObligationsC : Graph B 0 → Prop
  | .leaf _ => True
  | .node o args => (∀ p, ObligationsC (args p)) ∧
      TOp.obl τ o fun p => (args p).interp (TStep τ) Fin.elim0

/-- **The obligations of a scope term**: the obligation of each operation, at its positions. -/
def Obligations {w k : Nat} (ρw : Fin w → Mean.C B) (ρk : Fin k → Mean.C B) : Term B w k → Prop
  | .leaf _ => True
  | .node o _ args => (∀ p, Obligations ρw ρk (args p)) ∧
      TOp.obl τ o fun p => SFlat.interp (TStep τ) (args p) ρw ρk
  | .down o _ args => TOp.obl τ o fun p => ρw (args p)
  | .wall o _ args => (∀ p, ObligationsC τ (args p)) ∧
      TOp.obl τ o fun p => (args p).interp (TStep τ) Fin.elim0

/-- **The core obligations of a closed graph term**: the core obligation and the typing of the
    fills of each operation. -/
def ObligationsCoreC : Graph B 0 → Prop
  | .leaf _ => True
  | .node o args => (∀ p, ObligationsCoreC (args p)) ∧
      TOp.oblCore τ o (fun p => (args p).interp (TStep τ) Fin.elim0) ∧
      TOp.fills o (fun p => (args p).interp (TStep τ) Fin.elim0) = true

/-- **The core obligations of a scope term**: the core obligation of each operation. -/
def ObligationsCore {w k : Nat} (ρw : Fin w → Mean.C B) (ρk : Fin k → Mean.C B) : Term B w k → Prop
  | .leaf _ => True
  | .node o _ args => (∀ p, ObligationsCore ρw ρk (args p)) ∧
      TOp.oblCore τ o fun p => SFlat.interp (TStep τ) (args p) ρw ρk
  | .down o _ args => TOp.oblCore τ o fun p => ρw (args p)
  | .wall o _ args => (∀ p, ObligationsCoreC τ (args p)) ∧
      TOp.oblCore τ o fun p => (args p).interp (TStep τ) Fin.elim0

/-- **The typing of the fills of a scope term** at the codecs `ρt` of the entries: each container
    types its fills. The core obligations of a wall child hold the typing of its fills. The walk is
    a `Bool`, so a bridge row compares the definition that the core obligations read. -/
def Fills {w k : Nat} (ρt : Fin w → Mean.C B) : Term B w k → Bool
  | .leaf _ => true
  | .node o _ args => o.pos.all fun p => Fills ρt (args p)
  | .down o _ args => TOp.fills o fun p => ρt (args p)
  | .wall _ _ _ => true

/-- Each child of a node with typed fills has typed fills. -/
theorem Fills.child {w k : Nat} {ρt : Fin w → Mean.C B} {o : TOp B} {h} {args : o.Pos → Term B w k}
    (hf : Fills ρt (.node o h args) = true) (p : o.Pos) : Fills ρt (args p) = true :=
  List.all_eq_true.mp hf p (TOp.pos_complete o p)

/-! ## The law of each operation -/

/-- **An operation with a rule keeps the laws**, from lawful positions and its obligation. -/
theorem TOp.lawful {o : TOp B} {a : o.Pos → Mean.C B} (ha : ∀ p, Lawful Mean.mem (a p))
    (hob : TOp.obl τ o a) : Lawful Mean.mem (TOp.run τ o a) := by
  cases o with
  | prim g => exact Mean.lawful_ground g
  | opaq => exact lawful_idCodec
  | never => exact Lawful.empty
  | set =>
    simp only [TOp.run]
    cases Mean.set (B := B) with
    | none => exact Lawful.empty
    | some L => exact L.lawful (ha ())
  | list n s m =>
    simp only [TOp.run]
    cases Mean.list (B := B) with
    | none => exact Lawful.empty
    | some L =>
      refine lawful_listCodec ?_ ?_ ?_
      · intro c hc; obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha _
      · intro c hc
        match s with
        | ⟨0, _⟩ => exact nomatch hc
        | ⟨1, _⟩ => obtain rfl := Option.some.inj (Option.mem_def.mp hc); exact ha _
      · intro c hc; obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha _
  | refine p pA => exact (ha ()).refine2 _ _
  | held s k₀ ks => exact (ha true).held1 _ hob
  | legacy =>
    refine .ofRC (fun he => extendRead_p.mpr (.inl ((ha false).retract he))) (fun hp => ?_)
      fun hμ _ _ he => (ha false).writes
        (unanimous_spec ((TOp.run_legacy_μ τ a).symm.trans hμ) _ List.mem_cons_self) he
    rcases extendRead_p.mp hp with h | ⟨-, hr', hs⟩
    · exact (ha false).canon h
    · exact hob _ _ hr' hs
  | obj fs md s =>
    simp only [TOp.run]
    cases Mean.map (B := B) with
    | none => exact Lawful.empty
    | some F =>
      refine lawful_objectCodec (decide_eq_true fun k => ?_) (fun k => ?_) fun c hc => ?_
      · show (mkField (md k) _).isFill = false
        have h := hob k
        revert h
        cases md k with
        | fill _ => exact fun h => nomatch h
        | _ => exact fun _ => rfl
      · show Lawful _ (mkField (md k) _).codec
        cases md k <;> exact ha _
      · match s with
        | ⟨0, _⟩ => exact nomatch hc
        | ⟨1, _⟩ => cases hc; exact ha _
  | union m =>
    have hag : ∀ c ∈ List.ofFn a, ∀ c' ∈ List.ofFn a, Agree .host c c' ∧ Agree .dual c c' :=
      fun c hc c' hc' => by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hc'
        exact hob p q
    refine lawful_altCodec (fun c hc => ?_) (fun c hc c' hc' => (hag c hc c' hc').1)
      (fun c hc c' hc' => (hag c hc c' hc').2) fun m' hm c hc t v he => ?_
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha p
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      exact (ha p).writes (unanimous_spec hm _ (List.mem_ofFn.mpr ⟨p, rfl⟩)) he

/-- **An operation keeps the invariant**, from positions with the invariant at grade `n`, its core
    obligation, and the typing of its fills at codecs `b` that agree with the positions below `n`.
    A container moves the grade one layer up. A wall takes positions with the core laws: `adapt2`
    of a `held` reads its child at a value with no depth bound. -/
theorem TOp.lawfulLe {o : TOp B} {a b : o.Pos → Mean.C B} {n m : Nat}
    (ha : ∀ p, LawfulLe Mean.mem Mean.d n (a p))
    (hw : o.kind = .wall → ∀ p, LawfulCore Mean.mem (a p)) (hob : TOp.oblCore τ o a)
    (hfill : TOp.fills o b = true) (hb : ∀ p, AgreeLe Mean.d n (b p) (a p))
    (hm : m ≤ n + 1) (hk : o.kind ≠ .down → m ≤ n) :
    LawfulLe Mean.mem Mean.d m (TOp.run τ o a) := by
  cases o with
  | prim g => exact (Mean.lawful_ground g).core.le m
  | opaq => exact lawful_idCodec.core.le m
  | never => exact Lawful.empty.core.le m
  | set =>
    simp only [TOp.run]
    cases Mean.set (B := B) with
    | none => exact Lawful.empty.core.le m
    | some L => exact (L.lawfulLe (ha ()) hob).mono hm
  | list _ s _ =>
    simp only [TOp.run]
    cases Mean.list (B := B) with
    | none => exact Lawful.empty.core.le m
    | some L =>
      refine (LawfulLe.listCodec L.d_lt ?_ ?_ ?_).mono hm
      · intro c hc; obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha _
      · intro c hc
        match s with
        | ⟨0, _⟩ => exact nomatch hc
        | ⟨1, _⟩ => obtain rfl := Option.some.inj (Option.mem_def.mp hc); exact ha _
      · intro c hc; obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha _
  | refine p pA => exact ((ha ()).refine2 _ _ hob).mono (hk nofun)
  | held s k₀ ks => exact ((hw rfl true).held1 _ hob.1 hob.2).le m
  | legacy =>
    have h := (ha false).extendRead (a true).p
    refine LawfulLe.mono (n := n) ⟨h.retract, fun hμ _ _ he => (ha false).writes
      (unanimous_spec ((TOp.run_legacy_μ τ a).symm.trans hμ) _ List.mem_cons_self) he, h.sloc⟩
      (hk nofun)
  | obj fs md s =>
    simp only [TOp.run]
    cases Mean.map (B := B) with
    | none => exact Lawful.empty.core.le m
    | some F =>
      refine (LawfulLe.objectCodec F.d_lt (fun k => ?_) (fun c hc => ?_)
        fun k c v hs hv => ?_).mono hm
      · show LawfulLe _ _ _ (mkField (md k) _).codec
        cases md k <;> exact ha _
      · match s with
        | ⟨0, _⟩ => exact nomatch hc
        | ⟨1, _⟩ => cases hc; exact ha _
      · obtain ⟨hk, he⟩ := MapOf.at_eq_some.mp hs
        have hx := List.all_eq_true.mp hfill ⟨k, hk⟩ (keyPos_complete fs _)
        revert he hx
        show mkField (md ⟨k, hk⟩) (a (.inl ⟨k, hk⟩)) = .fill c v → _ → _
        cases md ⟨k, hk⟩ with
        | fill w =>
          intro he hx
          cases he
          exact (congrArg Option.isSome ((hb (.inl ⟨k, hk⟩)).f Orient.host _ hv)).symm.trans hx
        | _ => exact fun he => nomatch he
  | union _ =>
    refine (LawfulLe.altCodec (fun c hc => ?_) (fun c hc c' hc' x y z hy hz => ?_)
      fun m' hm' c hc t v he => ?_).mono (hk nofun)
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; exact ha p
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hc'
      exact (hob p q).2 x y z hy hz
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      exact (ha p).writes (unanimous_spec hm' _ (List.mem_ofFn.mpr ⟨p, rfl⟩)) he

/-- **An operation keeps the core laws**, from positions with the core laws, its core obligation,
    and the typing of its fills: the invariant at every grade. -/
theorem TOp.lawfulCore {o : TOp B} {a : o.Pos → Mean.C B} (ha : ∀ p, LawfulCore Mean.mem (a p))
    (hob : TOp.oblCore τ o a) (hfill : TOp.fills o a = true) :
    LawfulCore Mean.mem (TOp.run τ o a) :=
  lawfulCore_of_le fun n => TOp.lawfulLe τ (fun p => (ha p).le n) (fun _ => ha) hob hfill
    (fun p => AgreeLe.refl n (a p)) (Nat.le_succ n) fun _ => le_rfl

/-! ## Soundness -/

/-- **Soundness of a closed graph term**: a typed closed term that meets its obligations is
    lawful. -/
theorem sound_termC {t : Graph B 0} {T μ} (h : TypedC τ t T μ) :
    ObligationsC τ t → Lawful Mean.mem (t.interp (TStep τ) Fin.elim0) := by
  induction h with
  | node _ _ ih => exact fun hob => TOp.lawful τ (fun p => ih p (hob.1 p)) hob.2

/-- **Soundness of a scope term**: a typed term that meets its obligations at lawful codecs is lawful. -/
theorem sound_term {w k : Nat} {ρw' : Fin w → Mean.C B}
    {ρk' : Fin k → Mean.C B} {t : Term B w k} {T μ} (h : Typed τ ρw' ρk' t T μ) :
    ∀ {ρw : Fin w → Mean.C B} {ρk : Fin k → Mean.C B}, (∀ j, Lawful Mean.mem (ρw j)) →
      (∀ j, Lawful Mean.mem (ρk j)) → Obligations τ ρw ρk t →
      Lawful Mean.mem (SFlat.interp (TStep τ) t ρw ρk) := by
  induction h with
  | ref i => exact fun _ hk _ => hk i
  | node _ _ ih =>
    intro ρw ρk hw hk hob
    exact TOp.lawful τ (fun p => ih p hw hk (hob.1 p)) hob.2
  | down _ => exact fun hw _ hob => TOp.lawful τ (fun p => hw _) hob
  | wall hc _ => exact fun _ _ hob => TOp.lawful τ (fun p => sound_termC τ (hc p) (hob.1 p)) hob.2

/-- **Core soundness of a closed graph term**: a typed closed term that meets its core obligations
    keeps the core laws. -/
theorem sound_termCoreC {t : Graph B 0} {T μ} (h : TypedC τ t T μ) :
    ObligationsCoreC τ t → LawfulCore Mean.mem (t.interp (TStep τ) Fin.elim0) := by
  induction h with
  | node _ _ ih => exact fun hob => TOp.lawfulCore τ (fun p => ih p (hob.1 p)) hob.2.1 hob.2.2

/-- **The invariant of a scope term**: a typed term that meets its core obligations has the
    invariant at grade `n + 1`, over entries of the width with the invariant at grade `n` and entries
    of the scope with the invariant at grade `n + 1`. Its fills are typed at codecs `ρt` that agree
    with the entries of the width below `n`. -/
theorem sound_termLe {w k : Nat} {ρw' : Fin w → Mean.C B}
    {ρk' : Fin k → Mean.C B} {t : Term B w k} {T μ} (h : Typed τ ρw' ρk' t T μ) :
    ∀ {n : Nat} {ρt ρw : Fin w → Mean.C B} {ρk : Fin k → Mean.C B},
      (∀ j, LawfulLe Mean.mem Mean.d n (ρw j)) → (∀ j, AgreeLe Mean.d n (ρt j) (ρw j)) →
      (∀ j, LawfulLe Mean.mem Mean.d (n + 1) (ρk j)) → Fills ρt t = true → ObligationsCore τ ρw ρk t →
      LawfulLe Mean.mem Mean.d (n + 1) (SFlat.interp (TStep τ) t ρw ρk) := by
  induction h with
  | ref i => exact fun _ _ hk _ _ => hk i
  | @node o ho _ _ _ _ _ _ ih =>
    intro n ρt ρw ρk hw ht hk hf hob
    exact TOp.lawfulLe τ (fun p => ih p hw ht hk (Fills.child hf p) (hob.1 p))
      (fun h => nomatch ho.symm.trans h) hob.2
      (TOp.fills_of_ne_down (fun h => nomatch ho.symm.trans h) _) (fun p => AgreeLe.refl _ _)
      (Nat.le_succ _) fun _ => le_rfl
  | @down o ho _ _ _ =>
    intro n ρt ρw ρk hw ht _ hf hob
    exact TOp.lawfulLe τ (fun p => hw _) (fun h => nomatch ho.symm.trans h) hob hf (fun p => ht _)
      le_rfl fun h => absurd ho h
  | @wall o ho _ _ _ _ hc _ =>
    intro n _ _ _ _ _ _ _ hob
    exact (TOp.lawfulCore τ (fun p => sound_termCoreC τ (hc p) (hob.1 p)) hob.2
      (TOp.fills_of_ne_down (fun h => nomatch ho.symm.trans h) _)).le (n + 1)

end Term

/-! ## A closed codec -/

/-- The stages of the normal form of the scope of a closed codec. -/
abbrev Closed.stage {N : Nat} (d : Closed B N) : Nat → Fin N → Mean.C B :=
  sysStage (sysB (TStep τ) (nf (TSig B) d))

/-- The solution of the scope of a closed codec. -/
abbrev Closed.top {N : Nat} (d : Closed B N) : Fin N → Mean.C B :=
  d.sol (TStep τ) Mean.d

/-- **A typed closed codec**: each entry is typed at the solution of the scope. -/
def Closed.Typed {N : Nat} (d : Closed B N) : Prop :=
  ∀ i, ∃ T μ, Scoped.Typed τ (Closed.top τ d)
    (fun j => Closed.top τ d (Fin.castLE (Nat.le_of_lt i.isLt) j)) (d i) T μ

/-- **The obligations of a closed codec**: each entry meets them at each stage after a lawful stage. -/
def Closed.Obligations {N : Nat} (d : Closed B N) : Prop :=
  ∀ k, (∀ j, Lawful Mean.mem (Closed.stage τ d k j)) →
    ∀ i, Scoped.Obligations τ (Closed.stage τ d k)
      (fun j => Closed.stage τ d (k + 1) (Fin.castLE (Nat.le_of_lt i.isLt) j)) (d i)

/-- **The stages of a typed closed codec are lawful**, where its obligations hold: each stage is
    lawful by the soundness of the terms at the stage before. -/
theorem Closed.stage_lawful {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.Obligations τ d) : ∀ k i, Lawful Mean.mem (Closed.stage τ d k i) := by
  intro k
  induction k with
  | zero => exact fun _ => Lawful.empty
  | succ k ih =>
    intro ⟨i, hi⟩
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      obtain ⟨T, μ, ht⟩ := hty ⟨i, hi⟩
      have e := interp_nf (R := TStep τ) d (Closed.stage τ d k) ⟨i, hi⟩
      exact (congrArg (Lawful Mean.mem) e).mpr <|
        sound_term τ ht ih (fun j => ihi j.val j.isLt _) (hob k ih ⟨i, hi⟩)

/-- **Soundness of a closed codec**: a typed closed codec that meets its obligations is lawful. -/
theorem Closed.sound {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.Obligations τ d) : ∀ i, Lawful Mean.mem (d.sol (TStep τ) Mean.d i) :=
  lawful_strat Mean.d_pos (TStep_lawful τ) d
    (Closed.stage_lawful τ d hty hob)

/-- **The meaning of a typed closed codec that meets its obligations is lawful.** -/
theorem Closed.meaning_lawful {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.Obligations τ d) (root : Fin N) : Lawful Mean.mem (Closed.meaning τ d root) :=
  Closed.sound τ d hty hob root

/-! ## The core laws of a closed codec -/

/-- **The fills of a closed codec are typed**: the fills of each entry are typed at the solution. -/
def Closed.fills {N : Nat} (d : Closed B N) : Bool :=
  (List.finRange N).all fun i => Fills (Closed.top τ d) (d i)

/-- **The core obligations of a closed codec**: the fills of each entry are typed at the solution,
    and each entry meets its core obligations at each stage after a stage with the invariant. -/
def Closed.ObligationsCore {N : Nat} (d : Closed B N) : Prop :=
  Closed.fills τ d = true ∧
    ∀ k, (∀ j, LawfulLe Mean.mem Mean.d k (Closed.stage τ d k j)) →
      ∀ i, Scoped.ObligationsCore τ (Closed.stage τ d k)
        (fun j => Closed.stage τ d (k + 1) (Fin.castLE (Nat.le_of_lt i.isLt) j)) (d i)

/-- **Each stage of a typed closed codec has the invariant at its grade**, where its core
    obligations hold. The fills of stage `k + 1` are typed at stage `k` below `k`, because the
    solution agrees with stage `k` below `k`. -/
theorem Closed.stage_lawfulLe {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.ObligationsCore τ d) :
    ∀ k i, LawfulLe Mean.mem Mean.d k (Closed.stage τ d k i) := by
  intro k
  induction k with
  | zero => exact fun _ => Lawful.empty.core.le 0
  | succ k ih =>
    intro ⟨i, hi⟩
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      obtain ⟨T, μ, ht⟩ := hty ⟨i, hi⟩
      have e := interp_nf (R := TStep τ) d (Closed.stage τ d k) ⟨i, hi⟩
      exact (congrArg (LawfulLe Mean.mem Mean.d (k + 1)) e).mpr <|
        sound_termLe τ ht ih (solve_agree Mean.d_pos (nf_contractive (TStep_lawful τ) d) k)
          (fun j => ihi j.val j.isLt _) (List.all_eq_true.mp hob.1 ⟨i, hi⟩ (List.mem_finRange _))
          (hob.2 k ih ⟨i, hi⟩)

/-- **Core soundness of a closed codec**: a typed closed codec that meets its core obligations
    keeps the core laws at each entry. Each stage has the invariant at its grade, and the solution
    has no member. A `legacy` at any depth meets them. -/
theorem Closed.soundCore {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.ObligationsCore τ d) : ∀ i, LawfulCore Mean.mem (d.sol (TStep τ) Mean.d i) :=
  fun i => lawfulCore_of_slocApprox fun n =>
    have h := Closed.stage_lawfulLe τ d hty hob n i
    ⟨Closed.stage τ d n i, solve_agree Mean.d_pos (nf_contractive (TStep_lawful τ) d) n i, h.sloc,
      h.retract, fun hμ => nomatch hμ⟩

/-- **The element of a set entry keeps each member at the solution.** The obligation of the set
    holds at each stage, and the solution agrees with stage `k` below `k`. -/
theorem Closed.migKeeps_set {N : Nat} (d : Closed B N) (hty : Closed.Typed τ d)
    (hob : Closed.ObligationsCore τ d) {i : Fin N} {hk} {args}
    (hd : d i = SFlat.down TOp.set hk args) (m : Mean.Mem (B := B)) :
    MigKeeps (d.sol (TStep τ) Mean.d (args ())) (Mean.mem · = m) := by
  refine @migKeeps_of_approx _ _ Mean.d _ (Mean.mem · = m) fun k => ⟨Closed.stage τ d k (args ()),
    solve_agree Mean.d_pos (nf_contractive (TStep_lawful τ) d) k _, ?_⟩
  have h := hob.2 k (Closed.stage_lawfulLe τ d hty hob k) i
  rw [hd] at h
  exact @h m

/-! ## A `fill`: typed, and refused by the obligations of the inverse law -/

/-- A closed codec of one entry: an object with one `fill` slot. -/
def fillClosed (v : B.K) : Closed B 1 :=
  fun i =>
    Term.object (w := 1) (k := i) {"a"} (fun _ => (.fill v, 0)) none

/-- **A closed codec with a `fill` is typed** where the meaning has a keyed-map former. -/
theorem fillClosed_typed (v : B.K) {F} (hF : Mean.map (B := B) = some F) :
    Closed.Typed τ (fillClosed v) := fun i =>
  match i with
  | ⟨0, _⟩ => ⟨_, _, Typed.down (by simp only [TOp.rule, hF, Option.map_some]; rfl)⟩

/-- **A closed codec with a `fill` fails the obligations of the inverse law**: the stage `0` is
    lawful, so the obligation of the object at the stage `0` is owed, and it refuses the fill. -/
theorem fillClosed_not_obligations (v : B.K) : ¬ Closed.Obligations τ (fillClosed v) := fun h =>
  nomatch h 0 (fun _ => Lawful.empty) 0 ⟨"a", List.mem_singleton_self _⟩

end Calculus.Alg.Scoped
