import Calculus.Bridge.Vectors
import Calculus.Lang.ScopePath
import Calculus.Dynamo.Analysis.ScopeCompat
import Calculus.Dynamo.Analysis.ScopeBelow
import Calculus.Dynamo.Lang.Store
import Calculus.Dynamo.Lang.Scope

/-!
# Verdicts, from a checked row list

A generated vector file states many verdicts of one form as a list of rows. A row is the name of
its vector, then the data of the vector. The comparator of a form answers one row. The file states
the comparator of each list in two projections: the kernel decides `failing ok rows = []`, and an
`#eval` prints `failing ok rows` at one instance of the caller functions. So the diagnostic names a
failing row by the comparator that the kernel reads.

The law of each comparator makes `true` the statement of the row. The lemmas of the separation
forms lift a checked list to the verdict of each row. The verdict of a separation row is the full
separation verdict of one pair. A row of a pair that the guard accepts holds two closed codecs: a
closed codec exists only for a guarded codec, so the type of the row states the guard, and the row
states the compatibility decision. A row of a pair that the guard refuses holds two graphs. A row
of a meet holds two closed codecs, the closed codec of the meet that `src/` built, and one pair of a
value and an attribute: the meet holds the pair where both factors hold the pair. The row reads each
factor as written, so the row states the cover and not the equation, because `src/` reads each
factor open.
-/

namespace Calculus

/-- The names of the rows whose comparator answers `false`. -/
def failing {α : Type} (ok : α → Bool) (rows : List (String × α)) : List String :=
  (rows.filter fun p => !ok p.2).map Prod.fst

/-- **A list with no failing row holds the comparator at each row.** -/
theorem ok_of_failing {α : Type} {ok : α → Bool} {rows : List (String × α)}
    (h : failing ok rows = []) : ∀ p ∈ rows, ok p.2 = true := fun p hp =>
  Bool.eq_false_imp_eq_true.mp fun hq => absurd
    ((congrArg (p.1 ∈ ·) h).mp
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by rw [hq]; rfl⟩)))
    List.not_mem_nil

/-! ## The evaluation forms -/

/-- A row of a write: the model writes the attribute that `src/` wrote. -/
def writesOk (p : Nat × Closed × Value × Attr) : Bool :=
  check p.1 ((p.2.1.meaning (libTable noCallers)).e p.2.2.1) (some p.2.2.2) == Verdict.same

/-- The law of `writesOk`: the `check` of the written attribute answers `.same`. -/
theorem writesOk_iff (p : Nat × Closed × Value × Attr) : writesOk p = true ↔
    check p.1 ((p.2.1.meaning (libTable noCallers)).e p.2.2.1) (some p.2.2.2) = .same :=
  beq_iff_eq

/-- A row of a refused value: the model writes nothing, as `src/` refused the value. -/
def writesNothingOk (p : Closed × Value) : Bool :=
  ((p.1.meaning (libTable noCallers)).e p.2).isNone

/-- The law of `writesNothingOk`: the model's write is `none`. -/
theorem writesNothingOk_iff (p : Closed × Value) :
    writesNothingOk p = true ↔ (p.1.meaning (libTable noCallers)).e p.2 = none :=
  Option.isNone_iff_eq_none

/-- A row of a read: under the caller table of the row, the model reads the value that `src/` read. -/
def readsOk (p : Callers × Nat × Closed × Attr × Value) : Bool :=
  vcheck p.2.1 ((p.2.2.1.meaning (libTable p.1)).p p.2.2.2.1) (some p.2.2.2.2) == Verdict.same

/-- The law of `readsOk`: the `vcheck` of the read value answers `.same`. -/
theorem readsOk_iff (p : Callers × Nat × Closed × Attr × Value) : readsOk p = true ↔
    vcheck p.2.1 ((p.2.2.1.meaning (libTable p.1)).p p.2.2.2.1) (some p.2.2.2.2) = .same :=
  beq_iff_eq

/-- A row of a refused attribute: under the caller table of the row, the model reads nothing, as
    `src/` refused the attribute. -/
def readsNothingOk (p : Callers × Closed × Attr) : Bool :=
  ((p.2.1.meaning (libTable p.1)).p p.2.2).isNone

/-- The law of `readsNothingOk`: the model's read is `none`. -/
theorem readsNothingOk_iff (p : Callers × Closed × Attr) :
    readsNothingOk p = true ↔ (p.2.1.meaning (libTable p.1)).p p.2.2 = none :=
  Option.isNone_iff_eq_none

/-- A row of a migration: under the caller table of the row, the model's migration of the attribute
    is the attribute that `src/` wrote again from the value that `src/` read, or nothing where
    `src/` refused the write. -/
def migratesOk (p : Callers × Nat × Closed × Attr × Option Attr) : Bool :=
  check p.2.1 ((p.2.2.1.meaning (libTable p.1)).mig p.2.2.2.1) p.2.2.2.2 == Verdict.same

/-- **A migration row states the migration, at each row.** -/
theorem migrates_of_rows {rows : List (String × (Callers × Nat × Closed × Attr × Option Attr))}
    (h : failing migratesOk rows = []) :
    ∀ p ∈ rows, (p.2.2.2.1.meaning (libTable p.2.1)).mig p.2.2.2.2.1 = p.2.2.2.2.2 :=
  fun p hp => check_same (beq_iff_eq.mp (ok_of_failing h p hp))

/-- A row of a guard: the graph guard on the graph gives the answer of `src/`. -/
def guardsOk (p : Graph × Bool) : Bool := p.1.guarded == p.2

/-- The law of `guardsOk`: the guard equals the answer. -/
theorem guardsOk_iff (p : Graph × Bool) : guardsOk p = true ↔ p.1.guarded = p.2 :=
  beq_iff_eq

/-- A row of an admission: the read row of the closed codec gives the answer of the decoder of
    `src/`. -/
def admitsOk (p : Closed × Attr × Bool) : Bool := p.1.AdmA (libTable noCallers) p.2.1 == p.2.2

/-- The law of `admitsOk`: the read row equals the answer. -/
theorem admitsOk_iff (p : Closed × Attr × Bool) :
    admitsOk p = true ↔ p.1.AdmA (libTable noCallers) p.2.1 = p.2.2 :=
  beq_iff_eq

/-! ## Disjointness -/

/-- A disjointness row: the two closed codecs, then the answers of `src/`'s `disjoint` and
    `viewsDisjoint`. The model reads the decision over the graphs, `Closed.disjoint` and
    `Closed.viewsDisjoint`, so a row that states `true` states a pair that shares no datum
    (`Closed.disjoint_sound`, `Closed.viewsDisjoint_sound`). -/
def disjointOk (p : Closed × Closed × Bool × Bool) : Bool :=
  (p.1.disjoint p.2.1 == p.2.2.1) && (p.1.viewsDisjoint p.2.1 == p.2.2.2)

/-- The law of `disjointOk`: both answers of the model equal the answers of `src/`. -/
theorem disjointOk_iff (p : Closed × Closed × Bool × Bool) : disjointOk p = true ↔
    p.1.disjoint p.2.1 = p.2.2.1 ∧ p.1.viewsDisjoint p.2.1 = p.2.2.2 := by
  rw [disjointOk, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

/-! ## Legacy construction -/

/-- A row of a legacy construction: the current term, the stored term, and the answer of `src/`:
    whether the declaration builds. The model reads `Closed.legacyOk`, so a row that states `true`
    states a pair where the two terms read one value at each attribute that both read
    (`Closed.legacyOk_sound`). -/
def legacyOkOk (p : Closed × Closed × Bool) : Bool :=
  p.1.legacyOk p.2.1 == p.2.2

/-- The law of `legacyOkOk`: the decision of the model equals the answer of `src/`. -/
theorem legacyOkOk_iff (p : Closed × Closed × Bool) :
    legacyOkOk p = true ↔ p.1.legacyOk p.2.1 = p.2.2 :=
  beq_iff_eq

/-! ## Set construction -/

/-- A row of a set construction: the element, and the answer of `src/`: whether the set builds. The
    model builds the set where the element stores one member of `S`, `N` or `B` (the obligation
    `SetElem`, read at the member that the syntax states, `μG`), and reads values of one such member
    (`νG`). A `legacy` takes the member that its two terms agree on, so a row of a `legacy` over two
    members states `false`. A union of a `number` and a `decimal` stores `N` and reads numbers and
    strings, so its row states `false`. -/
def setElemOk (p : Closed × Bool) : Bool :=
  (((Alg.Scoped.μG (S := dynSyn) (p.1.scope.graph p.1.root)).bind setMember).isSome &&
    ((Alg.Scoped.νG (S := dynSyn) (p.1.scope.graph p.1.root)).bind setMember).isSome) == p.2

/-- The law of `setElemOk`: the two members of the syntax decide the set as `src/` decided it. -/
theorem setElemOk_iff (p : Closed × Bool) :
    setElemOk p = true ↔
      (((Alg.Scoped.μG (S := dynSyn) (p.1.scope.graph p.1.root)).bind setMember).isSome &&
        ((Alg.Scoped.νG (S := dynSyn) (p.1.scope.graph p.1.root)).bind setMember).isSome) = p.2 :=
  beq_iff_eq

/-- **A row that states `true` certifies the square of the set.** Where a typed closed codec meets
    its core obligations and its root is a set over the element of the row, the set migrates as the
    image of the migration of its elements. The judgment gives the core laws of the element and keeps
    its members (`Closed.migKeeps_set`); the row gives the member of its values (`νG`). -/
theorem setElemOk_natural {α : Table} {t : Closed} (hty : t.Typed α) (hob : t.ObligationsCore α)
    {hk} {args} (hd : t.scope t.root = Alg.SFlat.down Alg.Scoped.TOp.set hk args)
    (hok : setElemOk (⟨t.N, t.scope, args ()⟩, true) = true) {k : SetKind} (S : NEFinset k.Carrier) :
    (t.meaning α).mig (k.wire S) =
      (neSetImage (fun x => ((Closed.meaning α ⟨t.N, t.scope, args ()⟩).mig (k.elem.into x)).bind
        k.elem.out) S).map k.wire := by
  let τ := Alg.tables dynSyn.o α dynTableA
  let c := Closed.meaning α ⟨t.N, t.scope, args ()⟩
  have hf : (t.meaning α).f = (setCodec c).f := by
    have hg : t.scope.graph t.root =
        Alg.Flat.node Alg.Scoped.TOp.set fun p => Alg.Flat.leaf (args p) := by
      simp only [Alg.SSys.graph, hd, Alg.SFlat.inl]; rfl
    refine (Alg.Scoped.Closed.meaning_f (τ := τ) t.scope t.root).trans ?_
    rw [hg]; rfl
  have hm : (t.meaning α).mig (k.wire S) = (setCodec c).mig (k.wire S) := by
    simp only [Alg.Codec.mig, Alg.Codec.p, Alg.Codec.e, hf]
  rw [hm]
  have hν : ((Alg.Scoped.νG (S := dynSyn) (t.scope.graph (args ()))).bind setMember).isSome = true := by
    have := (setElemOk_iff _).mp hok
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨μS, hμS⟩ := Option.isSome_iff_exists.mp hν
  obtain ⟨mv, hmv, hsm⟩ := Option.bind_eq_some_iff.mp hμS
  have h : LawfulCore c := Alg.Scoped.Closed.soundCore τ t.scope hty hob (args ())
  exact mig_setCodec_natural (fun m => Alg.Scoped.Closed.migKeeps_set τ t.scope hty hob hd m) hsm
    (fun hp => Alg.Scoped.Closed.νG_meaning (τ := τ) t.scope (args ()) hmv (h.canon hp)) S

/-! ## Separations -/

/-- An accepted pair: the decision accepts the two closed codecs. -/
def acceptedOk (p : Closed × Closed) : Bool := p.1.compatPair p.2

/-- An accepted pair of two options of one scope: the decision over one scope accepts the two roots. -/
def acceptedSharedOk (p : Closed.Shared) : Bool := p.compatPair

/-- A pair refused at compatibility: the decision refuses the two closed codecs. -/
def refusedOk (p : Closed × Closed) : Bool := !p.1.compatPair p.2

/-- A pair refused at the guard: the graph guard refuses a graph. -/
def guardRefusedOk (p : Graph × Graph) : Bool := !(p.1.guarded && p.2.guarded)

/-- **An accepted pair, at each row.** At every caller table, the two meanings agree at the host
    and at the dual, which is the obligation of the union. -/
theorem accepted_of_rows {rows : List (String × Closed × Closed)}
    (h : failing acceptedOk rows = []) (κ : Callers) : ∀ p ∈ rows,
    Alg.Agree .host (p.2.1.meaning (libTable κ)) (p.2.2.meaning (libTable κ)) ∧
      Alg.Agree .dual (p.2.1.meaning (libTable κ)) (p.2.2.meaning (libTable κ)) :=
  fun p hp => Closed.compatPair_sound (ok_of_failing h p hp) (libTable κ)

/-- **An accepted pair of two options of one scope, at each row.** At every caller table, the two
    meanings agree at the host and at the dual, which is the obligation of the union. -/
theorem acceptedShared_of_rows {rows : List (String × Closed.Shared)}
    (h : failing acceptedSharedOk rows = []) (κ : Callers) : ∀ p ∈ rows,
    Alg.Agree .host (p.2.meaning (libTable κ) p.2.left) (p.2.meaning (libTable κ) p.2.right) ∧
      Alg.Agree .dual (p.2.meaning (libTable κ) p.2.left) (p.2.meaning (libTable κ) p.2.right) :=
  fun p hp => Closed.Shared.compatPair_sound (ok_of_failing h p hp) (libTable κ)

/-- **A pair refused at compatibility, at each row.** The decision refuses the pair. -/
theorem refused_of_rows {rows : List (String × Closed × Closed)}
    (h : failing refusedOk rows = []) : ∀ p ∈ rows, p.2.1.compatPair p.2.2 = false := by
  intro p hp
  have h := ok_of_failing h p hp
  rwa [refusedOk, Bool.not_eq_true'] at h

/-- **A pair refused at the guard, at each row.** The guard refuses a graph. -/
theorem guardRefused_of_rows {rows : List (String × Graph × Graph)}
    (h : failing guardRefusedOk rows = []) :
    ∀ p ∈ rows, (p.2.1.guarded && p.2.2.guarded) = false := by
  intro p hp
  have h := ok_of_failing h p hp
  rwa [guardRefusedOk, Bool.not_eq_true'] at h

/-! ## Meets -/

/-- **The cover at three verdicts**: each verdict settles, and the third is `.same` where the first
    two are `.same`. A run out of fuel fails the cover. -/
def covers : Verdict → Verdict → Verdict → Bool
  | .exhausted, _, _ | _, .exhausted, _ | _, _, .exhausted => false
  | .same, .same, m => m == .same
  | _, _, _ => true

/-- Where the cover holds and neither of the first two verdicts is `.differ`, the third is `.same`. -/
theorem covers_same {a b m : Verdict} (h : covers a b m = true) (ha : a ≠ .differ)
    (hb : b ≠ .differ) : m = .same := by
  cases a <;> cases b <;> cases m <;> simp_all [covers]

/-- A row of a meet: `src/`'s meet `M` of `A` and `B` writes the attribute `s` from the value `v`
    wherever the model's `A` and `B` both write `s` from `v`. -/
def meetCoversOk : Nat × Closed × Closed × Closed × Value × Attr → Bool
  | (n, A, B, M, v, s) =>
    let mem := fun t : Closed => check n ((t.meaning (libTable noCallers)).e v) (some s)
    covers (mem A) (mem B) (mem M)

/-- The law of `meetCoversOk`: where the model's `A` and `B` write `s` from `v`, the model's `M`
    writes `s` from `v`. -/
theorem meetCoversOk_sound {n : Nat} {A B M : Closed} {v : Value} {s : Attr}
    (h : meetCoversOk (n, A, B, M, v, s) = true)
    (hA : (A.meaning (libTable noCallers)).e v = some s)
    (hB : (B.meaning (libTable noCallers)).e v = some s) :
    (M.meaning (libTable noCallers)).e v = some s :=
  check_same (covers_same h (fun hd => check_differ hd hA) (fun hd => check_differ hd hB))

/-- **A meet row covers the meet of the two meanings, at each row.** A pair of `Codec.meet` of the
    meanings of `A` and `B` at the write is a pair of the meaning of `M`. The decision of equality
    at `Attr` is a parameter: `Codec.meet` reads one, and the checker reads none. -/
theorem meetCovers_of_rows [DecidableEq Attr]
    {rows : List (String × Nat × Closed × Closed × Closed × Value × Attr)}
    (h : failing meetCoversOk rows = []) :
    ∀ x n A B M v s, (x, n, A, B, M, v, s) ∈ rows →
      (Alg.Codec.meet (A.meaning (libTable noCallers)) (B.meaning (libTable noCallers))).e v =
        some s → (M.meaning (libTable noCallers)).e v = some s :=
  fun _ _ _ _ _ _ _ hp hm =>
    let ⟨hA, hB⟩ := Alg.Codec.meet_f.mp hm
    meetCoversOk_sound (ok_of_failing h _ hp) hA hB

/-- A row of a meet read: `src/`'s meet `M` of `A` and `B` reads the value `v` from the attribute
    `s` wherever the model's `A` and `B` both read `v` from `s`. -/
def meetReadsOk : Nat × Closed × Closed × Closed × Value × Attr → Bool
  | (n, A, B, M, v, s) =>
    let mem := fun t : Closed => vcheck n ((t.meaning (libTable noCallers)).p s) (some v)
    covers (mem A) (mem B) (mem M)

/-- The law of `meetReadsOk`: where the model's `A` and `B` read `v` from `s`, the model's `M`
    reads `v` from `s`. -/
theorem meetReadsOk_sound {n : Nat} {A B M : Closed} {v : Value} {s : Attr}
    (h : meetReadsOk (n, A, B, M, v, s) = true)
    (hA : (A.meaning (libTable noCallers)).p s = some v)
    (hB : (B.meaning (libTable noCallers)).p s = some v) :
    (M.meaning (libTable noCallers)).p s = some v :=
  have read : ∀ {t : Closed}, (t.meaning (libTable noCallers)).p s = some v →
      vcheck n ((t.meaning (libTable noCallers)).p s) (some v) ≠ .differ :=
    fun ht hd => (veq_sound n v v).2 (by rw [ht] at hd; exact hd) rfl
  vcheck_same (covers_same h (read hA) (read hB))

/-- **A meet row covers the read of the meet of the two meanings, at each row.** A pair of
    `Codec.meet` of the meanings of `A` and `B` at the read is a pair of the meaning of `M`. -/
theorem meetReads_of_rows [DecidableEq Attr]
    {rows : List (String × Nat × Closed × Closed × Closed × Value × Attr)}
    (h : failing meetReadsOk rows = []) :
    ∀ x n A B M v s, (x, n, A, B, M, v, s) ∈ rows →
      (Alg.Codec.meet (A.meaning (libTable noCallers)) (B.meaning (libTable noCallers))).p s =
        some v → (M.meaning (libTable noCallers)).p s = some v :=
  fun _ _ _ _ _ _ _ hp hm =>
    let ⟨hA, hB⟩ := Alg.Codec.meet_f.mp hm
    meetReadsOk_sound (ok_of_failing h _ hp) hA hB

/-! ## Fits -/

/-- A row of a fit: the model's `A` writes the attribute `s` from the value `v`, the model's `P`
    writes some attribute from `v` exactly where `holds` is `true`, and where `holds` is `true`,
    the containment walk decides that `A` is below `P` at the host. `P` is the pattern as `src/`
    opens it, printed as a closed codec. Where `holds` is `false`, the row is a witness that `A`
    is not below `P`, so the walk answers `false` there by its soundness, and the row reads no
    second conjunct. -/
def fitsOk (p : Nat × Closed × Closed × Value × Attr × Bool) : Bool :=
  check p.1 ((p.2.1.meaning (libTable noCallers)).e p.2.2.2.1) (some p.2.2.2.2.1) == Verdict.same &&
    ((p.2.2.1.meaning (libTable noCallers)).e p.2.2.2.1).isSome == p.2.2.2.2.2 &&
    (!p.2.2.2.2.2 || p.2.1.belowAt .host p.2.2.1)

/-- The law of `fitsOk`: the model's `A` writes `s` from `v`, the model's `P` writes from `v`
    exactly where `holds` is `true`, and where `holds` is `true`, `P` writes from each value that
    `A` writes from: the fit of the host is a containment of the meanings. -/
theorem fitsOk_sound {n : Nat} {A P : Closed} {v : Value} {s : Attr} {holds : Bool}
    (h : fitsOk (n, A, P, v, s, holds) = true) :
    (A.meaning (libTable noCallers)).e v = some s ∧
      ((P.meaning (libTable noCallers)).e v).isSome = holds ∧
      (holds = true → ∀ w, ((A.meaning (libTable noCallers)).e w).isSome = true →
        ((P.meaning (libTable noCallers)).e w).isSome = true) := by
  simp only [fitsOk, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨check_same h.1.1, h.1.2, fun hh w => Closed.belowAt_sound ?_ _ w⟩
  simpa [hh] using h.2

/-- **A row of a fit that holds is a value of the value order.** Where both meanings hold each
    value that they write, the value `v` is a value of `A` and a value of `P`. -/
theorem fitsOk_held {n : Nat} {A P : Closed} {v : Value} {s : Attr}
    (h : fitsOk (n, A, P, v, s, true) = true)
    (hA : Alg.Carrier (A.meaning (libTable noCallers)))
    (hP : Alg.Carrier (P.meaning (libTable noCallers))) :
    (A.meaning (libTable noCallers)).T v ∧ (P.meaning (libTable noCallers)).T v :=
  let ⟨ha, hp, _⟩ := fitsOk_sound h
  let ⟨_, hw⟩ := Option.isSome_iff_exists.mp hp
  ⟨hA.domE ha, hP.domE hw⟩

/-- **A fit row states what the model's pattern writes at each row.** At each row, the model's
    `A` writes `s` from `v`, the model's `P` writes from `v` exactly where `holds` is `true`, and
    where `holds` is `true`, `P` writes from each value that `A` writes from. -/
theorem fits_of_rows
    {rows : List (String × Nat × Closed × Closed × Value × Attr × Bool)}
    (h : failing fitsOk rows = []) :
    ∀ x n A P v s holds, (x, n, A, P, v, s, holds) ∈ rows →
      (A.meaning (libTable noCallers)).e v = some s ∧
        ((P.meaning (libTable noCallers)).e v).isSome = holds ∧
        (holds = true → ∀ w, ((A.meaning (libTable noCallers)).e w).isSome = true →
          ((P.meaning (libTable noCallers)).e w).isSome = true) :=
  fun _ _ _ _ _ _ _ hp => fitsOk_sound (ok_of_failing h _ hp)


/-- A row of a walk: the containment walk decides whether `A` is below `P` at the host, as `src/`
    decides it. A fit row evaluates a value, and the evaluation runs each adapter of the table. The
    model's table names no function for the adapter of a caller, so a pair with such an adapter states
    this row. A row of a slice holds an option of a union and a clause, and whether
    the slice keeps the option. -/
def walkOk (p : Closed × Closed × Bool) : Bool := p.1.belowAt .host p.2.1 == p.2.2

/-- **A walk row with the verdict `true` states the fit at each table.** At each such row, `P` writes
    from each value that `A` writes from, at each table: the walk reads no function of the table. -/
theorem walks_of_rows {rows : List (String × Closed × Closed × Bool)}
    (h : failing walkOk rows = []) :
    ∀ x A P, (x, A, P, true) ∈ rows → ∀ (α : Table) w, ((A.meaning α).e w).isSome = true →
      ((P.meaning α).e w).isSome = true :=
  fun _ _ _ hp α w => Closed.belowAt_sound (beq_iff_eq.mp (ok_of_failing h _ hp)) α w

/-! ## The typing of a fill reduces in the kernel -/

/-- A row of a fill construction: a closed codec, and the answer of `src/`: whether the codec of
    each fill slot writes the constant of the slot (fillRefusal in src/codec/adapters.ts). The model reads the walk that
    the core obligations read, `Closed.fills` at the solution. -/
def fillsOk (p : Closed × Bool) : Bool :=
  Alg.Scoped.Closed.fills (Alg.tables dynSyn.o (libTable noCallers) dynTableA) p.1.scope == p.2

/-- The law of `fillsOk`: the walk of the core obligations equals the answer of `src/`. -/
theorem fillsOk_iff (p : Closed × Bool) :
    fillsOk p = true ↔
      Alg.Scoped.Closed.fills (Alg.tables dynSyn.o (libTable noCallers) dynTableA) p.1.scope = p.2 :=
  beq_iff_eq

/-- The closed codec of the read vector object_fallback_present: an object whose slot `a` is a
    `fill` of the string `"stand-in"`. -/
def fallbackPresent : Closed :=
  Closed.two (Scoped.Term.object ⟨{"a"}, fun _ => Scoped.ObjectSlot.fill 1 (.str "stand-in"), none⟩)
    Scoped.Term.string

/-- **The fills of `fallbackPresent` are typed at the solution**: the string codec of the solution
    writes the constant. The kernel decides the conjunct. -/
theorem fallbackPresent_fills :
    Alg.Scoped.Closed.fills (Alg.tables dynSyn.o (libTable noCallers) dynTableA)
      fallbackPresent.scope = true :=
  kernel_rfl%

/-- A closed object whose slot `a` is a `fill` of the string `"x"`. -/
def fillObject : Scoped.Graph.Term 0 :=
  Scoped.Graph.Term.object ⟨{"a"}, fun _ => Scoped.Graph.ObjectSlot.fill .string (.str "x"), none⟩

/-- A closed graph with a `fill` under a `held`: the inner and the outer term are `fillObject`. -/
def fillHeld : Scoped.Graph.Term 0 :=
  Scoped.Graph.Term.held false fillObject fillObject (.caller 0, false) []

/-- **`fillObject` meets its core obligations**: the kernel decides the typing of its fill. -/
theorem fillObject_obligationsCore :
    Alg.Scoped.ObligationsCoreC (Alg.tables dynSyn.o (libTable noCallers) dynTableA) fillObject :=
  ⟨fun p => by
    cases p with
    | inl _ => exact ⟨fun q => q.elim, trivial, rfl⟩
    | inr q => exact q.elim0, trivial, kernel_rfl%⟩

/-- **Each child of `fillHeld` meets its core obligations**: a wall child owes the typing of its
    fills. -/
theorem fillHeld_children : match fillHeld with
    | .node _ args =>
      ∀ p, Alg.Scoped.ObligationsCoreC (Alg.tables dynSyn.o (libTable noCallers) dynTableA) (args p)
    | .leaf _ => True :=
  fun p => by cases p <;> exact fillObject_obligationsCore

end Calculus
