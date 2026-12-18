import Calculus.Alg.Containers
import Calculus.Alg.Recursion

/-!
# Agreement of two codecs, one half at a time

Two partial bijections `s` and `t` are compatible when `s⁻¹t` and `st⁻¹` are idempotents
(Lawson). On codecs the two conditions are two halves of agreement. **Write agreement** says
that two writers of one value write one attribute. **Read agreement** says that two readers of
one attribute read one value. Over two lawful codecs, `Compat` is exactly the two halves
(`compat_iff_agree`), so `Compat` is symmetric there.

Each combinator keeps each half: a restriction on either side, a union option by option, one
adapter over two agreeing stored sides, and a list or an object position by position. The soundness of the decision `Scoped.compatPair` reads these lemmas, one per row.
-/

namespace Calculus.Alg

section Agree
variable {V M : Type}

/-- **Agreement at an orientation**: two maps at `o` that answer at one input give one output.
    At the host, two writers of one value write one attribute. At the dual, two readers of one
    attribute read one value. -/
def Agree (o : Orient) (c d : Codec V M) : Prop :=
  ∀ (x : V) (y z : V), c.f o x = some y → d.f o x = some z → y = z

/-- One half, by the side flag: `true` is the write half, at the host. -/
abbrev AgreeS (side : Bool) : Codec V M → Codec V M → Prop :=
  Agree (bif side then Orient.host else Orient.dual)

/-- **A congruence of agreement on each half is a congruence at every orientation.** A lemma
    that reads the asymmetric write and read of a combinator states the two halves apart. -/
theorem agree_of_agreeS {c d c' d' : Codec V M}
    (h : ∀ side, AgreeS side c d → AgreeS side c' d') : ∀ o, Agree o c d → Agree o c' d' :=
  Orient.both (P := fun o => Agree o c d → Agree o c' d') (h true) (h false)

/-- **Agreement at an orientation and at its dual is agreement at every orientation.** -/
theorem agree_all {c d : Codec V M} :
    ∀ {o : Orient}, Agree o c d → Agree o.op c d → ∀ o', Agree o' c d
  | ⟨(false, true), _⟩, h, h', o' => Orient.both (P := fun o' => Agree o' c d) h h' o'
  | ⟨(true, false), _⟩, h, h', o' => Orient.both (P := fun o' => Agree o' c d) h' h o'
  | ⟨(false, false), hn⟩, _, _, _ => absurd rfl hn
  | ⟨(true, true), hn⟩, _, _, _ => absurd rfl hn

/-- The empty codec agrees with every codec at each orientation. -/
theorem agree_empty_left (o : Orient) (d : Codec V M) : Agree o .empty d :=
  fun _ _ _ h => nomatch h

/-- …on the right as well. -/
theorem agree_empty_right (o : Orient) (c : Codec V M) : Agree o c .empty :=
  fun _ _ _ _ h => nomatch h

/-- Agreement is antitone on the left. -/
theorem agree_sub_left {o : Orient} {c c' d : Codec V M} (hs : Sub c c')
    (h : Agree o c' d) : Agree o c d :=
  fun x y z hy hz => h x y z (hs o x y hy) hz

/-- …and on the right. -/
theorem agree_sub_right {o : Orient} {c d d' : Codec V M} (hs : Sub d d')
    (h : Agree o c d') : Agree o c d :=
  fun x y z hy hz => h x y z hy (hs o x z hz)

/-- Two codecs below one function agree. -/
theorem agree_bound {o : Orient} {c d u : Codec V M} (hc : Sub c u) (hd : Sub d u) :
    Agree o c d := by
  intro x y z hy hz
  have h2 := hd o x z hz; rw [hc o x y hy] at h2; exact Option.some.inj h2

/-- Two codecs with apart domains at an orientation agree there. -/
theorem agree_apart {o : Orient} {c d : Codec V M}
    (h : ∀ x, ((c.f o x).isSome && (d.f o x).isSome) = false) : Agree o c d := by
  intro x y z hy hz; have := h x; rw [hy, hz] at this; exact nomatch this

/-- A union agrees with a partner where each option does. -/
theorem agree_alt_left {o : Orient} {os : List (Codec V M)} {μ : Option M} {d : Codec V M}
    (h : ∀ c ∈ os, Agree o c d) : Agree o (altCodec os μ) d := fun x y z hy hz =>
  let ⟨c, hc, _, hcy⟩ := altCodec_admits hy
  h c hc x y z hcy hz

/-- …and on the right. -/
theorem agree_alt_right {o : Orient} {os : List (Codec V M)} {μ : Option M} {c : Codec V M}
    (h : ∀ d ∈ os, Agree o c d) : Agree o c (altCodec os μ) := fun x y z hy hz =>
  let ⟨d, hd, _, hdz⟩ := altCodec_admits hz
  h d hd x y z hy hdz

/-- Two carried codecs over one prism agree at an orientation where their payload maps agree
    there. -/
theorem agree_carried {o : Orient} {γ : Type} {member : V → M} {s : Summand γ V M member}
    {P₁ P₂ : γ → Prop} {F₁ F₂ : Orient → γ → Option γ}
    (h : ∀ x d₁ d₂, F₁ o x = some d₁ → F₂ o x = some d₂ → d₁ = d₂) :
    Agree o (carriedCodec s P₁ F₁) (carriedCodec s P₂ F₂) := by
  intro v a b ha hb
  obtain ⟨x, d₁, hx, h1, rfl⟩ := carried_f.mp ha
  obtain ⟨x', d₂, hx', h2, rfl⟩ := carried_f.mp hb
  rw [hx] at hx'; cases hx'
  rw [h x d₁ d₂ h1 h2]

/-- Two rows over one list, codec by codec agreeing at each aligned position, traverse to one
    list. -/
theorem zip_agree {X Y : Type} (run : Codec V M → X → Option Y) (R : Codec V M → Codec V M → Prop)
    (hR : ∀ c d, R c d → ∀ x y y', run c x = some y → run d x = some y' → y = y')
    {ds₁ ds₂ : List (Codec V M)} (hF : List.Forall₂ R ds₁ ds₂) :
    ∀ (xs : List X) (ys₁ ys₂ : List Y), ds₁.length = xs.length →
      traverse (fun cx : Codec V M × X => run cx.1 cx.2) (ds₁.zip xs) = some ys₁ →
      traverse (fun cx : Codec V M × X => run cx.1 cx.2) (ds₂.zip xs) = some ys₂ → ys₁ = ys₂ := by
  induction hF with
  | nil =>
    intro xs ys₁ ys₂ hl h1 h2
    cases xs with
    | nil =>
      simp only [List.zip_nil_right, traverse_nil, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]
    | cons _ _ => exact (Nat.succ_ne_zero _ hl.symm).elim
  | cons hcd _ ih =>
    intro xs ys₁ ys₂ hl h1 h2
    cases xs with
    | nil => exact (Nat.succ_ne_zero _ hl).elim
    | cons x xs =>
      simp only [List.zip_cons_cons, traverse_cons, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h1 h2
      obtain ⟨y1, hy1, t1, ht1, rfl⟩ := h1
      obtain ⟨y2, hy2, t2, ht2, rfl⟩ := h2
      rw [hR _ _ hcd x y1 y2 hy1 hy2, ih xs t1 t2 (Nat.succ.inj hl) ht1 ht2]

/-- **Two lists agree where the two rows agree at each common length**, position by position, at
    each orientation. -/
theorem agree_list {o : Orient} {member : V → M} {sL : Summand (List V) V M member}
    {pre suf pre' suf' : List (Codec V M)} {sp sp' : Option (Codec V M)}
    (h : ∀ n ds ds', slotsL pre sp suf n = some ds → slotsL pre' sp' suf' n = some ds' →
      List.Forall₂ (Agree o) ds ds') :
    Agree o (listCodec sL pre sp suf) (listCodec sL pre' sp' suf') := by
  refine agree_carried fun vs d₁ d₂ h1 h2 => ?_
  obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
  obtain ⟨ps', hal', htr'⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨ds', hs', hlen', rfl⟩ := alignL_eq_some.mp hal'
  exact zip_agree (fun c v => c.f o v) (Agree o) (fun c d hcd v y y' hy hy' => hcd v y y' hy hy')
    (h vs.length ds ds' hs hs') vs d₁ d₂ hlen htr htr'

/-- **Two objects agree where the two codecs of each name agree**, and where the two slots of each
    name answer alike at absence, at each orientation. -/
theorem agree_object {o : Orient} {member : V → M} {sM : Summand (MapOf V) V M member}
    {sems₁ sems₂ : MapOf (FieldSem V M)} {rest₁ rest₂ : RestSem V M}
    (h : ∀ k c₁ c₂, entryCodec sems₁ (rcOf rest₁) k = some c₁ →
      entryCodec sems₂ (rcOf rest₂) k = some c₂ → Agree o c₁ c₂)
    (hA : ∀ k y₁ y₂, absentOf o (sems₁.at k) = some y₁ → absentOf o (sems₂.at k) = some y₂ →
      y₁ = y₂) :
    Agree o (objectCodec sM sems₁ rest₁) (objectCodec sM sems₂ rest₂) := by
  refine agree_carried fun m d₁ d₂ h1 h2 => MapOf.ext_at fun k => ?_
  have e1 := objAt_at h1 k
  have e2 := objAt_at h2 k
  rcases (m.at k).eq_none_or_eq_some with hm | ⟨v, hm⟩
  · rw [hm] at e1 e2
    exact hA k _ _ e1 e2
  · rw [hm] at e1 e2
    simp only [liftTable, Option.map_eq_some_iff] at e1 e2
    obtain ⟨a₁, ha₁, he₁⟩ := e1
    obtain ⟨a₂, ha₂, he₂⟩ := e2
    obtain ⟨c₁, hc₁, hr₁⟩ := Option.bind_eq_some_iff.mp ha₁
    obtain ⟨c₂, hc₂, hr₂⟩ := Option.bind_eq_some_iff.mp ha₂
    rw [← he₁, ← he₂, (h k c₁ c₂ hc₁ hc₂ : Agree o c₁ c₂) _ _ _ hr₁ hr₂]

/-- **The codec lemma.** Over two lawful codecs, the tree's `Compat` is exactly agreement on
    both halves. So `Compat` is symmetric there, and it is Lawson's compatibility of two partial
    bijections: `s⁻¹t` and `st⁻¹` are idempotents. -/
theorem compat_iff_agree {member : V → M} {c d : Codec V M}
    (hc : Lawful member c) (hd : Lawful member d) :
    Compat c d ↔ (Agree .host c d ∧ Agree .dual c d) := by
  constructor
  · intro h
    refine ⟨fun v a b ha hb => (h.e_agree hc.core (fun _ _ hp => hd.canon hp) ha hb).symm,
      fun a t w ht hw => (h.p_agree ht hw).symm⟩
  · rintro ⟨hE, hP⟩
    exact compat_of_agree (fun _ _ hp => hc.canon hp) hd hE (fun a t w ht hw => (hP a t w ht hw).symm)

/-- …so `Compat` is symmetric over two lawful codecs. -/
theorem compat_symm {member : V → M} {c d : Codec V M}
    (hc : Lawful member c) (hd : Lawful member d) (h : Compat c d) : Compat d c := by
  obtain ⟨hE, hP⟩ := (compat_iff_agree hc hd).mp h
  exact (compat_iff_agree hd hc).mpr
    ⟨fun v a b ha hb => (hE v b a hb ha).symm, fun a t w ht hw => (hP a w t hw ht).symm⟩

/-! ### The union is the join

The meaning of a union is the join of its options: the union sends `x` to `y` exactly where some
option does. The join is defined where the options agree, and the first admitter is how the
host computes it. So under agreement no order of the options is observable, and no lawfulness
is needed. -/

/-- Pairwise agreement of a family at one orientation. -/
def PAgree (o : Orient) (os : List (Codec V M)) : Prop := ∀ c ∈ os, ∀ d ∈ os, Agree o c d

/-- **The join** of a family: `j` sends `x` to `y` exactly where some option does. -/
def IsJoin (os : List (Codec V M)) (j : Codec V M) : Prop :=
  ∀ o x y, j.f o x = some y ↔ ∃ c ∈ os, c.f o x = some y

/-- Under agreement at `o`, the first admitter answers what any admitter answers. -/
theorem select_eq_join {o : Orient} {os : List (Codec V M)} (h : PAgree o os) (x y : V) :
    select os (·.f o) x = some y ↔ ∃ c ∈ os, c.f o x = some y :=
  select_eq_join_at (fun c hc d hd => h c hc d hd x) y

/-- **Order is unobservable** at `o` under agreement at `o`. -/
theorem select_perm {o : Orient} {os os' : List (Codec V M)} (hp : os.Perm os')
    (h : PAgree o os) (x : V) : select os (·.f o) x = select os' (·.f o) x := by
  have h' : PAgree o os' := fun c hc d hd => h c (hp.mem_iff.mpr hc) d (hp.mem_iff.mpr hd)
  refine option_eq_of_some_iff fun y => ?_
  rw [select_eq_join h x y, select_eq_join h' x y]
  exact ⟨fun ⟨c, hc, hy⟩ => ⟨c, hp.mem_iff.mp hc, hy⟩,
    fun ⟨c, hc, hy⟩ => ⟨c, hp.mem_iff.mpr hc, hy⟩⟩

/-- **The union is the join**, at both orientations that `altCodec` reads. -/
theorem altCodec_eq_join {os : List (Codec V M)} (μ : Option M)
    (hh : PAgree .host os) (hd : PAgree .dual os) : IsJoin os (altCodec os μ) :=
  Orient.both (P := fun o => ∀ x y, (altCodec os μ).f o x = some y ↔ ∃ c ∈ os, c.f o x = some y)
    (select_eq_join hh) (select_eq_join hd)

/-- **The square of the union**: under write agreement, the migration of a union is the migration
    of each option that reads the attribute. -/
theorem mig_altCodec {os : List (Codec V M)} {μA : Option M} {member : V → M}
    (h : ∀ o ∈ os, LawfulCore member o) (hC : ∀ o ∈ os, ∀ o' ∈ os, Compat o o')
    (hW : ∀ o ∈ os, ∀ o' ∈ os, Agree Orient.host o o')
    {a b : V} (hm : (altCodec os μA).mig a = some b) {o : Codec V M} (ho : o ∈ os)
    (hr : (o.p a).isSome) : o.mig a = some b := by
  obtain ⟨t, hp, he⟩ := Codec.mig_eq_some.mp hm
  obtain ⟨r, hrm, _, hrp⟩ := altCodec_admits hp
  obtain ⟨w, hwm, _, hwe⟩ := altCodec_admits he
  have hop : o.p a = some t := hC r hrm o ho a t hrp (Or.inl hr)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((h o ho).canon hop)
  rw [hW w hwm o ho t b b' hwe hb']
  exact Codec.mig_of hop hb'

/-- A predicate that the migration of each option keeps, the migration of the union keeps. -/
theorem MigKeeps.altCodec {os : List (Codec V M)} {μA : Option M} {member : V → M}
    (h : ∀ o ∈ os, LawfulCore member o) (hC : ∀ o ∈ os, ∀ o' ∈ os, Compat o o')
    (hW : ∀ o ∈ os, ∀ o' ∈ os, Agree Orient.host o o') {q : V → Prop}
    (hq : ∀ o ∈ os, MigKeeps o q) : MigKeeps (altCodec os μA) q := fun hqa hm => by
  obtain ⟨t, hp, _⟩ := Codec.mig_eq_some.mp hm
  obtain ⟨r, hr, hrs, -⟩ := altCodec_admits hp
  exact hq r hr hqa (mig_altCodec h hC hW hm hr hrs)

/-- An option with the core laws that reads `1` and `2` as `0`, and writes `0` to `1`. -/
def wrOne : Codec Nat Unit :=
  Codec.ofEP (fun _ => True) none (fun v => if v = 0 then some 1 else none)
    (fun a => if a = 1 ∨ a = 2 then some 0 else none)
/-- …and one that writes `0` to `2`. -/
def wrTwo : Codec Nat Unit :=
  Codec.ofEP (fun _ => True) none (fun v => if v = 0 then some 2 else none)
    (fun a => if a = 1 ∨ a = 2 then some 0 else none)

/-- `wrOne` keeps the core laws. -/
theorem wrOne_core : LawfulCore (fun _ : Nat => ()) wrOne where
  retract {t a} he := by
    simp only [wrOne, Codec.ofEP_e, Codec.ofEP_p] at he ⊢
    split at he <;> simp_all
  canon {a t} hp := by
    simp only [wrOne, Codec.ofEP_e, Codec.ofEP_p] at hp ⊢
    split at hp <;> simp_all
  writes hμ := nomatch hμ

/-- `wrTwo` keeps the core laws. -/
theorem wrTwo_core : LawfulCore (fun _ : Nat => ()) wrTwo where
  retract {t a} he := by
    simp only [wrTwo, Codec.ofEP_e, Codec.ofEP_p] at he ⊢
    split at he <;> simp_all
  canon {a t} hp := by
    simp only [wrTwo, Codec.ofEP_e, Codec.ofEP_p] at hp ⊢
    split at hp <;> simp_all
  writes hμ := nomatch hμ

/-- `wrOne` and `wrTwo` are pairwise `Compat`. -/
theorem compat_wr : Compat wrOne wrTwo ∧ Compat wrTwo wrOne := by
  constructor <;> intro a t hp _ <;> simpa [wrOne, wrTwo] using hp

/-- **Without write agreement, the order of a union is observable**: `wrOne` and `wrTwo` keep the
    core laws and are pairwise `Compat`, and the union of the two migrates `1` by the order. -/
theorem altCodec_order :
    (altCodec [wrOne, wrTwo] none).mig 1 = some 1 ∧ (altCodec [wrTwo, wrOne] none).mig 1 = some 2 :=
  ⟨rfl, rfl⟩

/-- **The older option of a `legacy`.** The option writes nothing. The option reads through `r` at
    an attribute where `c` writes the answer. The held set is the write domain of `c`, because the
    option reads only such values: a held set must hold each value that the read gives. -/
def readOnly (c : Codec V M) (r : V → Option V) : Codec V M :=
  Codec.ofEP (fun v => (c.e v).isSome = true) c.μ (fun _ => none)
    (fun a => (r a).filter fun v => (c.e v).isSome)

/-- **The older option is on its carrier**, with no premise: each value that it reads, `c` writes. -/
theorem carrier_readOnly (c : Codec V M) (r : V → Option V) : Carrier (readOnly c r) where
  domE h := nomatch h
  ranP {a v} h := by
    have h' : (r a).filter (fun v => (c.e v).isSome) = some v := h
    exact (Option.filter_eq_some_iff.mp h').2

/-- The coherence of the rule `(alternate reader)`: the current codec and the older option read one
    value at each attribute that both read. The older option reads only an answer that the current
    codec can write, so the premise asks nothing of another answer. This is the premise of
    order-freedom. -/
def ReadsCoherently (c : Codec V M) (r : V → Option V) : Prop := Agree .dual c (readOnly c r)

/-- **The pointwise form of the coherence.** Where `r` answers a value that `c` can write, and `c`
    reads the attribute, the two answers are one value. -/
theorem readsCoherently_iff (c : Codec V M) (r : V → Option V) :
    ReadsCoherently c r ↔
      ∀ a v, r a = some v → (c.e v).isSome → ∀ v', c.p a = some v' → v = v' :=
  ⟨fun h a v hr he v' hp => (h a v' v hp (by simp [readOnly, hr, he])).symm,
    fun h a y z hy hz =>
      have ⟨hr, he⟩ := Option.filter_eq_some_iff.mp hz
      (h a z hr he y hy).symm⟩

/-- Every codec agrees with itself at each orientation. -/
theorem agree_self (o : Orient) (c : Codec V M) : Agree o c c :=
  fun _ _ _ hy hz => Option.some.inj (hy.symm.trans hz)

/-- **Agreement of a family of two** is the four agreements of the two pairs. -/
theorem pagree_pair {o : Orient} {c d : Codec V M} (hcc : Agree o c c) (hcd : Agree o c d)
    (hdc : Agree o d c) (hdd : Agree o d d) : PAgree o [c, d] :=
  List.forall_mem_cons.mpr
    ⟨List.forall_mem_cons.mpr ⟨hcc, List.forall_mem_cons.mpr ⟨hcd, fun _ h => nomatch h⟩⟩,
      List.forall_mem_cons.mpr
        ⟨List.forall_mem_cons.mpr ⟨hdc, List.forall_mem_cons.mpr ⟨hdd, fun _ h => nomatch h⟩⟩,
          fun _ h => nomatch h⟩⟩

/-- **A `legacy` is the union of the current codec and the older option**, at each orientation. -/
theorem extendRead_f_eq_alt (c : Codec V M) (r : V → Option V) :
    ∀ o x, (c.extendRead r).f o x = (altCodec [c, readOnly c r] c.μ).f o x := by
  refine Orient.both
    (P := fun o => ∀ x, (c.extendRead r).f o x = (altCodec [c, readOnly c r] c.μ).f o x) ?_ ?_
  · intro x
    simp [altCodec, select_cons, select_nil_eq, readOnly, Codec.extendRead]
  · intro x
    simp [altCodec, select_cons, select_nil_eq, readOnly, Codec.extendRead]
    have hp : c.f Orient.dual x = c.p x := rfl
    rw [hp]
    split
    · simp [*]
    · simp [*]
      intro h a ha
      simpa [ha] using h

/-- **The write half holds with no premise.** The older option writes nothing. -/
theorem pagree_host (c : Codec V M) (r : V → Option V) : PAgree .host [c, readOnly c r] :=
  pagree_pair (agree_self _ _) (fun _ _ _ _ hz => nomatch hz) (fun _ _ _ hy _ => nomatch hy)
    (agree_self _ _)

/-- **Under coherence, a `legacy` is the join of its two options.** The order of the options does not
    matter. -/
theorem legacy_isJoin (c : Codec V M) (r : V → Option V) (h : ReadsCoherently c r) :
    IsJoin [c, readOnly c r] (altCodec [c, readOnly c r] c.μ) :=
  altCodec_eq_join c.μ (pagree_host c r)
    (pagree_pair (agree_self _ _) h (fun x y z hy hz => (h x z y hz hy).symm) (agree_self _ _))

/-- **Coherence is exactly the condition under which the read of a `legacy` is the order-free union**
    of the base read and the gated older read. The base does not need precedence. Without the gate
    the union is wider, because the older reader can answer a value that `c` cannot write. -/
theorem extendRead_p_union {c : Codec V M} {r : V → Option V} :
    ReadsCoherently c r ↔ ∀ a v,
      ((c.extendRead r).p a = some v ↔ c.p a = some v ∨ (r a = some v ∧ (c.e v).isSome)) :=
  ⟨fun h a v => by
    have hf : (c.extendRead r).p a = (c.extendRead r).f Orient.dual a := rfl
    rw [hf, extendRead_f_eq_alt c r Orient.dual a, legacy_isJoin c r h Orient.dual a v]
    simp [readOnly, Option.filter_eq_some_iff],
    fun h => (readsCoherently_iff c r).mpr fun a v hr he v' hp =>
      Option.some.inj (((h a v).mpr (.inr ⟨hr, he⟩)).symm.trans ((h a v').mpr (.inl hp)))⟩

/-- A join is unique at the maps. -/
theorem join_unique {os : List (Codec V M)} {j j' : Codec V M} (h : IsJoin os j)
    (h' : IsJoin os j') : j.f = j'.f :=
  funext fun o => funext fun x => option_eq_of_some_iff fun y => (h o x y).trans (h' o x y).symm

/-- **The join is monotone**: grow each option inside an agreeing family, and the union grows. -/
theorem altCodec_mono {o : Orient} {os os' : List (Codec V M)} {μ μ' : Option M}
    (hs : ∀ c ∈ os, ∃ c' ∈ os', ∀ x y, c.f o x = some y → c'.f o x = some y)
    (h' : PAgree o os') {x y : V} (hy : (altCodec os μ).f o x = some y) :
    (altCodec os' μ').f o x = some y :=
  select_mono_at (fun c hc => let ⟨c', h1, h2⟩ := hs c hc; ⟨c', h1, h2 x⟩)
    (fun c hc d hd => h' c hc d hd x) hy

/-- `union(c₁ … cₙ) = union(c_σ(1) … c_σ(n))`, **on the nose**, over pairwise agreeing options. -/
theorem altCodec_perm {os os' : List (Codec V M)} (h : os.Perm os') (μA : Option M)
    (hh : PAgree .host os) (hd : PAgree .dual os) : altCodec os μA = altCodec os' μA :=
  Codec.ext (funext fun _ => propext ⟨fun ⟨o, ho, hT⟩ => ⟨o, h.mem_iff.mp ho, hT⟩,
      fun ⟨o, ho, hT⟩ => ⟨o, h.mem_iff.mpr ho, hT⟩⟩) rfl
    (funext (select_perm h hh)) (funext (select_perm h hd))

/-- The row as the table states it, in `≡`: `Codec.Equiv.refl` transported along the equality. -/
theorem equiv_altCodec_perm {os os' : List (Codec V M)} (h : os.Perm os') (μA : Option M)
    (hh : PAgree .host os) (hd : PAgree .dual os) :
    Codec.Equiv (altCodec os μA) (altCodec os' μA) :=
  altCodec_perm h μA hh hd ▸ Codec.Equiv.refl _

/-- `union(c₁, c₂, …) ≡ union(c₂, c₁, …)`, the general theorem at `List.Perm.swap`. -/
theorem equiv_altCodec_swap (o₁ o₂ : Codec V M) (os : List (Codec V M)) (μA : Option M)
    (hh : PAgree .host (o₁ :: o₂ :: os)) (hd : PAgree .dual (o₁ :: o₂ :: os)) :
    Codec.Equiv (altCodec (o₁ :: o₂ :: os) μA) (altCodec (o₂ :: o₁ :: os) μA) :=
  equiv_altCodec_perm (List.Perm.swap o₂ o₁ os) μA hh hd

end Agree

end Calculus.Alg
