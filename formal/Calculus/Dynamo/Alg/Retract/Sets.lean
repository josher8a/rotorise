import Calculus.Alg.Retract.Primitives
import Calculus.Dynamo.Alg.Products
import Calculus.Dynamo.AttrEq

/-!
# The set on retracts at the DynamoDB carrier

The set is the lift of a retract to finite sets, read through the set constructor of `Attr`.

* `setRetract.lift r` is a retract of `Finset V`: a set is in a domain where each element is, and
  the maps are the images.
* `setRetract.PIso` is a partial isomorphism, and `setRetract.setIso` is the one between a wire set
  and the finite set of its elements.
* `setRetract.pull j lb` reads a retract `lb` through a partial isomorphism `j`. The read is cut to
  the sets whose written form embeds.
* `setRetract r` is the pull of the lift through `setIso`. It is total and monotone with no
  premise.

The write square to `setCodec` holds with no premise (`setRetract_square_e`). The read square holds
exactly under `setRetract.ReadCut`: where a stored set is read, the write of the read elements
embeds (`setRetract_square_p_iff`). The bound `setRetract.Bound` (the retract writes one member that
a set holds) and the migration obligation of the tree each give the read condition.
-/

namespace Calculus

open Alg

namespace setRetract

/-! ## The lift to finite sets -/

section Lift
variable {V : Type} [DecidableEq V]

/-- **The lift of a retract to finite sets**: a set is in a domain where each element is, and the
    maps are the images. -/
def lift (r : Retract V) : Retract (Finset V) :=
  Retract.ofTotal (fun S => decide (∀ v ∈ S, r.A v = true)) (fun S => decide (∀ v ∈ S, r.B v = true))
    (fun S => S.image r.et) (fun S => S.image r.pt)
    (fun S h => decide_eq_true fun _ hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Retract.et_B (of_decide_eq_true h v hv))
    (fun S h => decide_eq_true fun _ hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Retract.pt_A (of_decide_eq_true h v hv))
    (fun S h => Finset.ext fun y => by
      constructor
      · intro hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [Retract.pt_et (of_decide_eq_true h v hv)]; exact hv
      · intro hy
        exact Finset.mem_image.mpr ⟨r.et y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
          Retract.pt_et (of_decide_eq_true h y hy)⟩)

/-- The write of the lift is the image on its domain. -/
theorem lift_et {r : Retract V} {S : Finset V} (h : ∀ v ∈ S, r.A v = true) :
    (lift r).et S = S.image r.et :=
  Retract.ofTotal_et (A := fun S => decide (∀ v ∈ S, r.A v = true)) (decide_eq_true h)

/-- The read of the lift is the image on its domain. -/
theorem lift_pt {r : Retract V} {S : Finset V} (h : ∀ v ∈ S, r.B v = true) :
    (lift r).pt S = S.image r.pt :=
  Retract.ofTotal_pt (B := fun S => decide (∀ v ∈ S, r.B v = true)) (decide_eq_true h)

/-- **The lift is monotone**, with no premise. -/
theorem lift_le {r r' : Retract V} (h : r.Le r') : (lift r).Le (lift r') :=
  Retract.le_ofTotal
    (fun _ hS => decide_eq_true fun v hv => h.A v (of_decide_eq_true hS v hv))
    (fun _ hS => Finset.image_congr fun v hv => h.e v (of_decide_eq_true hS v hv))
    (fun _ hS => decide_eq_true fun v hv => h.B v (of_decide_eq_true hS v hv))
    (fun _ hS => Finset.image_congr fun v hv => h.p v (of_decide_eq_true hS v hv))

end Lift

/-! ## The partial isomorphism of the set constructor -/

/-- **A partial isomorphism** between `V` and `W`: each map inverts the other where it answers. -/
structure PIso (V W : Type) where
  proj : V → Option W
  emb : W → Option V
  emb_proj : ∀ {w v}, emb w = some v → proj v = some w
  proj_emb : ∀ {v w}, proj v = some w → emb w = some v

/-- The string of an attribute `S`. -/
def strOf : Attr → Option String
  | .s x => some x
  | _ => none

/-- The numeral of an attribute `N`. -/
def numOf : Attr → Option WFNumeral
  | .n x => some x
  | _ => none

/-- The bytes of an attribute `B`. -/
def bytOf : Attr → Option Bytes
  | .b x => some x
  | _ => none

/-- A finite set with its proof of nonemptiness, decided on the size of the set. -/
def neOf {α : Type} (T : Finset α) : Option (NEFinset α) :=
  match h : T.val.card with
  | 0 => none
  | _ + 1 => some ⟨T, Multiset.card_pos_iff_exists_mem.mp (by rw [h]; exact Nat.succ_pos _)⟩

/-- The set under `neOf` is the set. -/
theorem neOf_val {α : Type} {T : Finset α} {N : NEFinset α} (h : neOf T = some N) : N.1 = T := by
  unfold neOf at h
  split at h
  · cases h
  · cases h; rfl

/-- `neOf` answers at a nonempty set. -/
theorem neOf_of {α : Type} {T : Finset α} (h : T.Nonempty) : neOf T = some ⟨T, h⟩ := by
  unfold neOf
  split
  · next hc =>
    exact absurd (Multiset.card_pos_iff_exists_mem.mpr h) (by rw [hc]; exact Nat.lt_irrefl 0)
  · rfl

/-- One kind of wire set: the elements are `out` of a set of attributes. -/
def embK {α : Type} [DecidableEq α] (out : Attr → Option α) (wrap : NEFinset α → Attr)
    (X : Finset Attr) : Option Attr :=
  match setImage out X with
  | some T => (neOf T).map wrap
  | none => none

/-- The elements of a wire set. -/
def projS : Attr → Option (Finset Attr)
  | .ss S => setImage (fun x => some (Attr.s x)) S.1
  | .ns S => setImage (fun x => some (Attr.n x)) S.1
  | .bs S => setImage (fun x => some (Attr.b x)) S.1
  | _ => none

/-- The wire set of a finite set of attributes of one kind. -/
def embS (X : Finset Attr) : Option Attr :=
  (embK strOf .ss X).or ((embK numOf .ns X).or (embK bytOf .bs X))

section Kind
variable {α : Type} [DecidableEq α] {out : Attr → Option α} {inj : α → Attr}
  {wrap : NEFinset α → Attr}

/-- A wire set of one kind is the image of its elements. -/
theorem embK_some (hinv : ∀ a x, out a = some x → inj x = a) {X : Finset Attr} {a : Attr}
    (h : embK out wrap X = some a) :
    ∃ T : NEFinset α, a = wrap T ∧ setImage (fun x => some (inj x)) T.1 = some X := by
  unfold embK at h
  split at h
  · next T hT =>
    cases hN : neOf T with
    | none => rw [hN] at h; cases h
    | some N =>
      rw [hN] at h; cases h
      refine ⟨N, rfl, ?_⟩
      rw [neOf_val hN]
      exact setImage_inv (fun a x hx => by rw [hinv a x hx]) hT
  · cases h

/-- The image of the elements of a set of one kind embeds as that set. -/
theorem embK_of (hout : ∀ x, out (inj x) = some x) {S : NEFinset α} {X : Finset Attr}
    (h : setImage (fun x => some (inj x)) S.1 = some X) : embK out wrap X = some (wrap S) := by
  have hX : setImage out X = some S.1 := setImage_inv (fun x y hxy => by
    cases hxy; exact hout x) h
  unfold embK; rw [hX]
  show (neOf S.1).map wrap = _
  rw [neOf_of S.2]
  rfl

omit [DecidableEq α] in
/-- The image of the elements of a set of one kind embeds as no set of another kind. -/
theorem embK_none {β : Type} [DecidableEq β] {out' : Attr → Option β} {wrap' : NEFinset β → Attr}
    (hno : ∀ x, out' (inj x) = none) {S : NEFinset α} {X : Finset Attr}
    (h : setImage (fun x => some (inj x)) S.1 = some X) : embK out' wrap' X = none := by
  obtain ⟨y, hy⟩ := setImage_nonempty h S.2
  obtain ⟨x, -, hx⟩ := (mem_setImage h y).mp hy
  cases hx
  unfold embK; rw [setImage_none_of hy (hno x)]

end Kind

/-- **The set constructor as a partial isomorphism**: a wire set and the finite set of its
    elements. Defined at a nonempty finite set of one kind only. -/
def setIso : PIso Attr (Finset Attr) where
  proj := projS
  emb := embS
  emb_proj {X v} h := by
    unfold embS at h
    cases h1 : embK strOf .ss X with
    | some a =>
      rw [h1] at h; cases h
      obtain ⟨T, rfl, hT⟩ := embK_some (inj := Attr.s) (fun a x hx => by
        cases a <;> simp [strOf] at hx; rw [hx]) h1
      exact hT
    | none =>
      rw [h1] at h
      cases h2 : embK numOf .ns X with
      | some a =>
        rw [h2] at h; cases h
        obtain ⟨T, rfl, hT⟩ := embK_some (inj := Attr.n) (fun a x hx => by
          cases a <;> simp [numOf] at hx; rw [hx]) h2
        exact hT
      | none =>
        rw [h2] at h
        obtain ⟨T, rfl, hT⟩ := embK_some (inj := Attr.b) (fun a x hx => by
          cases a <;> simp [bytOf] at hx; rw [hx]) (show embK bytOf .bs X = some v from h)
        exact hT
  proj_emb {v X} h := by
    unfold embS
    cases v with
    | ss S =>
      rw [embK_of (inj := Attr.s) (fun _ => rfl) h]; rfl
    | ns S =>
      rw [embK_none (inj := Attr.n) (fun _ => rfl) h, embK_of (inj := Attr.n) (fun _ => rfl) h]; rfl
    | bs S =>
      rw [embK_none (inj := Attr.b) (fun _ => rfl) h, embK_none (inj := Attr.b) (fun _ => rfl) h,
        embK_of (inj := Attr.b) (fun _ => rfl) h]; rfl
    | _ => cases h

/-! ## The pull along a partial isomorphism -/

section Pull
variable {W : Type}

/-- The write domain of the pull. -/
def qA (j : PIso Attr W) (lb : Retract W) (v : Attr) : Bool :=
  match j.proj v with
  | some X => lb.A X && (j.emb (lb.et X)).isSome
  | none => false

/-- The read domain of the pull: the read embeds, and its write embeds. -/
def qB (j : PIso Attr W) (lb : Retract W) (a : Attr) : Bool :=
  match j.proj a with
  | some Y => lb.B Y && (j.emb (lb.pt Y)).isSome && (j.emb (lb.et (lb.pt Y))).isSome
  | none => false

/-- The write of the pull. -/
def qE (j : PIso Attr W) (lb : Retract W) (v : Attr) : Attr :=
  match j.proj v with
  | some X => (j.emb (lb.et X)).getD v
  | none => v

/-- The read of the pull. -/
def qP (j : PIso Attr W) (lb : Retract W) (a : Attr) : Attr :=
  match j.proj a with
  | some Y => (j.emb (lb.pt Y)).getD a
  | none => a

/-- An embedded value projects back. -/
theorem emb_get {j : PIso Attr W} {w : W} (h : (j.emb w).isSome = true) {d : Attr} :
    j.proj ((j.emb w).getD d) = some w := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv]; exact j.emb_proj hv

/-- **The pull of a retract along a partial isomorphism**. The read is cut to the values whose
    written form embeds. Total, no premise. -/
def pull (j : PIso Attr W) (lb : Retract W) : Retract Attr :=
  Retract.ofTotal (qA j lb) (qB j lb) (qE j lb) (qP j lb)
    (fun v h => by
      unfold qA at h
      cases hv : j.proj v with
      | none => rw [hv] at h; cases h
      | some X =>
        rw [hv] at h
        obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp h
        unfold qB qE; rw [hv]; simp only
        rw [emb_get hE]; simp only
        rw [Retract.pt_et hA, j.proj_emb hv, Retract.et_B hA]
        simpa using hE)
    (fun a h => by
      unfold qB at h
      cases ha : j.proj a with
      | none => rw [ha] at h; cases h
      | some Y =>
        rw [ha] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hB, hP⟩, hEP⟩ := h
        unfold qA qP; rw [ha]; simp only
        rw [emb_get hP]; simp only
        rw [Retract.pt_A hB]; simpa using hEP)
    (fun v h => by
      unfold qA at h
      cases hv : j.proj v with
      | none => rw [hv] at h; cases h
      | some X =>
        rw [hv] at h
        obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp h
        unfold qP qE; rw [hv]; simp only
        rw [emb_get hE]; simp only
        rw [Retract.pt_et hA, j.proj_emb hv]; rfl)

/-- **The pull is monotone**, with no premise. -/
theorem pull_mono (j : PIso Attr W) {lb lb' : Retract W} (h : lb.Le lb') :
    (pull j lb).Le (pull j lb') := by
  have hA : ∀ v, qA j lb v = true → qA j lb' v = true ∧ qE j lb' v = qE j lb v := fun v hv => by
    unfold qA at hv
    cases hp : j.proj v with
    | none => rw [hp] at hv; cases hv
    | some X =>
      rw [hp] at hv
      obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp hv
      unfold qA qE; rw [hp]; simp only
      rw [h.e X hA, h.A X hA]; simp [hE]
  have hB : ∀ a, qB j lb a = true → qB j lb' a = true ∧ qP j lb' a = qP j lb a := fun a ha => by
    unfold qB at ha
    cases hp : j.proj a with
    | none => rw [hp] at ha; cases ha
    | some Y =>
      rw [hp] at ha
      simp only [Bool.and_eq_true] at ha
      obtain ⟨⟨hB, hP⟩, hEP⟩ := ha
      unfold qB qP; rw [hp]; simp only
      rw [h.p Y hB, h.B Y hB, h.e _ (Retract.pt_A hB)]; simp [hP, hEP]
  exact Retract.le_ofTotal (fun v hv => (hA v hv).1) (fun v hv => (hA v hv).2)
    (fun a ha => (hB a ha).1) (fun a ha => (hB a ha).2)

/-- The write of the encoding of the pull. -/
theorem pull_codec_e (j : PIso Attr W) (lb : Retract W) (x : Attr) :
    ((pull j lb).codec (M := Member)).e x = match j.proj x with
      | some X => if lb.A X = true then j.emb (lb.et X) else none
      | none => none := by
  show (if qA j lb x = true then some ((pull j lb).et x) else none) = _
  cases hp : j.proj x with
  | none =>
    have h : qA j lb x = false := by unfold qA; rw [hp]
    rw [h]; rfl
  | some X =>
    dsimp only
    have hq : qA j lb x = (lb.A X && (j.emb (lb.et X)).isSome) := by unfold qA; rw [hp]
    rcases Bool.eq_false_or_eq_true (qA j lb x) with h | h
    · have e : (pull j lb).et x = qE j lb x := Retract.ofTotal_et (A := qA j lb) h
      obtain ⟨hA, hE⟩ := Bool.and_eq_true_iff.mp (hq ▸ h)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hE
      rw [if_pos h, e, if_pos hA]
      unfold qE; rw [hp]; simp only [hw, Option.getD_some]
    · rw [h, if_neg Bool.false_ne_true]
      rcases Bool.eq_false_or_eq_true (lb.A X) with hA | hA
      · rw [if_pos hA]
        rw [hq, hA, Bool.true_and] at h
        cases hw : j.emb (lb.et X) with
        | none => rfl
        | some w => rw [hw] at h; cases h
      · rw [if_neg (by rw [hA]; exact Bool.false_ne_true)]

/-- The read of the encoding of the pull. -/
theorem pull_codec_p (j : PIso Attr W) (lb : Retract W) (a : Attr) :
    ((pull j lb).codec (M := Member)).p a = match j.proj a with
      | some Y => if lb.B Y = true ∧ (j.emb (lb.et (lb.pt Y))).isSome = true then j.emb (lb.pt Y)
          else none
      | none => none := by
  show (if qB j lb a = true then some ((pull j lb).pt a) else none) = _
  cases hp : j.proj a with
  | none =>
    have h : qB j lb a = false := by unfold qB; rw [hp]
    rw [h]; rfl
  | some Y =>
    dsimp only
    have hq : qB j lb a = (lb.B Y && (j.emb (lb.pt Y)).isSome &&
        (j.emb (lb.et (lb.pt Y))).isSome) := by unfold qB; rw [hp]
    rcases Bool.eq_false_or_eq_true (qB j lb a) with h | h
    · have e : (pull j lb).pt a = qP j lb a := Retract.ofTotal_pt (B := qB j lb) h
      rw [hq] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hB, hP⟩, hEP⟩ := h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hP
      rw [if_pos (by rw [hq]; simp [hB, hP, hEP]), e, if_pos ⟨hB, hEP⟩]
      unfold qP; rw [hp]; simp only [hw, Option.getD_some]
    · rw [h, if_neg Bool.false_ne_true]
      rw [hq] at h
      rcases Bool.eq_false_or_eq_true (lb.B Y) with hB | hB
      · rcases Bool.eq_false_or_eq_true (j.emb (lb.et (lb.pt Y))).isSome with hE | hE
        · rw [if_pos ⟨hB, hE⟩]
          rw [hB, hE, Bool.true_and, Bool.and_true] at h
          cases hw : j.emb (lb.pt Y) with
          | none => rfl
          | some w => rw [hw] at h; cases h
        · rw [if_neg (fun hc => by rw [hE] at hc; exact Bool.false_ne_true hc.2)]
      · rw [if_neg (fun hc => by rw [hB] at hc; exact Bool.false_ne_true hc.1)]

end Pull

end setRetract

open setRetract

/-- **The set**: the lift to finite sets, read through the set constructor. -/
def setRetract (r : Retract Attr) : Retract Attr := pull setIso (lift r)

/-- **The set is monotone**, with no premise. -/
theorem setRetract_mono {r r' : Retract Attr} (h : r.Le r') : (setRetract r).Le (setRetract r') :=
  pull_mono setIso (lift_le h)

/-! ## The square to `setCodec` -/

namespace setRetract

/-- The image of a total map is a set image. -/
theorem setImage_total {α : Type} (inj : α → Attr) (S : Finset α) :
    setImage (fun x => some (inj x)) S = some (S.image inj) :=
  setImage_eq (fun _ _ => rfl) (fun y => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, he⟩; exact ⟨x, hx, Option.some.inj he⟩)

/-- The image of a map cut to a domain that holds the set. -/
theorem setImage_dom {X : Finset Attr} {D : Attr → Bool} {g : Attr → Attr}
    (h : ∀ v ∈ X, D v = true) :
    setImage (fun v => if D v = true then some (g v) else none) X = some (X.image g) :=
  setImage_eq (fun v hv => by rw [if_pos (h v hv)]; rfl) (fun y => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, by rw [if_pos (h v hv)]⟩
    · rintro ⟨v, hv, he⟩; rw [if_pos (h v hv)] at he; exact ⟨v, hv, Option.some.inj he⟩)

/-- The nonempty image of the tree is the embedding of one kind. -/
theorem ne_emb {α β : Type} [DecidableEq β] {F : α → Option β} {S : NEFinset α}
    {out : Attr → Option β} {wrap : NEFinset β → Attr} {Z : Finset Attr}
    (h : setImage F S.1 = setImage out Z) : (neSetImage F S).map wrap = embK out wrap Z := by
  unfold embK
  cases hZ : setImage out Z with
  | none =>
    have h0 : setImage F S.1 = none := h.trans hZ
    unfold neSetImage
    split
    · next T hT => rw [hT] at h0; cases h0
    · rfl
  | some T =>
    have h1 : setImage F S.1 = some T := h.trans hZ
    have hne := setImage_nonempty h1 S.2
    rw [(neSetImage_eq_setImage (T := ⟨T, hne⟩)).mpr h1]
    show some (wrap ⟨T, hne⟩) = (neOf T).map wrap
    rw [neOf_of hne]
    rfl

/-- The form of one orientation of the set: the image where each element is in the domain,
    embedded. -/
def setF (D : Attr → Bool) (g : Attr → Attr) (X : Finset Attr) : Option Attr :=
  if ∀ v ∈ X, D v = true then embS (X.image g) else none

/-- An element outside a domain, from the failure of the domain on a set. -/
theorem exists_not_of {X : Finset Attr} {D : Attr → Bool} (h : ¬ ∀ v ∈ X, D v = true) :
    ∃ v ∈ X, D v = false :=
  Decidable.byContradiction fun hne => h fun v hv =>
    (Bool.eq_false_or_eq_true (D v)).elim id fun hf => absurd ⟨v, hv, hf⟩ hne

/-- **One kind of the set former of the tree is one kind of the embedding.** -/
theorem kind_link {α β : Type} [DecidableEq β] (c : Codec) (o : Orient)
    (D : Attr → Bool) (g : Attr → Attr)
    (hF : ∀ v, c.f o v = if D v = true then some (g v) else none)
    (inj : α → Attr) (S : NEFinset α) (out : Attr → Option β) (wrap : NEFinset β → Attr) :
    (neSetImage (fun x => (c.f o (inj x)).bind out) S).map wrap =
      if ∀ v ∈ S.1.image inj, D v = true then embK out wrap ((S.1.image inj).image g)
      else none := by
  split
  · next hD =>
    apply ne_emb
    rw [setImage_bind (setImage_dom hD), setImage_bind (setImage_total inj S.1)]
    exact setImage_congr fun x _ => by rw [hF]; rfl
  · next hD =>
    obtain ⟨v, hv, hDv⟩ := exists_not_of hD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have h0 : setImage (fun x => (c.f o (inj x)).bind out) S.1 = none :=
      setImage_none_of hx (by rw [hF, if_neg (by rw [hDv]; exact Bool.false_ne_true)]; rfl)
    unfold neSetImage
    split
    · next T hT => rw [hT] at h0; cases h0
    · rfl

/-- The set former of the tree is the first kind that answers. -/
theorem setAt_or (o : Orient) (c : Codec) {α : Type} (inj : α → Attr) (S : NEFinset α) :
    setAt o c inj S =
      (setAtK o c inj S .string).or ((setAtK o c inj S .number).or (setAtK o c inj S .binary)) := by
  unfold setAt
  cases setAtK o c inj S .string <;> cases setAtK o c inj S .number <;> rfl

/-- **The set former of the tree, in the form of one orientation**, where the element map is a
    total map cut to a domain. -/
theorem tree_set (c : Codec) (o : Orient) (D : Attr → Bool) (g : Attr → Attr)
    (hF : ∀ v, c.f o v = if D v = true then some (g v) else none) (x : Attr) :
    (setCodec c).f o x = match projS x with
      | some X => setF D g X
      | none => none := by
  cases x with
  | ss S =>
    show setAt o c Attr.s S = _
    rw [setAt_or]; unfold setAtK
    rw [kind_link c o D g hF, kind_link c o D g hF, kind_link c o D g hF]
    show _ = match setImage (fun x => some (Attr.s x)) S.1 with | some X => _ | none => none
    rw [setImage_total]; simp only; unfold setF
    split <;> rfl
  | ns S =>
    show setAt o c Attr.n S = _
    rw [setAt_or]; unfold setAtK
    rw [kind_link c o D g hF, kind_link c o D g hF, kind_link c o D g hF]
    show _ = match setImage (fun x => some (Attr.n x)) S.1 with | some X => _ | none => none
    rw [setImage_total]; simp only; unfold setF
    split <;> rfl
  | bs S =>
    show setAt o c Attr.b S = _
    rw [setAt_or]; unfold setAtK
    rw [kind_link c o D g hF, kind_link c o D g hF, kind_link c o D g hF]
    show _ = match setImage (fun x => some (Attr.b x)) S.1 with | some X => _ | none => none
    rw [setImage_total]; simp only; unfold setF
    split <;> rfl
  | _ => rfl

/-- **The write of the set**, in the form of one orientation. -/
theorem frame_e (r : Retract Attr) (x : Attr) :
    ((setRetract r).codec (M := Member)).e x = match projS x with
      | some X => setF r.A r.et X
      | none => none := by
  rw [setRetract, pull_codec_e, show setIso.proj = projS from rfl, show setIso.emb = embS from rfl]
  cases projS x with
  | none => rfl
  | some X =>
    show (if decide (∀ v ∈ X, r.A v = true) = true then embS ((lift r).et X) else none) =
      setF r.A r.et X
    unfold setF
    rcases Decidable.em (∀ v ∈ X, r.A v = true) with hA | hA
    · rw [if_pos (decide_eq_true hA), if_pos hA, lift_et hA]
    · rw [if_neg (fun hd => hA (of_decide_eq_true hd)), if_neg hA]

/-- **The read of the set**, in the form of one orientation: the form of the tree with the cut. -/
theorem frame_p (r : Retract Attr) (x : Attr) :
    ((setRetract r).codec (M := Member)).p x = match projS x with
      | some Y => if (embS ((Y.image r.pt).image r.et)).isSome = true then setF r.B r.pt Y
          else none
      | none => none := by
  rw [setRetract, pull_codec_p, show setIso.proj = projS from rfl, show setIso.emb = embS from rfl]
  cases projS x with
  | none => rfl
  | some Y =>
    show (if decide (∀ v ∈ Y, r.B v = true) = true ∧
        (embS ((lift r).et ((lift r).pt Y))).isSome = true then embS ((lift r).pt Y) else none) =
      if (embS ((Y.image r.pt).image r.et)).isSome = true then setF r.B r.pt Y else none
    rcases Decidable.em (∀ v ∈ Y, r.B v = true) with hB | hB
    · have hA : ∀ v ∈ Y.image r.pt, r.A v = true := fun v hv => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; exact Retract.pt_A (hB y hy)
      rw [lift_pt hB, lift_et hA]
      rcases Bool.eq_false_or_eq_true (embS ((Y.image r.pt).image r.et)).isSome with hE | hE
      · rw [if_pos ⟨decide_eq_true hB, hE⟩, if_pos hE]
        unfold setF; rw [if_pos hB]
      · rw [if_neg (fun hc => by rw [hE] at hc; exact Bool.false_ne_true hc.2), hE]; rfl
    · have hn : setF r.B r.pt Y = none := by unfold setF; rw [if_neg hB]
      rw [if_neg (fun hc => hB (of_decide_eq_true hc.1)), hn]; split <;> rfl

end setRetract

/-- **The write square of the set**: `setCodec`, with no premise. -/
theorem setRetract_square_e (r : Retract Attr) (x : Attr) :
    ((setRetract r).codec (M := Member)).e x = (setCodec r.codec).e x := by
  exact (frame_e r x).trans (tree_set r.codec Orient.host r.A r.et (fun _ => rfl) x).symm

namespace setRetract

/-- **The read condition of the set**: where a stored set is read, the write of the read elements
    embeds. -/
def ReadCut (r : Retract Attr) : Prop :=
  ∀ x Y, projS x = some Y → (∀ v ∈ Y, r.B v = true) → (embS (Y.image r.pt)).isSome = true →
    (embS ((Y.image r.pt).image r.et)).isSome = true

end setRetract

/-- **The read square of the set holds exactly under the read condition.** -/
theorem setRetract_square_p_iff (r : Retract Attr) :
    (∀ x, ((setRetract r).codec (M := Member)).p x = (setCodec r.codec).p x) ↔ ReadCut r := by
  have tree_p := tree_set r.codec Orient.dual r.B r.pt (fun _ => rfl)
  constructor
  · intro h x Y hx hB hP
    have e := (frame_p r x).symm.trans ((h x).trans (tree_p x))
    rw [hx] at e
    simp only at e
    rcases Bool.eq_false_or_eq_true (embS ((Y.image r.pt).image r.et)).isSome with hc | hc
    · exact hc
    · rw [hc] at e
      simp only [Bool.false_eq_true, if_false] at e
      unfold setF at e; rw [if_pos hB] at e
      rw [← e] at hP; cases hP
  · intro h x
    refine (frame_p r x).trans (Eq.trans ?_ (tree_p x).symm)
    cases hx : projS x with
    | none => rfl
    | some Y =>
      simp only
      rcases Decidable.em (∀ v ∈ Y, r.B v = true) with hB | hB
      · rcases Bool.eq_false_or_eq_true (embS (Y.image r.pt)).isSome with hP | hP
        · rw [if_pos (h x Y hx hB hP)]
        · have : setF r.B r.pt Y = none := by
            unfold setF; rw [if_pos hB]
            cases hw : embS (Y.image r.pt) with
            | none => rfl
            | some w => rw [hw] at hP; cases hP
          rw [this]; split <;> rfl
      · have : setF r.B r.pt Y = none := by unfold setF; rw [if_neg hB]
        rw [this]; split <;> rfl

namespace setRetract

/-- A set of attributes that `out` reads in full embeds where it is nonempty. -/
theorem embK_isSome {α : Type} [DecidableEq α] {out : Attr → Option α} {wrap : NEFinset α → Attr}
    {Z : Finset Attr} (h : ∀ z ∈ Z, (out z).isSome = true) (hne : Z.Nonempty) :
    (embK out wrap Z).isSome = true := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (setImage_isSome_of h)
  unfold embK; rw [hT]
  show ((neOf T).map wrap).isSome = true
  rw [neOf_of (setImage_nonempty hT hne)]
  rfl

/-- A nonempty set of attributes of one member that a set holds embeds. -/
theorem embS_of_member {Z : Finset Attr} {m : Member} (hne : Z.Nonempty)
    (hm : ∀ z ∈ Z, z.member = m) (hs : (setMember m).isSome = true) : (embS Z).isSome = true := by
  unfold embS
  cases m with
  | S =>
    have := embK_isSome (out := strOf) (wrap := Attr.ss) (fun z hz => by
      have := hm z hz; cases z <;> first | rfl | cases this) hne
    cases h1 : embK strOf Attr.ss Z
    · rw [h1] at this; cases this
    · rfl
  | N =>
    have := embK_isSome (out := numOf) (wrap := Attr.ns) (fun z hz => by
      have := hm z hz; cases z <;> first | rfl | cases this) hne
    cases embK strOf Attr.ss Z
    · cases h2 : embK numOf Attr.ns Z
      · rw [h2] at this; cases this
      · rfl
    · rfl
  | B =>
    have := embK_isSome (out := bytOf) (wrap := Attr.bs) (fun z hz => by
      have := hm z hz; cases z <;> first | rfl | cases this) hne
    cases embK strOf Attr.ss Z
    · cases embK numOf Attr.ns Z
      · exact this
      · rfl
    · rfl
  | _ => cases hs

/-- A stored set is nonempty, and its elements have one member that a set holds. -/
theorem projS_member {x : Attr} {Y : Finset Attr} (h : projS x = some Y) :
    Y.Nonempty ∧ ∃ m, (setMember m).isSome = true ∧ ∀ y ∈ Y, y.member = m := by
  cases x with
  | ss S =>
    refine ⟨setImage_nonempty h S.2, .S, rfl, fun y hy => ?_⟩
    obtain ⟨x, -, hx⟩ := (mem_setImage h y).mp hy; cases hx; rfl
  | ns S =>
    refine ⟨setImage_nonempty h S.2, .N, rfl, fun y hy => ?_⟩
    obtain ⟨x, -, hx⟩ := (mem_setImage h y).mp hy; cases hx; rfl
  | bs S =>
    refine ⟨setImage_nonempty h S.2, .B, rfl, fun y hy => ?_⟩
    obtain ⟨x, -, hx⟩ := (mem_setImage h y).mp hy; cases hx; rfl
  | _ => cases h

/-- **The bound of the set**: the retract writes one member that a set holds. It reads no stored
    field. -/
def Bound (r : Retract Attr) : Prop :=
  ∃ m, (∀ v, r.A v = true → (r.et v).member = m) ∧ (setMember m).isSome = true

/-- **The bound gives the read condition.** -/
theorem readCut_of_bound (r : Retract Attr) (h : Bound r) : ReadCut r := by
  obtain ⟨m, hW, hs⟩ := h
  intro x Y hx hB _
  have hne := (projS_member hx).1
  obtain ⟨y0, hy0⟩ := hne
  refine embS_of_member (m := m)
    ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩⟩ (fun z hz => ?_) hs
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  exact hW _ (Retract.pt_A (hB y hy))

/-- **The migration obligation of the tree gives the read condition**: the migration of the
    element keeps each member. It reads no stored field and no bound. -/
theorem readCut_of_migKeeps (r : Retract Attr)
    (h : ∀ m, MigKeeps (r.codec (M := Member)) (Attr.member · = m)) : ReadCut r := by
  intro x Y hx hB _
  obtain ⟨hne, m, hs, hm⟩ := projS_member hx
  obtain ⟨y0, hy0⟩ := hne
  refine embS_of_member (m := m)
    ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩⟩ (fun z hz => ?_) hs
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  have hmig : (r.codec (M := Member)).mig y = some (r.et (r.pt y)) := by
    unfold Codec.mig
    rw [show (r.codec (M := Member)).p y = some (r.pt y) from Retract.codec_p.mpr ⟨hB y hy, rfl⟩]
    exact Retract.codec_e.mpr ⟨Retract.pt_A (hB y hy), rfl⟩
  exact h m (hm y hy) hmig

end setRetract

/-- **The square of the set under the bound**: `setCodec`, at each orientation. -/
theorem setRetract_square (r : Retract Attr) (h : setRetract.Bound r) :
    ((setRetract r).codec (M := Member)).f = (setCodec r.codec).f := by
  funext o x
  cases o using Orient.both
  · exact setRetract_square_e r x
  · exact (setRetract_square_p_iff r).mpr (readCut_of_bound r h) x

end Calculus
