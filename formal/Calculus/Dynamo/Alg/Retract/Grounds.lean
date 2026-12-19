import Calculus.Alg.Retract.Squares
import Calculus.Dynamo.Alg.Prisms

/-!
# The grounds, `opaque` and `never` on retracts at the DynamoDB carrier

* `baseRetract k` is the identity on the attributes of the member of the ground `k`. Its square is
  to `baseCodec k`.
* `literalRetract k x` is the base restricted to the one literal `x`, by `Retract.restrict`. Its
  square is to `literalCodec k x`. The base and the literal are the two rows of the ground codec.
* `idRetract` is the identity on every attribute. Its square is to `idCodec`, the codec of
  `opaque`.
* `Retract.empty` writes and reads nothing. Its square is to `Codec.empty`, the codec of `never`.

Each square is an equation of the maps `f`, with no premise.
-/

namespace Calculus

open Alg

/-- **The base of a ground**: the identity on the attributes of the member of the ground. -/
def baseRetract (k : GroundKind) : Retract Attr :=
  Retract.ofTotal (fun v => decide (v.member = k.member)) (fun v => decide (v.member = k.member))
    id id (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)

/-- **The literal of a ground**: the base restricted to the literal. -/
def literalRetract (k : GroundKind) (x : k.Carrier) : Retract Attr :=
  (baseRetract k).restrict (inL k x)

/-- **The identity on every attribute**, the retract of `opaque`. -/
def idRetract : Retract Attr :=
  Retract.ofTotal (fun _ => true) (fun _ => true) id id (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)

/-- The encoding of a retract of the identity on a domain `D`. -/
theorem codec_f_ofId {D : Attr → Bool} {hE hP inv} (o : Orient) (v : Attr) :
    ((Retract.ofTotal D D id id hE hP inv).codec (M := Member)).f o v =
      if D v = true then some v else none := by
  revert o
  refine Orient.both ?_ ?_
  · show (if D v = true then some ((Retract.ofTotal D D id id hE hP inv).et v) else none) = _
    rcases Bool.eq_false_or_eq_true (D v) with h | h
    · rw [if_pos h, if_pos h, Retract.ofTotal_et (A := D) h]; rfl
    · rw [h]; rfl
  · show (if D v = true then some ((Retract.ofTotal D D id id hE hP inv).pt v) else none) = _
    rcases Bool.eq_false_or_eq_true (D v) with h | h
    · rw [if_pos h, if_pos h, Retract.ofTotal_pt (B := D) h]; rfl
    · rw [h]; rfl

/-- **The square of the base of a ground**: `baseCodec`, with no premise. -/
theorem baseRetract_square (k : GroundKind) :
    ((baseRetract k).codec (M := Member)).f = (baseCodec k).f := by
  funext o v
  rw [baseRetract, codec_f_ofId]
  show _ = if v.member = k.member then some v else none
  rcases Decidable.em (v.member = k.member) with h | h
  · rw [if_pos (decide_eq_true h), if_pos h]
  · rw [if_neg (fun hd => h (of_decide_eq_true hd)), if_neg h]

/-- The restriction of two codecs with one map has one map. -/
theorem restrict_f_congr {c d : Codec} (h : c.f = d.f) (q : Attr → Bool) :
    (c.restrict q).f = (d.restrict q).f := by
  funext o x
  show (if _ then (c.f o x).bind _ else none) = (if _ then (d.f o x).bind _ else none)
  rw [h]

/-- **The square of a literal of a ground**: `literalCodec`, with no premise. -/
theorem literalRetract_square (k : GroundKind) (x : k.Carrier) :
    ((literalRetract k x).codec (M := Member)).f = (literalCodec k x).f := by
  rw [literalRetract, Retract.restrict_square]
  exact restrict_f_congr (baseRetract_square k) (inL k x)

/-- **The square of `opaque`**: `idCodec`, with no premise. -/
theorem idRetract_square : (idRetract.codec (M := Member)).f = (idCodec : Codec).f := by
  funext o v
  rw [idRetract, codec_f_ofId]
  rfl

/-- **The square of `never`**: `Codec.empty`, with no premise. -/
theorem never_square :
    ((Retract.empty : Retract Attr).codec (M := Member)).f = (Codec.empty : Codec).f := by
  funext o v
  revert o
  exact Orient.both rfl rfl

end Calculus
