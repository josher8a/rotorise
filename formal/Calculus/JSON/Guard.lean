import Calculus.Lang.ScopeGuard
import Calculus.JSON.Laws

/-!
# The condition language of JSON

Two atoms. `type ms` holds where the kind of a value is one of `ms`: the `type` keyword of JSON
Schema, which takes one kind or a list of kinds. `exists` holds on each value, so a condition
`⟨π, .exists⟩` holds where the path `π` exists. The grounds of JSON are kinds, so one `type` atom
prints a union of grounds, and JSON needs no literal atom. A predicate of JSON is any function, so
the printer prints no stored predicate.
-/

namespace Calculus.JSON

open Alg Alg.Scoped

/-- A test that a JSON condition evaluates on one value. -/
inductive JTest where
  /-- The value exists. -/
  | «exists»
  /-- The kind of the value is one of the kinds. -/
  | type (ms : List JMember)
  deriving DecidableEq

/-- The evaluation of a test on one value. -/
def JTest.eval : JTest → Json → Bool
  | .exists, _ => true
  | .type ms, v => ms.contains v.member

/-- **The bits of a test on the values of a member** (`none`: any value). -/
def JTest.onMember : Option JMember → JTest → Bool × Bool
  | _, .exists => (true, false)
  | some m, .type ms => (ms.contains m, !ms.contains m)
  | none, .type _ => (true, true)

/-- The bits of a test on the values of a member are sound. -/
theorem JTest.onMember_sound (om : Option JMember) (t : JTest) (v : Json)
    (hm : ∀ m, om = some m → v.member = m) : OK (JTest.onMember om t) (t.eval v) := by
  match om, t with
  | _, .exists => exact ⟨fun h => (nomatch h), fun _ => rfl⟩
  | some m, .type ms =>
    simp only [JTest.onMember, JTest.eval, hm m rfl]
    exact ⟨id, fun h => by simpa using h⟩
  | none, .type _ => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- The acceptance of a ground at the dual orientation is the kind test. -/
theorem ground_p (g : JGround) (v : Json) :
    ((Mean.ground (B := jsonSig) g).p v).isSome = decide (v.member = g.member) :=
  ground_f .dual g v

/-- **The printer of JSON**: a ground and a union of grounds print one `type` test, presence prints
    `exists`, and the map former prints the kind `obj`. The bits of a test read the kind of the
    value. -/
instance jsonPrinter : Printer jsonSyn JTest where
  eval := JTest.eval
  ground g := some [.type [g.member]]
  ground_exact g as h := by
    cases h
    refine ⟨by simp, fun v => ?_⟩
    rw [ground_p]; simp [JTest.eval]
  union gs := some [.type (gs.map JGround.member)]
  union_exact gs as h := by
    cases h
    refine ⟨by simp, fun v => ?_⟩
    simp only [ground_p, List.all_cons, List.all_nil, Bool.and_true, JTest.eval]
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.map_cons, List.contains_cons, List.any_cons, ih]
      cases hv : (Json.member v == g.member) <;> simp_all
  present := some .exists
  present_exact a h v := by cases h; rfl
  map := some [.type [.obj]]
  map_exact as h := by
    cases h
    refine ⟨by simp, jsonMap, rfl, fun v => ?_⟩
    cases v <;> rfl
  pred _ := none
  pred_exact _ _ h := nomatch h
  onGround g t := JTest.onMember (some g.member) t
  onGround_sound g t v h :=
    JTest.onMember_sound _ t v fun _ hm => by
      cases hm; rw [ground_p] at h; exact of_decide_eq_true h
  onMember := JTest.onMember
  onMember_sound := JTest.onMember_sound

end Calculus.JSON
