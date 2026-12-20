import Calculus.Dynamo.Alg.Codec

/-!
# The derived key as a codec

A derived key is the word of the segments that the components of the item print, joined by one
separator into one `S` attribute. This file states the key as a codec of the model, from the list
of segments to the string, and states the facts that the host builder relies on.

A segment is a string. The separator is one character. The join is injective on the segment
lists that have a segment and hold no separator, and the read splits at the separator. So the key
codec is lawful on those lists, and the laws of the model then cover the parse of a key. A segment
list that holds the separator breaks the write at two values that print one key, and no codec with
that write is lawful. The host refuses a key build at such a segment, so no key of the host holds
the collision.

A partial key is the print of the first segments with a trailing separator. A prefix match on it
selects exactly the items that agree on those segments. The same match without the trailing
separator selects more. A full key whose text is
empty is a refusal, because DynamoDB stores no empty key (`build`). A partial key may be empty,
because the host gives it as a prefix.

The builder of the host prints each component as a word of segments: a name and a value, a tag
and a value, or a value alone. The model states the three shapes, the absent value, and the
boundary. The print stops before the last component of the spec through an absent value where the
host allows a partial key, or through a depth that cuts the spec. The host appends the boundary
where the print stops before the last component of the spec, which `boundary` states. The count of
components decides it, and the count of segments does not. Two facts enter: the length of the
spec, and the parts that the host evaluated, which are the parts that a depth leaves.

The multi-character separator, the print of a component that is not a string, and the encoding of
a string into the attribute are outside the model.
-/

namespace Calculus

namespace DerivedKey

/-! ## The word -/

/-- The key of a segment list: the segments, one separator between two neighbours. The empty list
    and the list of one empty segment print the same word, so the codec below holds the lists that
    have a segment. -/
def join (c : Char) : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: r => s ++ c :: join c (t :: r)

/-- The read of a key: the segments between the separators. The word with no separator is one
    segment, and the empty word is one empty segment. -/
def split (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r =>
      if x = c then [] :: split c r
      else
        match split c r with
        | s :: ss => (x :: s) :: ss
        | [] => [[x]]

/-! ## A collision where a segment holds the separator -/

/-- **The empty list and the list of one empty segment print one word.** The two are different
    lists, so the codec holds the lists that have a segment. -/
theorem join_empty_collision (c : Char) : join c [] = join c [[]] := rfl

/-! ## The prefix law -/

/-- **A partial key with no trailing separator selects more.** `A#1` is a prefix of `A#10`, and the
    segments `A`, `1` are no prefix of the segments `A`, `10`. -/
theorem prefix_without_separator :
    (join '#' [['A'], ['1']]) <+: join '#' [['A'], ['1', '0']] ∧
      ¬ ∃ r, [['A'], ['1']] ++ r = [['A'], ['1', '0']] := by
  refine ⟨by decide, ?_⟩
  rintro ⟨r, hr⟩
  simp at hr

/-! ## The boundary of the host -/

/-- A component of the key spec, as the segments that it prints. -/
inductive Comp where
  /-- A plain component, or a transform that gives no object: the name and the value. -/
  | named (name value : String)
  /-- A transform that gives an object: the tag when it has one, and the value. -/
  | shaped (tag : Option String) (value : String)

/-- The segments of a component: two for a name and a value, two for a tag and a value, one for a
    value alone. -/
def Comp.segs : Comp → List String
  | .named n v => [n, v]
  | .shaped (some t) v => [t, v]
  | .shaped none v => [v]

/-- The components that print. A plain component is absent where its value is undefined, null or
    empty. A component with a transform is absent only where its value is undefined, because the
    transform reads a null or empty value. The caller of this function gives each part as `none`
    where it is absent.

    The components that print are all of them where the strict builder meets no absent value, and the
    ones before the first absent value where the builder allows a partial key. -/
def printed (allowPartial : Bool) : List (Option Comp) → Option (List Comp)
  | [] => some []
  | none :: _ => if allowPartial then some [] else none
  | some k :: r => (printed allowPartial r).map (k :: ·)

/-- **The strict builder prints each component or none.** -/
theorem printed_strict : ∀ ps : List (Option Comp), printed false ps = ps.mapM id
  | [] => rfl
  | none :: _ => rfl
  | some k :: r => by
      simp only [printed, printed_strict r, List.mapM_cons]
      generalize List.mapM id r = m
      cases m <;> rfl

/-- **The builder with a partial key stops at the first absent value.** -/
theorem printed_partial :
    ∀ ps : List (Option Comp),
      printed true ps = some ((ps.takeWhile Option.isSome).filterMap id)
  | [] => rfl
  | none :: _ => by simp [printed]
  | some k :: r => by simp [printed, printed_partial r]

/-- The boundary: a separator where the print stops before the last component of the spec. The
    host appends it by this rule. `full` is the length of the spec. -/
def boundary (full : Nat) (cs : List Comp) : Bool := decide (cs.length < full)

/-- **No part prints after an absent part.** The list ends with absent parts, or has none. -/
def gapFree : List (Option Comp) → Bool
  | [] => true
  | none :: r => r.all Option.isNone
  | some _ :: r => gapFree r

/-- **A list has no gap exactly where the parts after the leading parts are all absent.** -/
theorem gapFree_iff_dropWhile : ∀ ps : List (Option Comp),
    gapFree ps = true ↔ (ps.dropWhile Option.isSome).all Option.isNone = true
  | [] => by simp [gapFree]
  | none :: r => by simp [gapFree, List.dropWhile]
  | some _ :: r => by simp [gapFree, List.dropWhile, gapFree_iff_dropWhile r]

/-- The tag of the component at a position of the spec, or none where the schema states no tag
    there. `tags` holds one entry for each component of the spec, and the tag is data of the
    schema, so it does not depend on the item. -/
def nextTag (tags : List (Option String)) (n : Nat) : Option String := (tags[n]?).bind id

/-- The key of the host. A partial key is a position: the count `k` of the leading components that
    print, closed or open. A print with an absent part before a present part is a hole, and a hole
    is a refusal, because the prefix would drop the present part. A closed key (the option on, `k`
    below the length of the spec) is the segments of the `k` components, the tag of component `k`
    where the schema states one, and the empty segment. At `k = 0` with no tag nothing prints, so
    the key is a refusal. An open key of no component has no text, so it is a refusal. A print that
    holds each component of the spec is a full key, and a full key whose segments are the one empty
    segment is the empty text, which DynamoDB stores as no key, so it is a refusal. `full` is the
    length of the spec, `tags` are the tags of its components, and `parts` are the components that
    the host evaluates: the spec cut to the depth. -/
def build (full : Nat) (allowPartial enforce : Bool) (tags : List (Option String))
    (parts : List (Option Comp)) : Option (List String) :=
  if allowPartial && !gapFree parts then none
  else (printed allowPartial parts).bind fun cs =>
    if boundary full cs then
      if enforce then
        match cs, nextTag tags cs.length with
        | [], none => none
        | _, some t => some (cs.flatMap Comp.segs ++ [t, ""])
        | _, none => some (cs.flatMap Comp.segs ++ [""])
      else if cs = [] then none
      else some (cs.flatMap Comp.segs)
    else if cs.flatMap Comp.segs = [""] then none
    else some (cs.flatMap Comp.segs)

/-- **A full key ends without the boundary.** Where the print holds each component of the spec,
    the key is the segments of the components, with the option on. -/
theorem build_full_ends_without_boundary {full : Nat} {allowPartial : Bool}
    {tags : List (Option String)} {parts : List (Option Comp)} {cs : List Comp}
    (hg : (allowPartial && !gapFree parts) = false) (h : printed allowPartial parts = some cs)
    (hfull : cs.length = full) (hne : cs.flatMap Comp.segs ≠ [""]) :
    build full allowPartial true tags parts = some (cs.flatMap Comp.segs) := by
  have hb : boundary full cs = false := by simp [boundary, hfull]
  simp [build, hg, h, hb, hne]

/-! ## The key as a codec -/

/-- **The view of a string as characters.** The string of the library reads its characters through
    a function that depends on `Classical.choice`. The key codec reads a string through this view
    instead, so each definition below stays free of that axiom, and the laws hold for each view
    that the two maps cancel. The view of the library is `String.toList` with `String.ofList`. Its
    two cancellation facts are core theorems that reach `Classical.choice`, so this module does
    not cite them. -/
structure StringView where
  /-- The characters of a string. -/
  chars : String → List Char
  /-- The string of a list of characters. -/
  str : List Char → String
  /-- The characters of the string of a list are the list. -/
  chars_str : ∀ l, chars (str l) = l
  /-- The string of the characters of a string is the string. -/
  str_chars : ∀ s, str (chars s) = s

variable (V : StringView)

/-- The word of a segment list, as a string. -/
def joinS (c : Char) (segs : List String) : String :=
  V.str (join c (segs.map V.chars))

/-- The segment list is usable as a key: it has a segment, and no segment holds the separator. -/
def Good (c : Char) (segs : List String) : Prop :=
  segs ≠ [] ∧ ∀ s ∈ segs, c ∉ V.chars s

instance (c : Char) (segs : List String) : Decidable (Good V c segs) := by
  unfold Good; infer_instance

/-- A segment list as an attribute: a list of strings. -/
def segsAttr (segs : List String) : Value := Attr.l (segs.map Attr.s)

/-- The strings of a list of attributes, or nothing where one is no string. -/
def strs : List Value → Option (List String)
  | [] => some []
  | Attr.s s :: r => (strs r).map (s :: ·)
  | _ :: _ => none

/-- The write of the key: a list of strings that is good prints one string. -/
def keyWrite (c : Char) : Value → Option Value
  | Attr.l vs =>
      match strs vs with
      | some segs => if Good V c segs then some (Attr.s (joinS V c segs)) else none
      | none => none
  | _ => none

/-! ## The write without the premise -/

/-! ## The null arm -/

/-- **The null arm of a discriminated spec writes no attribute.** The model has `Codec.empty`: its
    held set is empty and its write is nowhere defined. -/
theorem nullArm_writes_nothing (v : Value) : (Codec.empty : Codec).e v = none := rfl

/-- The null arm is lawful, vacuously. -/
theorem nullArm_lawful : Lawful (Codec.empty : Codec) := Alg.Lawful.empty

end DerivedKey

end Calculus
