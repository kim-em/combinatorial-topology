import Diagram.Tactic.Internal

/-! Rejected presentations, with exact messages, and locally finite fragments. -/

open Diagram.Core Diagram.Internal

namespace K1RejectionTest

/-- error: diagram [type/parallel]: the boundaries of `bad` are not parallel: their targets differ -/
#guard_msgs in
diagram_signature Bad1 where
  object A B
  arrow f : A -> B
  cell bad : f => id A

/-- error: diagram [select/no-match]: unknown generator `h` in the source of `bad` -/
#guard_msgs in
diagram_signature Bad2 where
  object A
  arrow f : A -> A
  cell bad : h => f

/-- error: diagram [decode/duplicate-name]: `f` is declared twice -/
#guard_msgs in
diagram_signature Bad3 where
  object A
  arrow f : A -> A
  arrow f : A -> A

/-- error: diagram [type/dimension]: `g` has dimension 2, expected 1 -/
#guard_msgs in
diagram_signature Bad4 where
  object A
  arrow f : A -> A
  arrow g : f -> f

/-- error: diagram [type/parallel]: the source of `bad` does not compose: target of the left operand is not the source of the right -/
#guard_msgs in
diagram_signature Bad5 where
  object A B
  arrow f : A -> B
  cell bad : f f => f

/-- error: diagram [rule/unlicensed]: `r` is a relation and cannot be used in the source of `c` -/
#guard_msgs in
diagram_signature Bad6 where
  object A
  arrow f : A -> A
  cell m : f f => f
  relation r : m = m
  cell c : r => r

/-- error: diagram [decode/duplicate-name]: `sig` is reserved in a diagram_signature -/
#guard_msgs in
diagram_signature Bad7 where
  object sig

/-! ## A good presentation with a relation, and fragments -/

diagram_signature Two where
  object x y
  arrow f : x -> x
  arrow g : y -> y
  cell m : f f => f
  relation idem : m = m

/-- Relations add no generator to the signature: four entries for six declarations. -/
example : Two.sig.gens.length = 5 := by decide
example : Two.pres.gens.length = 6 := by decide

/-- The dependency closure of `m` is `{m, f, x}`; `y` and `g` are not in the fragment. -/
def frag : Signature :=
  (match Two.pres.compile with | .ok c => c | .error _ => ⟨⟨[], []⟩, []⟩).fragment Two.pres [4]

example : frag.gens.map (·.gen.id) = [0, 2, 4] := by decide
/-- `m`'s cone checks over the fragment alone. -/
example : isOk (Two.m.check frag) = true := by decide
/-- …and `g` does not. -/
example : isOk (Two.g.check frag) = false := by decide

end K1RejectionTest
