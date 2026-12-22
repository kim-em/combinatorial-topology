import Diagram.Tactic.Internal

/-! Invertible generators in `diagram_signature` (decision 13): the prefix form
`invertible cell α : f => g` and the separate line `invertible α`, and their rejections. -/

open Diagram.Core Diagram.Internal

namespace K1InvertibleTest

/-- The prefix form. -/
diagram_signature WalkP where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

/-- The separate line, after an ordinary declaration. -/
diagram_signature WalkL where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible alpha

/-- Directed: no flag. -/
diagram_signature WalkD where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

/-- Several names, both forms, mixed with directed cells. -/
diagram_signature Mixed where
  object A
  arrow f : A -> A
  invertible cell u v : f => f
  cell m : f f => f
  cell w : f => f
  invertible m w

/-- The flag is copied from the declaration into the presentation and the signature. -/
example : WalkP.pres.gens.map (·.invertible) = [false, false, false, false, true] := rfl
example : WalkP.sig.gens.map (·.invertible) = [false, false, false, false, true] := rfl
example : WalkL.sig.gens.map (·.invertible) = [false, false, false, false, true] := rfl
example : WalkD.sig.gens.map (·.invertible) = [false, false, false, false, false] := rfl
example : Mixed.sig.gens.map (·.invertible) = [false, false, true, true, true, true] := rfl

/-- Both forms give the same presentation, signature and cones. -/
example : WalkP.sig = WalkL.sig := rfl
example : WalkP.cones = WalkL.cones := rfl

/-- The flag changes nothing else: ports and cones are those of the directed signature, and the
label table only gains the rows of cancellation steps (`cancelRows`). -/
example : WalkP.sig.gens.map (·.ports) = WalkD.sig.gens.map (·.ports) := rfl
example : WalkP.sig.rules.take WalkD.sig.rules.length = WalkD.sig.rules := rfl
example : WalkP.sig.rules.drop WalkD.sig.rules.length =
    (WalkP.sig.gens.getD 4 { gen := ⟨0, 0⟩ }).ports.map (fun (l, _) =>
      (⟨some l, ⟨4, 2⟩, none, ⟨4, 2⟩, some l⟩ : LabelRule)) ++ [⟨none, ⟨4, 2⟩, none, ⟨4, 2⟩, none⟩] := rfl
example : WalkP.cones = WalkD.cones := rfl

/-- An invertible cell is used like any other. -/
example : Cell WalkL 2 WalkL.f WalkL.g := by
  diagram internal using WalkL
    start WalkL.f
    attach alpha at target
    finish WalkL.g

/-! ## Rejections -/

/-- error: diagram [select/no-match]: `invertible beta`: no generator `beta` is declared above -/
#guard_msgs in
diagram_signature BadUndeclared where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible beta

/-- error: diagram [select/no-match]: `invertible alpha`: no generator `alpha` is declared above -/
#guard_msgs in
diagram_signature BadBefore where
  object A B
  arrow f g : A -> B
  invertible alpha
  cell alpha : f => g

/-- error: diagram [decode/duplicate-name]: `alpha` is already declared invertible -/
#guard_msgs in
diagram_signature BadTwice where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible alpha
  invertible alpha

/-- error: diagram [decode/duplicate-name]: `alpha` is already declared invertible -/
#guard_msgs in
diagram_signature BadPrefixTwice where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g
  invertible alpha

/-- error: diagram [decode/duplicate-name]: `alpha` is already declared invertible -/
#guard_msgs in
diagram_signature BadSameLine where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible alpha alpha

/-- error: diagram [type/dimension]: `A` is an object; only cells can be invertible -/
#guard_msgs in
diagram_signature BadObject where
  object A
  invertible A

/-- error: diagram [type/dimension]: `r` is a relation; only cells can be invertible -/
#guard_msgs in
diagram_signature BadRelation where
  object A
  arrow f : A -> A
  cell m : f f => f
  relation r : m = m
  invertible r

/-- error: diagram [unsupported/invertible]: `f` has dimension 1; invertible generators of dimension below 2 are not supported yet -/
#guard_msgs in
diagram_signature BadArrow where
  object A B
  arrow f : A -> B
  invertible f

/-- error: diagram [unsupported/invertible]: `h` has dimension 1; invertible generators of dimension below 2 are not supported yet -/
#guard_msgs in
diagram_signature BadOneCell where
  object A B
  invertible cell h : A => B

-- a duplicate name is still a duplicate with the prefix form
/-- error: diagram [decode/duplicate-name]: `alpha` is declared twice -/
#guard_msgs in
diagram_signature BadDup where
  object A B
  arrow f g : A -> B
  cell alpha : f => g
  invertible cell alpha : f => g

end K1InvertibleTest
