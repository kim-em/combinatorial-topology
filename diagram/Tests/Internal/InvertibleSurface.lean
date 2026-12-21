import Diagram.Tactic.Internal
import Diagram.Widget

/-! # Invertible generators in the tactic and the editor (decision 13)

For an invertible `α`, `attach α⁻¹` attaches its inverse (`invD`) and `attach bubble α` its
cancellation bubble `id ⇛ α ; α⁻¹` (`bubble`); the editor offers both.  `contract` cancels
`α ; α⁻¹` back to `id` (the inverse bubble).  For a directed generator
both are refused (`rule/unlicensed`) and not offered. -/

open Lean Diagram.Core Diagram.Internal Diagram.Internal.Moves Diagram.Widget

namespace InvertibleSurfaceTest

diagram_signature WalkI where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

diagram_signature WalkD where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

/-- The inverse. -/
def inv : Cell WalkI 2 WalkI.g WalkI.f := by
  diagram internal using WalkI
    start WalkI.g
    attach alpha⁻¹ at target
    finish WalkI.f

/-- `α ; α⁻¹`. -/
def loop : Cell WalkI 2 WalkI.f WalkI.f := by
  diagram internal using WalkI
    start WalkI.f
    attach alpha at target
    attach alpha⁻¹ at target
    finish WalkI.f

-- the inverse from the tactic is `invD` of the cone
#guard match WalkI.cones.getD 4 none with
  | some ⟨2, c⟩ => (Diagram.Typing.invD WalkI.sig c).toOption == some inv.code
  | _ => false

/-- The bubble `id f ⇛ α ; α⁻¹`. -/
def bub : Cell WalkI 3 (Diag.identity WalkI.f) loop.code := by
  diagram internal using WalkI
    start Diag.identity WalkI.f
    attach bubble alpha at target
    finish loop.code

-- the bubble from the tactic is `bubble` of the cone, and is typed
#guard match WalkI.cones.getD 4 none with
  | some ⟨2, c⟩ => (Diagram.Typing.bubble WalkI.sig c).toOption == some bub.code
  | _ => false
#guard Diagram.Typing.checkLocalP WalkI 3 bub.code
#guard Diagram.Typing.checkLocalP WalkI 2 inv.code

/-- The cancellation `α ; α⁻¹ ⇛ id f`: the contraction cancels (apex `α⁰`) and is smoothed, as
homotopy-rs contracts it; its target is not the zero cone. -/
def cancel : Cell WalkI 3 loop.code (Diag.identity WalkI.f) := by
  diagram internal using WalkI
    start loop.code
    contract at target s0 2
    finish Diag.identity WalkI.f

-- it is typed, and it is the inverse of the bubble
#guard Diagram.Typing.checkLocalP WalkI 3 cancel.code
#guard (Diagram.Typing.invD WalkI.sig bub.code).toOption == some cancel.code

/-! ## Refused for a directed generator -/

/-- error: diagram [rule/unlicensed]: `alpha⁻¹` needs `alpha` to be declared invertible -/
#guard_msgs in
example : Cell WalkD 2 WalkD.g WalkD.f := by
  diagram internal using WalkD
    start WalkD.g
    attach alpha⁻¹ at target
    finish WalkD.f

/-- error: diagram [rule/unlicensed]: `bubble alpha` needs `alpha` to be declared invertible -/
#guard_msgs in
example : Cell WalkD 3 (Diag.identity WalkD.f) (Diag.identity WalkD.f) := by
  diagram internal using WalkD
    start Diag.identity WalkD.f
    attach bubble alpha at target
    finish Diag.identity WalkD.f

/-! ## Editor offers -/

def ctx (n : Nat) (t : Diag n) : InternalEditCtx :=
  { marker := default, insertAt := default, indent := 4, n, goalTgt := t, closeText? := none,
    closed := false }

def view (P : CheckedPres) (n : Nat) (d : Diag n) : ViewData :=
  { title := "t", sig := P.sig, gens := gensOf P, diag := ⟨n, d⟩, cones := P.cones }

def attachLines (P : CheckedPres) (n : Nat) (d : Diag n) (occ : List Nat) : List String :=
  ((candidatesAt (view P n d) (ctx (n - 1) default) occ).filter
    (·.kind == "attach")).toList.map (·.line)

-- at `g` (both boundaries of an identity): the inverse is offered for the invertible cell only
#guard attachLines WalkI 2 (Diag.identity WalkI.g) [0, 1] ==
  ["attach alpha⁻¹ at target", "attach alpha at source"]
#guard attachLines WalkD 2 (Diag.identity WalkD.g) [0, 1] == ["attach alpha at source"]
-- at `f`
#guard attachLines WalkI 2 (Diag.identity WalkI.f) [0, 1] ==
  ["attach alpha at target", "attach alpha⁻¹ at source"]
-- one dimension up, at the wire of the identity on `f`: the bubble, for the invertible cell only
#guard attachLines WalkI 3 (Diag.identity (Diag.identity WalkI.f)) [0, 0, 1] ==
  ["attach bubble alpha at target"]
#guard attachLines WalkD 3 (Diag.identity (Diag.identity WalkD.f)) [0, 0, 1] == []
-- and every offer checks
#guard (candidatesAt (view WalkI 3 (Diag.identity (Diag.identity WalkI.f)))
  (ctx 2 default) [0, 0, 1]).all (·.ok)

end InvertibleSurfaceTest
