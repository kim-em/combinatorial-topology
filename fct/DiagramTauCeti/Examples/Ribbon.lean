module

public import Diagram.Tactic.Select
public import DiagramTauCeti.Ribbon

/-!
# Twists and traces with orientation reversed (M4, PLAN §8.1 rigid/pivotal/ribbon tests)

* **A twist with orientation reversed.**  In a ribbon category the twist of the dual strand is
  the twist of the strand, moved around a cap (`twist_cap`) or a cup (`twist_cup`).  Each proof
  uses the ribbon law (`θ_{Xᘁ} = (θ_X)ᘁ`) and then a rotation move, and nothing else.
  In a balanced rigid category that is not ribbon the first step is unavailable, and the
  rotation alone does not close the goal (negative tests).
* **A trace with orientation reversed.**  The trace of the reversed twisted loop
  (`leftTrace θ_{Xᘁ}`) is the right trace of the twist.  It follows from the ribbon move and
  the orientation reversal of traces; the latter is re-proved by rotation moves in
  `Reproofs/PivotalTrace.lean` (`leftTrace_rightAdjointMate`) and registered here as
  `PivotalTrace.leftTrace_mate`.
* The twist slides along a strand by naturality (`twist_slide`).
-/

@[expose] public section

universe v u

namespace DiagramTauCeti.Examples.Ribbon

open CategoryTheory MonoidalCategory TauCeti Diagram.Templates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Ribbon

variable [RigidCategory C] [BalancedCategory C] [RibbonCategory C]

/-- The twist of the dual strand, entering a cap, is the twist of the strand. -/
theorem twist_cap (X : C) : (twistHom Xᘁ) ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ (twistHom X) ≫ ε_ X Xᘁ := by
  diagram_rw lhs [Ribbon.twist_rightDual] at 1 1   -- θ_{Xᘁ} = (θ_X)ᘁ: orientation reversed
  diagram_rw lhs [RigidDuals.mate_evaluation]       -- (θ_X)ᘁ rotates around the cap
  diagram_close

/-- The twist of the dual strand, leaving a cup, is the twist of the strand. -/
theorem twist_cup (X : C) : η_ X Xᘁ ≫ X ◁ (twistHom Xᘁ) = η_ X Xᘁ ≫ (twistHom X) ▷ Xᘁ := by
  diagram_rw lhs [Ribbon.twist_rightDual] at 2 2
  diagram_rw lhs [RigidDuals.coevaluation_mate]
  diagram_close

/-- A twist slides along its strand past any box. -/
theorem twist_slide {X Y : C} (f : X ⟶ Y) : f ≫ (twistHom Y) = (twistHom X) ≫ f := by
  diagram_rw lhs [Balanced.twist_naturality]
  diagram_close

variable [PivotalCategory C]

/-- The left trace of the reversed twist is the right trace of the twist. -/
theorem leftTrace_twist_rightDual (X : C) : leftTrace (twistHom Xᘁ) = rightTrace (twistHom X) := by
  rw [Ribbon.twist_rightDual, PivotalTrace.leftTrace_mate]

end Ribbon

/-! ## Negative tests: the twist and the ribbon law are separate -/

section Balanced

variable [RigidCategory C] [BalancedCategory C]

/-- Without `[RibbonCategory C]` the ribbon move is not available, and a rotation alone does not
reverse the orientation of a twist. -/
example (X : C) (h : (twistHom Xᘁ) ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ (twistHom X) ≫ ε_ X Xᘁ) :
    (twistHom Xᘁ) ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ (twistHom X) ≫ ε_ X Xᘁ := by
  fail_if_success diagram_rw lhs [Ribbon.twist_rightDual] at 1 1
  fail_if_success diagram_close
  exact h

end Balanced

end DiagramTauCeti.Examples.Ribbon
