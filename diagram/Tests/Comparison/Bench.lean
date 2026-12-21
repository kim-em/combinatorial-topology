module

import Diagram.Theory.Comparison

/-! Tests for the B0 comparison bench: spot values and axiom audits. -/

namespace Diagram.Theory.Comparison.Tests

open Diagram.Theory.Comparison

/-! Spot values of the Wraith dual. -/

-- the codegeneracy `Fin 2 → Fin 1` has regular map `0 ↦ 0, 1 ↦ 2`
example : (finList 2).map (regDual (fun _ : Fin 2 => (0 : Fin 1))) = [0, 2] := by decide +kernel
-- the face `Fin 1 → Fin 2`, `0 ↦ 1`, has regular map `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`
example : (finList 3).map (regDual (fun _ : Fin 1 => (1 : Fin 2))) = [0, 0, 1] := by decide +kernel
-- the empty map `Fin 0 → Fin 2` has the constant regular map
example : (finList 3).map (regDual (Fin.elim0 : Fin 0 → Fin 2)) = [0, 0, 0] := by decide +kernel

/-! The duality fails without endpoint preservation: `Fin 2 → Fin 2`, constant `1`, is
monotone but is not the regular map of any singular map `Fin 1 → Fin 1`. -/
example : ¬ ∃ f : Fin 1 → Fin 1, regDual f = fun _ => 1 := by
  rintro ⟨f, hf⟩
  have := congrFun hf 0
  rw [(regDual_spec (by omega) (by omega) (fun a b _ => (Subsingleton.elim a b) ▸ le_rfl : Monotone f)).2.1] at this
  exact absurd this (by decide)

/-! A non-bordism: the full relation `T̊₁ ⇸ T̊₁` is not bimonotone. -/
example : isBordismB (fun (_ : Cell 1) (_ : Cell 1) => true) = false := by decide +kernel

/-! Bordisms are classified (sizes ≤ 3) and determined by singular functions (all sizes). -/
example (R : Rel 2 3) : IsBordism R ↔ ∃ f : Fin 2 → Fin 3, Monotone f ∧ R = bordOfSing f :=
  bordism_iff (by omega) (by omega) R

/-! Axiom audit of the headline results (each `#print axioms` costs a few seconds here, so the
rest are covered transitively: `bordism_iff` uses `eq_bordOfSing`, `bord_table` and
`bordOfSing_spec`). Only standard axioms; they enter through core/Mathlib decidability and
`Fin` lemmas used by the reflection lemmas, not through the kernel evaluations. -/

/-- info: 'Diagram.Theory.Comparison.duality_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms duality_table

/-- info: 'Diagram.Theory.Comparison.regDual_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regDual_comp

/-- info: 'Diagram.Theory.Comparison.bordism_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bordism_iff

/-- info: 'Diagram.Theory.Comparison.comp_bord_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms comp_bord_table

/-- info: 'Diagram.Theory.Comparison.walkingIso_separation' depends on axioms: [propext] -/
#guard_msgs in #print axioms walkingIso_separation

/-- info: 'Diagram.Theory.Comparison.units_separation' depends on axioms: [propext] -/
#guard_msgs in #print axioms units_separation

/-- info: 'Diagram.Theory.Comparison.n3_norm2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n3_norm2

/-- info: 'Diagram.Theory.Comparison.n3_naive_no_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms n3_naive_no_map

end Diagram.Theory.Comparison.Tests
