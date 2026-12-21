import Diagram.Tactic.Template.Mathlib
import Diagram.Tactic.Template.Palette
import Mathlib.CategoryTheory.Monoidal.Conv

/-!
# `diagram_rw` with template laws by name, and the palette (T0)

The laws below are referred to by their template names only (`HopfMonoid.antipode_left`,
`BimonHom.hom_comul`, …), with no explicit arguments: objects, instances and morphisms are
determined by matching the selected layers, including through `⊗ₘ` (`hom_comul`'s right side) and
through inherited instance paths (`HopfObj → BimonObj → ComonObj`).

`diagram_palette` lists the template laws applicable to a selection (each one checked by
performing the rewrite) and the generators insertable below it.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj
open Diagram.Templates

universe v₁ u₁

namespace Diagram.Tests.Template

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-! ## R3 (`HopfObj.hom_antipode`) with template laws -/

/-- Left convolution branch of R3. -/
theorem hom_antipode_left {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 3                           -- Δ, f ▷ A, B ◁ f, 𝒮 ▷ B, μ
  diagram_rw lhs [← BimonHom.hom_comul] at 1 3     -- f, Δ, 𝒮 ▷ B, μ
  diagram_rw lhs [HopfMonoid.antipode_left] at 2 4    -- f, ε, η
  diagram_rw lhs [BimonHom.hom_counit] at 1 2      -- ε, η
  diagram_close

/-- Right convolution branch of R3. -/
theorem hom_antipode_right {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 2                           -- Δ, A ◁ 𝒮, f ▷ A, B ◁ f, μ
  diagram_rw lhs [← BimonHom.mul_hom] at 3 5       -- Δ, A ◁ 𝒮, μ, f
  diagram_rw lhs [HopfMonoid.antipode_right] at 1 3   -- ε, η, f
  diagram_rw lhs [BimonHom.one_hom] at 2 3         -- ε, η
  diagram_close

/-- `HopfObj.hom_antipode` (statement as in Mathlib). -/
theorem hom_antipode {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    f ≫ 𝒮 = 𝒮 ≫ f := by
  suffices h : Conv.mk (f ≫ 𝒮) = Conv.mk (𝒮 ≫ f) from congr(Conv.hom $h)
  apply left_inv_eq_right_inv (a := .mk f) <;>
    ext <;> simp only [Conv.mul_hom, Conv.one_hom]
  · exact hom_antipode_left f
  · exact hom_antipode_right f

/-! ## An R6-style goal

A whiskered right-antipode reduction next to a crossing, followed by monoid associativity
inherited two levels down (`MonoidObject → Bimonoid → HopfMonoid`) and a bimonoid law. -/

example (A : C) [HopfObj A] :
    A ◁ Δ ≫ A ◁ A ◁ 𝒮 ≫ A ◁ μ ≫ (β_ A A).hom ≫ μ = A ◁ ε ≫ A ◁ η ≫ (β_ A A).hom ≫ μ := by
  diagram_rw lhs [HopfMonoid.antipode_right] at 1 3   -- A ◁ ε, A ◁ η, β, μ
  diagram_close

example (A : C) [HopfObj A] :
    Δ ▷ A ≫ μ ▷ A ≫ μ ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ ≫ μ ≫ Δ := by
  diagram_rw lhs [HopfMonoid.mul_assoc] at 2 3        -- Δ ▷ A, A ◁ μ, μ, Δ
  diagram_close

example (A : C) [HopfObj A] :
    (μ ≫ Δ) ▷ A = ((Δ ⊗ₘ Δ) ≫ tensorμ A A A A ≫ (μ ⊗ₘ μ)) ▷ A := by
  diagram_rw lhs [HopfMonoid.mul_comul] at 1 2
  diagram_close

example (A : C) [HopfObj A] : η[A] ≫ ε[A] ≫ η[A] = η[A] := by
  diagram_rw lhs [HopfMonoid.one_counit] at 1 2
  diagram_close

/-! ## Negative tests -/

example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 2
  diagram_rw lhs [← BimonHom.mul_hom] at 3 5
  -- the antipode sits on the right port: the left law does not match
  fail_if_success diagram_rw lhs [HopfMonoid.antipode_left] at 1 3
  -- a comonoid law has no occurrence of `μ`
  fail_if_success diagram_rw lhs [HopfMonoid.counit_comul] at 1 3
  diagram_rw lhs [HopfMonoid.antipode_right] at 1 3
  diagram_rw lhs [BimonHom.one_hom] at 2 3
  diagram_close

/-! ## The palette -/

/--
info: palette for lhs layers 1..3 (of 5):
  law Diagram.Templates.ComonHom.hom_comul ←: diagram_rw lhs [← ComonHom.hom_comul] at 1 3
      ⟹ f ≫ Δ ≫ 𝒮 ▷ B ≫ μ
      also: [Diagram.Templates.BimonHom.hom_comul]
  generator Diagram.Templates.BraidedMonoidal.braiding : [B, B] → [B, B] [crossing]: β_ B B
  generator Diagram.Templates.MonoidObject.one : [] → [B] [unit]: η
  generator Diagram.Templates.MonoidObject.mul : [B, B] → [B] [merge]: μ
  generator Diagram.Templates.ComonoidObject.counit : [B] → [] [counit]: ε
  generator Diagram.Templates.ComonoidObject.comul : [B] → [B, B] [split]: Δ
  generator Diagram.Templates.HopfMonoid.antipode : [B] → [B] [box]: 𝒮
---
info: palette for lhs layers 2..4 (of 4):
  law Diagram.Templates.HopfMonoid.antipode_left →: diagram_rw lhs [HopfMonoid.antipode_left] at 2 4
      ⟹ f ≫ ε ≫ η
  generator Diagram.Templates.MonoidObject.one : [] → [B] [unit]: η
  generator Diagram.Templates.ComonoidObject.counit : [B] → [] [counit]: ε
  generator Diagram.Templates.ComonoidObject.comul : [B] → [B, B] [split]: Δ
  generator Diagram.Templates.HopfMonoid.antipode : [B] → [B] [box]: 𝒮
-/
#guard_msgs in
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 3
  diagram_palette lhs at 1 3
  diagram_rw lhs [← ComonHom.hom_comul] at 1 3
  diagram_palette lhs at 2 4
  diagram_rw lhs [HopfMonoid.antipode_left] at 2 4
  diagram_rw lhs [BimonHom.hom_counit] at 1 2
  diagram_close

set_option linter.unusedTactic false in
/-- The palette as data, for the editor: the same entries, serialised. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    Δ ≫ f ▷ A ≫ B ◁ (𝒮 ≫ f) ≫ μ = ε ≫ η := by
  diagram_exchange lhs at 2
  run_tac do
    let p ← Diagram.Tactic.Template.paletteAt (← Lean.Elab.Tactic.getMainGoal) false 3 5
    let laws := p.entries.filter (·.kind == "law")
    unless laws.any (·.decl == ``MonHom.mul_hom) do throwError "missing mul_hom"
    unless (Lean.toJson p).compress.length > 0 do throwError "no json"
    let rs ← Diagram.Tactic.Template.paletteRuleTexts (← Lean.Elab.Tactic.getMainGoal) false 3 5
    unless rs.contains ("MonHom.mul_hom", true) do throwError "rule texts: {rs}"
  diagram_rw lhs [← BimonHom.mul_hom] at 3 5
  diagram_rw lhs [HopfMonoid.antipode_right] at 1 3
  diagram_rw lhs [BimonHom.one_hom] at 2 3
  diagram_close

end Diagram.Tests.Template

/-- info: 'Diagram.Tests.Template.hom_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diagram.Tests.Template.hom_antipode
