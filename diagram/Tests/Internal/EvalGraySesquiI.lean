import Diagram.Internal.Eval

/-!
# The interchanger of 2-cells along a 0-cell (K1-eval, `n = 4`)

A Gray category is a `GraySesquiI`: its interchanger is the Gray interchanger, and the
naturality 4-cells are the naturality equations. Every `Gens2S` in a `GraySesquiI` gives two
disjoint events an invertible 3-cell between the values of their two orders (`Gens2S.ichg`).
A structure that omits an axiom does not typecheck.
-/

open CategoryTheory Diagram.Core Diagram.Internal Diagram.Internal.Eval GraySesqui GraySesquiI

namespace K1EvalGraySesquiITest

universe w₄ w₃ w₂ v u

section Gray

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- A Gray category has the interchanger of 2-cells along a 0-cell. -/
example : GraySesquiI (StrictGray4 B) := inferInstance

/-- It is the Gray interchanger. -/
example {a b c : StrictGray4 B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    (ι α β).hom = (GrayCategory.interchange (B := B) α β).hom := rfl

/-- error: Fields missing: `wr₃_ι` -/
#guard_msgs in
example : GraySesquiI.{0, w₃, w₂, v} (StrictGray4 B) where
  ι α β := ⟨(GrayCategory.interchange (B := B) α β).hom,
    (GrayCategory.interchange (B := B) α β).inv,
    (GrayCategory.interchange (B := B) α β).hom_inv_id,
    (GrayCategory.interchange (B := B) α β).inv_hom_id⟩
  ιL Θ β := ⟨⟨GrayCategory.interchange_naturality_left (B := B) Θ β⟩,
    ⟨(GrayCategory.interchange_naturality_left (B := B) Θ β).symm⟩, rfl, rfl⟩
  ιR α _ _ Φ := ⟨⟨GrayCategory.interchange_naturality_right (B := B) α Φ⟩,
    ⟨(GrayCategory.interchange_naturality_right (B := B) α Φ).symm⟩, rfl, rfl⟩
  ι_comp_left α α' β := GrayCategory.interchange_comp_left (B := B) α α' β
  ι_comp_right α β β' := GrayCategory.interchange_comp_right (B := B) α β β'
  wl₃_ι h _ _ _ _ α β := GrayCategory.whiskerLeft₃_interchange (B := B) h α β
  ι_wr_left α h _ _ β := GrayCategory.interchange_whiskerRight_left (B := B) α h β

end Gray

/-- The two orders of two disjoint events have values related by an invertible 3-cell. -/
example {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] [GraySesquiI B]
    {P : CheckedPres} (G : Gens2S P B) {a b : Nat} {w F : Word} {i₁ i₂ : Nat}
    {s₁ t₁ s₂ t₂ : Diag 1} (f : Five P a b w s₁ t₁ s₂ t₂)
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hF₁ : seqApply P w
      [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] = F)
    (hF₂ : seqApply P w
      [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] = F) :
    G.evalSeqTo a b w F _ (f.ok₁ hst₁ hst₂) hF₁ ≅ G.evalSeqTo a b w F _ (f.ok₂ hst₁ hst₂) hF₂ :=
  G.ichg f hst₁ hst₂ hF₁ hF₂

end K1EvalGraySesquiITest
