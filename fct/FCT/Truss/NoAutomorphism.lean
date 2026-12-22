module

public import FCT.Truss.ZIterFaces
public import FCT.Truss.TowerNormalForm

/-!
# Automorphism-freeness propagates up the iterated zigzag tower

If no object of `C` has a nontrivial automorphism, then neither has any `C`-labelled 1-truss, any
zigzag in `Zig C`, nor any object of `ZIter n C` (`docs/ReferenceResults.md` row `ZZ10`; Wei's
`tbordN_noNontrivialAuto`, thesis Prop. A.14).

## Proof

An automorphism `φ` of a labelled 1-truss `(T, L)` has underlying bordism `Bordism.ofIso e` for
a self-isomorphism `e` of the 1-truss (`LTBord.iso_hom_fst`), and `e` is the identity
(`OneTrussStr.Iso.apply_eq_self`), so the bordism is the face order.  Its diagonal cross label
at `a` is an automorphism of `L a`, with inverse the diagonal cross label of `φ⁻¹`, hence the
identity; every other cross label is the diagonal one followed by an arrow of `L`
(`LBordism.crossLabel_map`).  So `φ.hom` is the identity labelled bordism.  `Zig C` embeds
faithfully in `LTBord C`, and `ZIter (n + 1) C = Zig (ZIter n C)`.

## Main declarations

* `NoNontrivialAuto C`: every `Aut X` is a subsingleton.
* `LTBord.iso_hom_eq_id`, **`LTBord.noNontrivialAuto`**, **`Zig.noNontrivialAuto`**,
  **`ZIter.noNontrivialAuto`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁ w

/-- `C` has **no nontrivial automorphisms**: every automorphism is the identity. -/
def NoNontrivialAuto (C : Type u₁) [Category.{v₁} C] : Prop := ∀ (X : C) (φ : X ≅ X), φ = Iso.refl X

lemma NoNontrivialAuto.iso_eq_refl {C : Type u₁} [Category.{v₁} C] (hC : NoNontrivialAuto C)
    {X : C} (φ : X ≅ X) : φ = Iso.refl X :=
  hC X φ

/-- Equivalently, every automorphism group is trivial. -/
lemma noNontrivialAuto_iff_subsingleton {C : Type u₁} [Category.{v₁} C] :
    NoNontrivialAuto C ↔ ∀ X : C, Subsingleton (X ≅ X) :=
  ⟨fun h X => ⟨fun φ ψ => (h X φ).trans (h X ψ).symm⟩, fun h X _ => @Subsingleton.elim _ (h X) _ _⟩

/-- A category with no nontrivial automorphisms, transported along a faithful functor. -/
lemma NoNontrivialAuto.of_faithful {C : Type u₁} [Category.{v₁} C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.Faithful] (hD : NoNontrivialAuto D) : NoNontrivialAuto C := fun X φ =>
  Iso.ext <| F.map_injective <| by
    change (F.mapIso φ).hom = F.map (𝟙 X)
    rw [hD.iso_eq_refl (F.mapIso φ), F.map_id]
    rfl

namespace LTBord

variable {C : Type u₁} [Category.{v₁} C]

/-- **An automorphism of a labelled 1-truss is the identity**, when `C` has no nontrivial
automorphisms. -/
theorem iso_hom_eq_id (hC : NoNontrivialAuto C) {P : LTBord.{u} C} (φ : P ≅ P) :
    φ.hom = 𝟙 P := by
  have hfix : ∀ a, (trussIso φ).toOrderIso a = a := (trussIso φ).apply_eq_self
  have hfix' : ∀ a, (trussIso φ).symm.toOrderIso a = a := (trussIso φ).symm.apply_eq_self
  have hrel : ∀ a b, φ.hom.1.rel a b ↔ a ≤ b := fun a b => by
    rw [iso_hom_fst, Bordism.ofIso_rel, hfix]
  have hrel' : ∀ a b, φ.inv.1.rel a b ↔ a ≤ b := fun a b => by
    rw [iso_inv_fst, Bordism.ofIso_rel, hfix']
  have h1 : φ.hom.1 = Bordism.id P.truss.str :=
    Bordism.ext <| funext fun a => funext fun b => propext ((hrel a b).trans (Bordism.id_rel a b).symm)
  -- the diagonal cross label is an automorphism, hence the identity
  have hdiag : ∀ a (h : φ.hom.1.rel a a), φ.hom.2.crossLabel h = 𝟙 (P.label.obj a) := by
    intro a h
    have h₂ : φ.inv.1.rel a a := (hrel' a a).2 le_rfl
    let ψ : P.label.obj a ≅ P.label.obj a :=
      { hom := φ.hom.2.crossLabel h
        inv := φ.inv.2.crossLabel h₂
        hom_inv_id := by
          have h' : (φ.hom ≫ φ.inv).1.rel a a := by rw [φ.hom_inv_id]; exact le_refl a
          refine (LBordism.comp_crossLabel φ.hom.2 φ.inv.2 h' h h₂).symm.trans ?_
          refine (crossLabel_congr φ.hom_inv_id h'
            (show (𝟙 P : P ⟶ P).1.rel a a from le_refl a)).trans ?_
          rw [id_crossLabel, LBordism.map_homOfLE_self]
        inv_hom_id := by
          have h' : (φ.inv ≫ φ.hom).1.rel a a := by rw [φ.inv_hom_id]; exact le_refl a
          refine (LBordism.comp_crossLabel φ.inv.2 φ.hom.2 h' h₂ h).symm.trans ?_
          refine (crossLabel_congr φ.inv_hom_id h'
            (show (𝟙 P : P ⟶ P).1.rel a a from le_refl a)).trans ?_
          rw [id_crossLabel, LBordism.map_homOfLE_self] }
    exact congrArg Iso.hom (hC.iso_eq_refl ψ)
  refine Sigma.ext h1 (LBordism.heq_of_crossLabel h1 fun a b hab hab' => ?_)
  have hle : a ≤ b := (hrel a b).1 hab
  have haa : φ.hom.1.rel a a := (hrel a a).2 le_rfl
  have e := φ.hom.2.crossLabel_map haa (homOfLE hle)
  rw [hdiag a haa, Category.id_comp] at e
  rw [← e]
  exact (id_crossLabel P hab').symm

/-- **No nontrivial automorphisms, one level up**: labelled 1-trusses. -/
theorem noNontrivialAuto (hC : NoNontrivialAuto C) : NoNontrivialAuto (LTBord.{u} C) :=
  fun _ φ => Iso.ext (iso_hom_eq_id hC φ)

end LTBord

/-- **No nontrivial automorphisms of zigzags.** -/
theorem Zig.noNontrivialAuto {C : Type u₁} [Category.{v₁} C] (hC : NoNontrivialAuto C) :
    NoNontrivialAuto (Zig C) :=
  NoNontrivialAuto.of_faithful Zig.incl (LTBord.noNontrivialAuto hC)

/-- **Automorphism-freeness propagates up the iterated zigzag tower** (Wei's
`tbordN_noNontrivialAuto`). -/
theorem ZIter.noNontrivialAuto {C : Type w} [Category.{w} C] (hC : NoNontrivialAuto C) :
    ∀ n, NoNontrivialAuto (ZIter n C)
  | 0 => hC
  | n + 1 => Zig.noNontrivialAuto (C := ZIter n C) (ZIter.noNontrivialAuto hC n)

end FCT.Truss
