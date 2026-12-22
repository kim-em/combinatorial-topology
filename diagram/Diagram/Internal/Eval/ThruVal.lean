module

public import Diagram.Internal.Eval.BlkS
public import Diagram.Internal.Eval.Ichg4Val

/-!
# Diagram.Internal.Eval.ThruVal — a 3-cell through a contraction (PLAN §7.1 K1, `n = 4`)

A 3-diagram may apply a 3-generator `θ` to an event and then contract that event's height with
the height below it, or contract the two heights first and then apply `θ` inside the merged
height. A 4-cell between the two orders is neither a 4-event nor an interchanger of steps
(`Eval.Ichg4`). Its value is the naturality of the block interchanger (`Gens2S.blkNat`, the
naturality 4-cell `ιR` in context) in the value of `θ`. This module gives closed forms for the
values of the four steps involved, on all the heights, and the 4-cell between them. §8zy of the
notes.

* `GConj`: 2-cells of a Gray category (here, 3-cells of a hom) equal up to transports of their
  1-cells and of their ends, with whiskering lemmas (`GConj.whisk₂`, `GConj.whiskL`,
  `GConj.whiskR`, ...) and the interchanger whiskered or transported (`ι_gconj_whisk`, ...).
* `Gens2S.ichgIn_blk`, `Gens2S.swap_blk`: the interchanger in context of two one-event blocks,
  and the swap of two consecutive events, are the block interchanger (`Gens2S.blk`).
* `Gens2S.GSteps.Triv`: reorderings with identity values. The sort of one event, or of two in
  order, is trivial; the sort of two events out of order is their swap
  (`GSteps.sortSteps_pair_swap`, `GSteps.swapK_swap`).
* `Gens3S.ctrStep_blk`: **a contraction of two one-event heights**, a step of one merge cospan
  without 3-cells on all the heights, whose forward sort swaps the two events, is the block
  interchanger.
* `Gens3S.cellStep_pre`, `Gens3S.cellStep_post`: **a step of one 3-cell** with trivial sorts is
  its 3-event whiskered by the word before it, after the heights below it, or before events of
  the same height (`Gens3S.evalEv3_lift`, from `Gens3S.evalEv3_whisker`).
* `Gens3S.thruΦ`, `Gens3S.thru_src`, `Gens3S.thru_tgt`, `Gens3S.thruVal`: **the value of a 3-cell
  through a contraction**: the 3-cell step then the contraction is the source of `blkNat` in the
  3-cell, the contraction then the 3-cell step its target, and the 4-cell between them is
  `blkNat`.

The hypotheses of `thru_src` and `thru_tgt` are decidable facts about the steps (their cones,
keyed sources, 3-cells and words); they are checked, not derived. The 4-cell has no reading
from codes yet: it is not a kind of `Eval.Step4`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## 2-cells of a Gray category equal up to transports of their 1-cells -/

section GConj

variable {C : Type*} [Category C] [GrayCategory C]

/-- Two 2-cells of a Gray category, between 1-cells that are equal up to transports, equal up to
those transports and transports at both ends. -/
def GConj {X Y X' Y' : C} {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} (Θ : φ ⟶ ψ) (Θ' : φ' ⟶ ψ') : Prop :=
  ∃ (p : X = X') (q : Y' = Y), EqConj Θ (eqToHom p ⊲ Θ' ⊳ eqToHom q)

/-- Whiskering by transports along reflexivity. -/
theorem eqConj_conj_rfl {X Y : C} (p : X = X) (q : Y = Y) {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) :
    EqConj (eqToHom p ⊲ Θ ⊳ eqToHom q) Θ := by
  rw [gray_conj_of_eq_id _ (eqToHom_refl _ _) (eqToHom_refl _ _)]
  exact EqConj.eqToHom_left _ _ _

namespace GConj

theorem of_eqConj {X Y : C} {φ ψ φ' ψ' : X ⟶ Y} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'}
    (h : EqConj Θ Θ') : GConj Θ Θ' :=
  ⟨rfl, rfl, h.trans (eqConj_conj_rfl rfl rfl Θ').symm⟩

theorem refl {X Y : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) : GConj Θ Θ := of_eqConj (EqConj.refl _)

theorem eqConj {X Y : C} {φ ψ φ' ψ' : X ⟶ Y} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'}
    (h : GConj Θ Θ') : EqConj Θ Θ' := by
  obtain ⟨p, q, h⟩ := h
  exact h.trans (eqConj_conj_rfl p q Θ')

theorem symm {X Y X' Y' : C} {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'}
    (h : GConj Θ Θ') : GConj Θ' Θ := by
  obtain ⟨p, q, h⟩ := h
  subst p q
  exact of_eqConj (h.trans (eqConj_conj_rfl rfl rfl Θ')).symm

theorem trans {X Y X' Y' X'' Y'' : C} {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} {φ'' ψ'' : X'' ⟶ Y''}
    {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} {Θ'' : φ'' ⟶ ψ''} (h : GConj Θ Θ') (h' : GConj Θ' Θ'') :
    GConj Θ Θ'' := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨p', q', h'⟩ := h'
  subst p q p' q'
  exact of_eqConj ((h.trans (eqConj_conj_rfl rfl rfl Θ')).trans
    (h'.trans (eqConj_conj_rfl rfl rfl Θ'')))

/-- A 2-cell conjugated by transports of its 1-cells. -/
theorem conj {X Y X' Y' : C} (p : X = X') (q : Y' = Y) {φ' ψ' : X' ⟶ Y'} (Θ' : φ' ⟶ ψ') :
    GConj (eqToHom p ⊲ Θ' ⊳ eqToHom q) Θ' := ⟨p, q, EqConj.refl _⟩

/-- A 2-cell whiskered by 1-cells equal to transports. -/
theorem whisk {W X Y Z : C} (A : W ⟶ X) {pA : W = X} (hA : A = eqToHom pA) (B : Y ⟶ Z)
    {pB : Y = Z} (hB : B = eqToHom pB) {φ ψ : X ⟶ Y} {X' Y' : C} {φ' ψ' : X' ⟶ Y'}
    {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (h : GConj Θ Θ') : GConj (A ⊲ Θ ⊳ B) Θ' := by
  subst hA hB
  exact (conj _ _ _).trans h

/-- Transports at the ends. -/
theorem eqToHom_left {X Y : C} {φ ψ φ' ψ' : X ⟶ Y} (a : φ = φ') (b : ψ' = ψ)
    {X' Y' : C} {φ'' ψ'' : X' ⟶ Y'} {Θ : φ' ⟶ ψ'} {Θ' : φ'' ⟶ ψ''} (h : GConj Θ Θ') :
    GConj (eqToHom a ≫ Θ ≫ eqToHom b) Θ' :=
  (of_eqConj (EqConj.eqToHom_left a Θ b)).trans h

/-- Whiskering on both sides, by 1-cells equal up to transports. -/
theorem whisk₂ {W X Y Z W' X' Y' Z' : C} {A : W ⟶ X} {A' : W' ⟶ X'} {Bq : Y ⟶ Z} {Bq' : Y' ⟶ Z'}
    {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (hA : EqConj A A')
    (hB : EqConj Bq Bq') (h : GConj Θ Θ') : GConj (A ⊲ (Θ ⊳ Bq)) (A' ⊲ (Θ' ⊳ Bq')) := by
  obtain ⟨pA, qA, eA⟩ := hA
  obtain ⟨pB, qB, eB⟩ := hB
  obtain ⟨p, q, h⟩ := h
  subst pA qA pB qB
  obtain rfl : A = A' := by simpa using eA
  obtain rfl : Bq = Bq' := by simpa using eB
  obtain ⟨p', q', rfl⟩ := h.trans (eqConj_conj_rfl rfl rfl Θ')
  subst p' q'
  exact of_eqConj (by simpa using EqConj.refl _)


theorem id_left {X Y : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) : GConj (𝟙 X ⊲ Θ) Θ := by
  rw [GrayCategory.id_whiskerLeft]; exact of_eqConj (EqConj.eqToHom_left _ _ _)

theorem id_right {X Y : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) : GConj (Θ ⊳ 𝟙 Y) Θ := by
  rw [GrayCategory.whiskerRight_id]; exact of_eqConj (EqConj.eqToHom_left _ _ _)

/-- Whiskering on the left, by 1-cells equal up to transports. -/
theorem whiskL {W X Y W' X' Y' : C} {A : W ⟶ X} {A' : W' ⟶ X'}
    {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (hA : EqConj A A')
    (h : GConj Θ Θ') : GConj (A ⊲ Θ) (A' ⊲ Θ') := by
  obtain ⟨pA, qA, eA⟩ := hA
  obtain ⟨p, q, h⟩ := h
  subst pA qA q
  obtain rfl : A = A' := by simpa using eA
  obtain ⟨p', q', rfl⟩ := h.trans (eqConj_conj_rfl rfl rfl Θ')
  subst p' q'
  exact of_eqConj (by simpa using EqConj.refl _)

/-- Whiskering on the right, by 1-cells equal up to transports. -/
theorem whiskR {X Y Z X' Y' Z' : C} {Bq : Y ⟶ Z} {Bq' : Y' ⟶ Z'}
    {φ ψ : X ⟶ Y} {φ' ψ' : X' ⟶ Y'} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (hB : EqConj Bq Bq')
    (h : GConj Θ Θ') : GConj (Θ ⊳ Bq) (Θ' ⊳ Bq') := by
  obtain ⟨pB, qB, eB⟩ := hB
  obtain ⟨p, q, h⟩ := h
  subst pB qB p
  obtain rfl : Bq = Bq' := by simpa using eB
  obtain ⟨p', q', rfl⟩ := h.trans (eqConj_conj_rfl rfl rfl Θ')
  subst p' q'
  exact of_eqConj (by simpa using EqConj.refl _)

theorem whiskR_eqToHom {X Y Y' : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) (q : Y = Y') :
    GConj (Θ ⊳ eqToHom q) Θ := by
  subst q; simpa using id_right Θ

theorem whiskR_comp {X Y Y' Y'' : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    GConj (Θ ⊳ (f ≫ g)) ((Θ ⊳ f) ⊳ g) := by
  rw [GrayCategory.whiskerRight_comp]; exact of_eqConj (EqConj.eqToHom_left _ _ _)

theorem whiskL_id {X Y X'' Y'' : C} {A : X ⟶ X} (hA : A = 𝟙 X) {φ ψ : X ⟶ Y}
    {φ' ψ' : X'' ⟶ Y''} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (h : GConj Θ Θ') : GConj (A ⊲ Θ) Θ' := by
  subst hA; exact (id_left Θ).trans h

theorem whiskR_triv {X Y Z : C} {φ ψ : X ⟶ Y} (Θ : φ ⟶ ψ) {Bq : Y ⟶ Z}
    (hB : ∃ p, Bq = eqToHom p) : GConj (Θ ⊳ Bq) Θ := by
  obtain ⟨p, rfl⟩ := hB; exact whiskR_eqToHom Θ p

end GConj

end GConj

/-! ## The interchanger, up to transports -/

section Ichg

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]


/-- A 3-cell whiskered on the right by an identity 1-cell. -/
theorem GConj.wr₃_unit {a b : B} {f g : a ⟶ b} {φ ψ : f ⟶ g} (Θ : φ ⟶ ψ) {V : b ⟶ b}
    (hV : V = 𝟙 b) : GConj (Θ ⊵₃ V) Θ := by
  subst hV; rw [wr₃_id]; exact GConj.eqToHom_left _ _ (GConj.conj _ _ _)

/-- A 3-cell whiskered on the left by a 1-cell, then by a transport of 3-cells. -/
theorem GConj.wl₃_comp_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η θ θ' : g ⟶ h}
    (Θ : η ⟶ θ) (e : θ = θ') : GConj (f ⊴₃ (Θ ≫ eqToHom e)) (f ⊴₃ Θ) := by
  subst e; simp only [eqToHom_refl, Category.comp_id]; exact GConj.refl _

/-- Right whiskering by a 1-cell respects transports. -/
theorem EqConj.wr₃ {a b c : B} {f g : a ⟶ b} {φ ψ φ' ψ' : f ⟶ g} {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'}
    (h : EqConj Θ Θ') (k : b ⟶ c) : EqConj (Θ ⊵₃ k) (Θ' ⊵₃ k) := by
  obtain ⟨p, q, rfl⟩ := h
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact EqConj.refl _

theorem GConj.wr₃ {a b c : B} {f g f' g' : a ⟶ b} {φ ψ : f ⟶ g} {φ' ψ' : f' ⟶ g'}
    {Θ : φ ⟶ ψ} {Θ' : φ' ⟶ ψ'} (h : GConj Θ Θ') (k : b ⟶ c) : GConj (Θ ⊵₃ k) (Θ' ⊵₃ k) := by
  obtain ⟨p, q, h⟩ := h
  subst p q
  exact GConj.of_eqConj ((h.trans (eqConj_conj_rfl rfl rfl Θ')).wr₃ k)

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

theorem ι_gconj_right {a b c : B} {f f' : a ⟶ b} {g g' g₀ g₀' : b ⟶ c} (α : f ⟶ f')
    (p : g = g₀) (β : g₀ ⟶ g₀') (q : g₀' = g') :
    GConj (ι α (eqToHom p ≫ β ≫ eqToHom q)).hom (ι α β).hom := by
  subst p q
  rw [show eqToHom (rfl : g = g) ≫ β ≫ eqToHom (rfl : g₀' = g₀') = β by simp]
  exact GConj.refl (C := a ⟶ c) _

theorem ι_gconj_left {a b c : B} {f f' f₀ f₀' : a ⟶ b} {g g' : b ⟶ c} (p : f = f₀)
    (α : f₀ ⟶ f₀') (q : f₀' = f') (β : g ⟶ g') :
    GConj (ι (eqToHom p ≫ α ≫ eqToHom q) β).hom (ι α β).hom := by
  subst p q
  rw [show eqToHom (rfl : f = f) ≫ α ≫ eqToHom (rfl : f₀' = f₀') = α by simp]
  exact GConj.refl (C := a ⟶ c) _

theorem ι_gconj_congr {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {α α' : f ⟶ f'}
    {β β' : g ⟶ g'} (hα : α = α') (hβ : β = β') : GConj (ι α β).hom (ι α' β').hom := by
  subst hα hβ; exact GConj.refl (C := a ⟶ c) _

/-- The interchanger with a 2-cell whiskered on the right (`wr₃_ι`). -/
theorem ι_gconj_wr {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g')
    (h : c ⟶ d) : GConj (ι α (β ⊵ h)).hom ((ι α β).hom ⊵₃ h) := by
  refine GConj.symm ?_
  rw [wr₃_ι]
  exact GConj.eqToHom_left _ _ (GConj.conj _ _ _)

/-- The interchanger with the left 2-cell whiskered on the right (`ι_wr_left`). -/
theorem ι_gconj_wl {a b c d : B} {f f' : a ⟶ b} (α : f ⟶ f') (h : b ⟶ c) {g g' : c ⟶ d}
    (β : g ⟶ g') : GConj (ι α (h ⊴ β)).hom (ι (α ⊵ h) β).hom := by
  refine GConj.symm ?_
  rw [ι_wr_left]
  exact GConj.eqToHom_left _ _ (GConj.conj _ _ _)

theorem ι_gconj_wr_congr {a x z t b : B} {f f' : a ⟶ x} (α : f ⟶ f') {M M' : x ⟶ z}
    (hM : M = M') {S₂ T₂ : z ⟶ t} (β : S₂ ⟶ T₂) {V V' : t ⟶ b} (hV : V = V') :
    GConj ((ι (α ⊵ M) β).hom ⊵₃ V) ((ι (α ⊵ M') β).hom ⊵₃ V') := by
  subst hM hV; exact GConj.refl (C := a ⟶ b) _

/-- **The interchanger of a 2-cell with a 2-cell whiskered on both sides**, up to transports:
that of the 2-cell whiskered on the right with the inner 2-cell, whiskered on the right. -/
theorem ι_gconj_whisk {a x z t b : B} {f f' : a ⟶ x} (α : f ⟶ f') (M : x ⟶ z)
    {S₂ T₂ : z ⟶ t} (β : S₂ ⟶ T₂) (V : t ⟶ b) {R Z : x ⟶ b} (p : R = (M ≫ S₂) ≫ V)
    (q : (M ≫ T₂) ≫ V = Z) :
    GConj (ι α (eqToHom p ≫ (M ⊴ β) ⊵ V ≫ eqToHom q)).hom ((ι (α ⊵ M) β).hom ⊵₃ V) :=
  (ι_gconj_right α p _ q).trans ((ι_gconj_wr α (M ⊴ β) V).trans ((ι_gconj_wl α M β).wr₃ V))

end Ichg

/-! ## Contractions as block interchangers -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens2S P B)

section BlkG

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L : List Event}
  (hL : seqOK P y b R L) {Z : Word} (hZ : seqApply P R L = Z)

/-- The block interchanger is the interchanger of the event's 2-cell with the value of the
block, up to transports. -/
theorem blk_gconj :
    GConj (G.blk hst hU hx hS hT hL hZ).hom
      (ι (G.blkα hst hU hx hS hT) (G.evalSeqTo y b R Z L hL hZ)).hom := by
  unfold blk
  rw [conj₃_hom]
  exact GConj.eqToHom_left _ _ (GConj.conj _ _ _)

end BlkG

section IchgG

variable {a b : Nat} {w F : Word} {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

/-- The interchanger of two events, with no events around them, is the interchanger of their
2-cells whiskered by the suffix, up to transports. -/
theorem ichgIn_gconj (f : Five P a b (seqApply P w []) s₁ t₁ s₂ t₂)
    (h : seqOK P a b w
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ [])))
    (h' : seqOK P a b w
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ [])))
    (hF : seqApply P w
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ [])) = F)
    (hF' : seqApply P w
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ [])) = F) :
    GConj (G.ichgIn hst₁ hst₂ f h h' hF hF').hom
      ((ι (f.αS G hst₁) (f.θS G hst₂)).hom ⊵₃ G.evalW f.t f.V b f.hV) := by
  unfold ichgIn ichg
  simp only [Iso.trans_hom, eqToIso.hom, grayWLIso, grayWRIso, wr₃Iso]
  refine GConj.eqToHom_left _ _ (GConj.whisk _ (G.evalSeqTo_nil_of rfl _ _) _
    (G.evalSeqTo_nil_of rfl _ _) (GConj.eqToHom_left _ _ (GConj.conj _ _ _)))

omit [GraySesquiI B] in
/-- The value of one event, with its prefix and suffix. -/
theorem evalSeqTo_single_split {R Z : Word} {y b k i z t : Nat} {s t' : Diag 1}
    (hst : bd2 P .cell i = some (s, t')) (hL : seqOK P y b R [(k, i)])
    (hZ : seqApply P R [(k, i)] = Z) (hz : wEnd P y (R.take k) = some z)
    (hsx : s.src.gen.id = z) (hs : wEnd P z s.cospans = some t)
    (ht : wEnd P z t'.cospans = some t) (hv : wEnd P t (R.drop (k + s.cospans.length)) = some b) :
    EqConj (G.evalSeqTo y b R Z [(k, i)] hL hZ)
      ((G.evalW y (R.take k) z hz ⊴ G.hom2 i s t' hst z t hsx hs ht) ⊵ G.evalW t _ b hv) := by
  unfold evalSeqTo
  rw [G.evalSeq_single, G.evalEv_split hL.1 hst hz hs hsx ht hv rfl rfl]
  exact (EqConj.comp_eqToHom _ _).trans (EqConj.eqToHom_left _ _ _)

/-- **A contraction is a block interchanger**: the interchanger of an event and an event right
of it, with no events around them, is the block interchanger of the first event with the
second. -/
theorem ichgIn_blk {U R : Word} {x y k : Nat}
    (hU : wEnd P a U = some x) (hx : s₁.src.gen.id = x) (hS : wEnd P x s₁.cospans = some y)
    (hT : wEnd P x t₁.cospans = some y) (hL : seqOK P y b R [(k, i₂)]) {Z : Word}
    (hZ : seqApply P R [(k, i₂)] = Z)
    (f : Five P a b (seqApply P (U ++ s₁.cospans ++ R) []) s₁ t₁ s₂ t₂) (hfU : f.U = U)
    (hk : f.M.length = k)
    (h : seqOK P a b (U ++ s₁.cospans ++ R)
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ [])))
    (h' : seqOK P a b (U ++ s₁.cospans ++ R)
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ [])))
    (hF : seqApply P (U ++ s₁.cospans ++ R)
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ [])) =
        U ++ t₁.cospans ++ Z)
    (hF' : seqApply P (U ++ s₁.cospans ++ R)
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ [])) =
        U ++ t₁.cospans ++ Z) :
    EqConj (G.ichgIn hst₁ hst₂ f h h' hF hF').hom (G.blk hst₁ hU hx hS hT hL hZ).hom := by
  refine GConj.eqConj ((G.ichgIn_gconj hst₁ hst₂ f h h' hF hF').trans
    (GConj.trans ?_ (G.blk_gconj hst₁ hU hx hS hT hL hZ).symm))
  obtain ⟨U', M', V', x', y', z', t', hw, hU', hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  dsimp only at hfU hk ⊢
  subst hfU hk
  obtain rfl : x' = x := Option.some.inj (hU'.symm.trans hU)
  obtain rfl : y' = y := Option.some.inj (hs₁.symm.trans hS)
  have hR : R = M' ++ s₂.cospans ++ V' := by
    have hw' : U' ++ (s₁.cospans ++ R) = U' ++ (s₁.cospans ++ (M' ++ s₂.cospans ++ V')) := by
      simpa [seqApply, List.append_assoc] using hw
    simpa using hw'
  subst hR
  have hz : wEnd P y' ((M' ++ s₂.cospans ++ V').take M'.length) = some z' := by
    simpa using hM
  have hv : wEnd P t' ((M' ++ s₂.cospans ++ V').drop (M'.length + s₂.cospans.length)) =
      some b := by
    rw [List.drop_left' (by simp)]; exact hV
  obtain ⟨p, q, e⟩ := G.evalSeqTo_single_split hst₂ hL hZ hz hsx₂ hs₂ ht₂ hv
  refine (GConj.trans ?_ (ι_gconj_congr rfl e).symm)
  refine (GConj.trans ?_ (ι_gconj_whisk _ _ _ _ p q).symm)
  exact ι_gconj_wr_congr _ (G.evalW_congr (by simp) _ _) _ (G.evalW_congr (by simp) _ _)

/-- **The swap of two one-event blocks is the block interchanger.** -/
theorem swap_blk {U R : Word} {x y k k₁ k₂ : Nat}
    (hU : wEnd P a U = some x) (hx : s₁.src.gen.id = x) (hS : wEnd P x s₁.cospans = some y)
    (hT : wEnd P x t₁.cospans = some y) (hL : seqOK P y b R [(k, i₂)]) {Z : Word}
    (hZ : seqApply P R [(k, i₂)] = Z) (hk₁ : k₁ = U.length)
    (hk₂ : k₂ = U.length + t₁.cospans.length + k) (hk' : k₁ + t₁.cospans.length ≤ k₂)
    (h : seqOK P a b (U ++ s₁.cospans ++ R) [(k₁, i₁), (k₂, i₂)])
    (hF : seqApply P (U ++ s₁.cospans ++ R) [(k₁, i₁), (k₂, i₂)] = U ++ t₁.cospans ++ Z) :
    EqConj ((GSteps.swap (G := G) hst₁ hst₂ hk' []).iso h hF).hom
      (G.blk hst₁ hU hx hS hT hL hZ).hom := by
  dsimp only [GSteps.swap, Iso.trans_hom, eqToIso.hom]
  refine (EqConj.eqToHom_left _ _ _).trans ?_
  have hf := (Gens2G.swapFive hst₁ hst₂ hk' [] h).2
  refine G.ichgIn_blk hst₁ hst₂ hU hx hS hT hL hZ _ ?_ (by omega) _ _ _ _
  have hw := (Gens2G.swapFive hst₁ hst₂ hk' [] h).1.hw
  have hl : (Gens2G.swapFive hst₁ hst₂ hk' [] h).1.U.length = U.length := by omega
  have e := congrArg (List.take U.length) hw
  simp only [List.append_assoc, List.take_left' rfl] at e
  rw [← hl, List.take_left' rfl] at e
  exact e.symm

end IchgG

end Gens2S

/-! ## Reorderings with trivial values -/

section IdConj

variable {D : Type*} [Category D]

theorem EqConj.eqToHom_id {X Y : D} (r : X = Y) : EqConj (eqToHom r) (𝟙 X) :=
  ⟨rfl, r, by simp⟩

theorem EqConj.comp_id_left {X Y Z X' : D} {f : X ⟶ Y} (g : Y ⟶ Z) (h : EqConj f (𝟙 X')) :
    EqConj (f ≫ g) g := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p.trans q, rfl, by simp⟩

theorem EqConj.comp_id_right {X Y Z Y' : D} (f : X ⟶ Y) {g : Y ⟶ Z} (h : EqConj g (𝟙 Y')) :
    EqConj (f ≫ g) f := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨rfl, p.trans q, by simp⟩

theorem EqConj.comp_id {X Y Z X' Y' : D} {f : X ⟶ Y} {g : Y ⟶ Z} (h : EqConj f (𝟙 X'))
    (h' : EqConj g (𝟙 Y')) : EqConj (f ≫ g) (𝟙 X') :=
  (EqConj.comp_id_left g h).trans h' |>.trans (EqConj.id (by
    obtain ⟨p, q, -⟩ := h; obtain ⟨p', q', -⟩ := h'; exact (q.trans p').symm))

end IdConj

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  {G : Gens2S P B} {a b : Nat}

namespace GSteps

/-- A reordering whose value is an identity, up to transports. -/
def Triv {w : Word} {es es' : List Event} (s : G.GSteps a b w es es') : Prop :=
  ∀ (h : seqOK P a b w es) {F : Word} (hF : seqApply P w es = F),
    EqConj (s.iso h hF).hom (𝟙 (G.evalSeqTo a b w F es h hF))

theorem triv_refl (w : Word) (es : List Event) : (refl (G := G) (a := a) (b := b) w es).Triv :=
  fun _ _ _ => EqConj.refl _

theorem triv_ofEq {w : Word} {es es' : List Event} (e : es = es') :
    (ofEq (G := G) (a := a) (b := b) (w := w) e).Triv := by
  subst e; exact triv_refl _ _

theorem Triv.trans {w : Word} {es es' es'' : List Event} {s : G.GSteps a b w es es'}
    {s' : G.GSteps a b w es' es''} (hs : s.Triv) (hs' : s'.Triv) : (s.trans s').Triv :=
  fun h _ hF => EqConj.comp_id (hs h hF) (hs' (s.ok h) ((s.tgt h).trans hF))

theorem Triv.pre {w : Word} (A : List Event) {es es' : List Event}
    {s : G.GSteps a b (seqApply P w A) es es'} (hs : s.Triv) : (pre (w := w) A s).Triv := by
  intro h F hF
  obtain ⟨p, q, e⟩ := hs ((seqOK_append P).mp h).2 (F := F) (by rw [← hF, seqApply_append])
  dsimp only [GSteps.pre, Iso.trans_hom, eqToIso.hom, grayWLIso]
  rw [e]
  simp only [Category.id_comp, gray_whiskerLeft_eqToHom, eqToHom_trans]
  exact EqConj.eqToHom_id _

theorem Triv.cons {w : Word} (x : Event) {es es' : List Event}
    {s : G.GSteps a b (evApply P w x) es es'} (hs : s.Triv) : (cons (w := w) x s).Triv :=
  hs.pre (A := [x])

/-- A trivial reordering, then another. -/
theorem triv_trans_left {w : Word} {es es' es'' : List Event} {s : G.GSteps a b w es es'}
    (hs : s.Triv) (s' : G.GSteps a b w es' es'') (h : seqOK P a b w es) {F : Word}
    (hF : seqApply P w es = F) :
    EqConj ((s.trans s').iso h hF).hom (s'.iso (s.ok h) ((s.tgt h).trans hF)).hom :=
  EqConj.comp_id_left _ (hs h hF)

/-- A reordering, then a trivial one. -/
theorem triv_trans_right {w : Word} {es es' es'' : List Event} (s : G.GSteps a b w es es')
    {s' : G.GSteps a b w es' es''} (hs' : s'.Triv) (h : seqOK P a b w es) {F : Word}
    (hF : seqApply P w es = F) :
    EqConj ((s.trans s').iso h hF).hom (s.iso h hF).hom :=
  EqConj.comp_id_right _ (hs' (s.ok h) ((s.tgt h).trans hF))

section Sorts

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

/-- The sort of one keyed event is trivial. -/
theorem sortSteps_single_triv (x : KEv) (w : Word) (h : SortOK P [x]) :
    (sortSteps (G := G) (a := a) (b := b) [x] w h).Triv :=
  Triv.trans (Triv.cons _ (triv_refl _ _)) (triv_refl _ _)

/-- Insertion before a larger key is trivial. -/
theorem insSteps_triv_of_le (x y : KEv) (L : List KEv) (w : Word) (h : InsOK P x (y :: L))
    (hxy : y.2 ≤ x.2) : (insSteps (G := G) (a := a) (b := b) x (y :: L) w h).Triv := by
  simp only [Gens2S.insSteps, hxy, dite_true]
  exact triv_ofEq _

/-- Insertion past one smaller key is the swap. -/
theorem insSteps_single_swap (x y : KEv) (w : Word) (h : InsOK P x [y]) (hxy : ¬ y.2 ≤ x.2)
    (hk : x.1.1 + tgtLen P x.1.2 ≤ y.1.1) (h₀ : seqOK P a b w [x.1, y.1]) {F : Word}
    (hF : seqApply P w [x.1, y.1] = F) :
    EqConj ((insSteps (G := G) (a := a) (b := b) x [y] w h).iso h₀ hF).hom
      ((swapK (G := G) (a := a) (b := b) w x.1 y.1 hk []).iso h₀ hF).hom := by
  have e : insSteps (G := G) (a := a) (b := b) x [y] w h =
      (swapK w x.1 y.1 hk []).trans ((cons (unshift P x.1 y.1) (refl _ _)).trans
        (ofEq (by simp [insK, hxy]))) := by
    simp only [Gens2S.insSteps, hxy, ↓reduceDIte]; rfl
  rw [e]
  exact triv_trans_right _ (Triv.trans (Triv.cons _ (triv_refl _ _)) (triv_ofEq _)) _ _

/-- The sort of two keyed events in order is trivial. -/
theorem sortSteps_pair_triv (x y : KEv) (hxy : y.2 ≤ x.2) (w : Word) (h : SortOK P [x, y]) :
    (sortSteps (G := G) (a := a) (b := b) [x, y] w h).Triv :=
  Triv.trans (Triv.cons _ (sortSteps_single_triv _ _ _)) (insSteps_triv_of_le x y [] w _ hxy)

/-- The sort of two keyed events out of order is the swap of the two events. -/
theorem sortSteps_pair_swap (x y : KEv) (hxy : ¬ y.2 ≤ x.2) (w : Word) (h : SortOK P [x, y])
    (hk : x.1.1 + tgtLen P x.1.2 ≤ y.1.1) (h₀ : seqOK P a b w [x.1, y.1]) {F : Word}
    (hF : seqApply P w [x.1, y.1] = F) :
    EqConj ((sortSteps (G := G) (a := a) (b := b) [x, y] w h).iso h₀ hF).hom
      ((swapK (G := G) (a := a) (b := b) w x.1 y.1 hk []).iso h₀ hF).hom :=
  (triv_trans_left (Triv.cons _ (sortSteps_single_triv _ _ _)) _ h₀ hF).trans
    (insSteps_single_swap x y w _ hxy hk _ _)

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- A reordering transported along an equality of its target list. -/
theorem iso_mpr {w : Word} {es es₁ es₂ : List Event} (e : es₁ = es₂) (s : G.GSteps a b w es es₂)
    (hc : G.GSteps a b w es es₁ = G.GSteps a b w es es₂) (h : seqOK P a b w es) {F : Word}
    (hF : seqApply P w es = F) : EqConj ((Eq.mpr hc s).iso h hF).hom (s.iso h hF).hom := by
  subst e
  exact EqConj.refl _

/-- `swapK` on events with declared boundaries is the swap. -/
theorem swapK_swap {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : (k₁, i₁).1 + tgtLen P (k₁, i₁).2 ≤ (k₂, i₂).1) (hk' : k₁ + t₁.cospans.length ≤ k₂)
    (rest : List Event) (h : seqOK P a b w ((k₁, i₁) :: (k₂, i₂) :: rest)) {F : Word}
    (hF : seqApply P w ((k₁, i₁) :: (k₂, i₂) :: rest) = F) :
    EqConj ((swapK (G := G) (a := a) (b := b) w (k₁, i₁) (k₂, i₂) hk rest).iso h hF).hom
      ((GSteps.swap (G := G) hst₁ hst₂ hk' rest).iso h hF).hom := by
  unfold swapK
  split
  · rename_i s₁' t₁' s₂' t₂' h₁ h₂
    obtain ⟨rfl, rfl⟩ : s₁' = s₁ ∧ t₁' = t₁ := by simpa using h₁.symm.trans hst₁
    obtain ⟨rfl, rfl⟩ : s₂' = s₂ ∧ t₂' = t₂ := by simpa using h₂.symm.trans hst₂
    dsimp only
    exact iso_mpr (by simp [unshift, srcLen_eq hst₁, tgtLen_eq hst₁]) _ _ _ _
  · rename_i h₁; exact absurd (h₁.symm.trans hst₁) (by simp)
  · rename_i h₁ h₂; exact absurd (h₂.symm.trans hst₂) (by simp)

end Sorts

end GSteps

end Gens2S

/-! ## Steps of one merge cospan -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

section Ctx

variable {a b : Nat} {w W₁ W₂ F : Word} {E₁ X X' E₂ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁) (hX : seqOK P a b W₁ X)
  (hW₂ : seqApply P W₁ X = W₂) (h₂ : seqOK P a b W₂ E₂) (hF : seqApply P W₂ E₂ = F)

/-- A 3-cell in the empty event context. -/
theorem inCtx_nil (e₁ : E₁ = []) (e₂ : E₂ = []) (hX' : seqOK P a b W₁ X')
    (hW₂' : seqApply P W₁ X' = W₂)
    (Θ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂') :
    GConj (G.inCtx h₁ hW₁ hX hW₂ h₂ hF hX' hW₂' Θ) Θ :=
  GConj.eqToHom_left _ _ (GConj.whisk _ (G.evalSeqTo_nil_of e₁ _ _) _
    (G.evalSeqTo_nil_of e₂ _ _) (GConj.refl Θ))

end Ctx

end Gens2S

section InvConj

variable {D : Type*} [Category D]

/-- The inverse of an isomorphism trivial up to transports. -/
theorem EqConj.inv_id {X Y Z : D} (i : X ≅ Y) (h : EqConj i.hom (𝟙 Z)) : EqConj i.inv (𝟙 Z) := by
  obtain ⟨p, q, e⟩ := h
  subst p q
  have e' : i.hom = 𝟙 _ := by rw [e]; simp
  have : i.inv = 𝟙 _ := by simpa [e'] using i.hom_inv_id
  rw [this]; exact EqConj.refl _

/-- Two composites, each equal up to transports, with transports between and before. -/
theorem EqConj.comp_conj {X Y Z X' Y' Y'' Z' X₀ : D} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' : Y'' ⟶ Z'} (hf : EqConj f f') (hg : EqConj g g') (p : X₀ = X') (q : Y' = Y'') :
    EqConj (f ≫ g) (eqToHom p ≫ f' ≫ eqToHom q ≫ g') := by
  obtain ⟨p₁, q₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, rfl⟩ := hg
  subst p₁ q₂ q
  exact ⟨p.symm, rfl, by simp⟩

/-- Two composites, each equal up to transports, with transports between and after. -/
theorem EqConj.comp_conj' {X Y Z X' Y' Y'' Z' Z₀ : D} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    {g' : Y'' ⟶ Z'} (hf : EqConj f f') (hg : EqConj g g') (q : Y' = Y'') (r : Z' = Z₀) :
    EqConj (f ≫ g) (f' ≫ eqToHom q ≫ g' ≫ eqToHom r) := by
  obtain ⟨p₁, q₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, rfl⟩ := hg
  subst p₁ q₂ q r
  exact ⟨rfl, rfl, by simp⟩

theorem EqConj.eqToHom_comp {X Y Z : D} (p : X = Y) (f : Y ⟶ Z) : EqConj (eqToHom p ≫ f) f :=
  ⟨p, rfl, by simp⟩

end InvConj

/-- The source of a morphism. -/
abbrev homSrc {C : Type*} [Quiver C] {X Y : C} (_ : X ⟶ Y) : C := X

/-- The target of a morphism. -/
abbrev homTgt {C : Type*} [Quiver C] {X Y : C} (_ : X ⟶ Y) : C := Y

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens3S P B) {a b : Nat} {w F : Word}
  {hs : List (List Event)}

theorem segsVal_congr {L L' : List (MergeG × MergeG)} (e : L = L') (h : SegsOK P a b w hs L)
    (h' : SegsOK P a b w hs L') (hF : seqApply P w (flat hs) = F) :
    EqConj (G.segsVal hs L h hF) (G.segsVal hs L' h' hF) := by
  subst e; exact EqConj.refl _

/-- A step of one merge cospan has the value of the cospan. -/
theorem mstepVal_single {s : MStep} {m m' : MergeG} (e : s.segs = [(m, m')]) (h : s.OK P a b w hs)
    (h' : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F) :
    EqConj (G.mstepVal s h hF) (G.mergeVal h' hF) :=
  (G.segsVal_congr e h (show SegsOK P a b w hs [(m, m')] from ⟨h', h'.next⟩) hF).trans
    ⟨rfl, rfl, by simp [segsVal]; rfl⟩

/-- A merge cospan on all the heights has the value of its cone part. -/
theorem mergeVal_gconj {m m' : MergeG} (h : MCospOK P a b w hs m m')
    (hF : seqApply P w (flat hs) = F) (e₁ : flat (hs.take m.j) = [])
    (e₂ : flat (hs.drop (m.j + m.n)) = []) : GConj (G.mergeVal h hF) (G.mergeMid h) :=
  GConj.eqToHom_left _ _ (G.toGens2S.inCtx_nil _ _ _ _ _ _ e₁ e₂ _ _ _)

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem evalSeq3_nil_of {E : List Event} {hE : seqOK P a b w E} {hF : seqApply P w E = F}
    {L : List Ev3} (e : L = []) (h : seq3OK P a b w E L) :
    EqConj (G.evalSeq3 E hE hF L h) (𝟙 (G.evalSeqTo a b w F E hE hF)) := by
  subst e; exact EqConj.refl _

/-- The sort of a merge cone is the sort of its keyed source. -/
theorem sortIso_eqConj {W : Word} {m : MergeG} {src : List (List Event)} (hsrc : m.src P = some src)
    (hm : m.Sorts P) {K : List KEv} (hK : m.srcK P = K) (hS : SortOK P K)
    (h : seqOK P a b W (flat src)) {F' : Word} (hF : seqApply P W (flat src) = F')
    (h' : seqOK P a b W (K.map Prod.fst)) (hF' : seqApply P W (K.map Prod.fst) = F') :
    EqConj ((G.sortIso (a := a) (b := b) W hsrc hm).iso h hF).hom
      ((Gens2S.sortSteps (G := G.toGens2S) K W hS).iso h' hF').hom := by
  subst hK
  unfold sortIso
  refine (Gens2S.GSteps.triv_trans_left (Gens2S.GSteps.triv_ofEq _) _ _ _).trans ?_
  exact Gens2S.GSteps.triv_trans_right _ (Gens2S.GSteps.triv_ofEq _) _ _

/-- The sort of a merge cone whose keyed source is two events in order is trivial. -/
theorem sortIso_triv {W : Word} {m : MergeG} {src : List (List Event)} (hsrc : m.src P = some src)
    (hm : m.Sorts P) {p₁ p₂ : KEv} (hK : m.srcK P = [p₁, p₂]) (hp : p₂.2 ≤ p₁.2) :
    (G.sortIso (a := a) (b := b) W hsrc hm).Triv := by
  unfold sortIso
  refine Gens2S.GSteps.Triv.trans (Gens2S.GSteps.triv_ofEq _)
    (Gens2S.GSteps.Triv.trans ?_ (Gens2S.GSteps.triv_ofEq _))
  have key : ∀ (K : List KEv) (e : K = [p₁, p₂]) (hS : SortOK P K),
      (Gens2S.sortSteps (G := G.toGens2S) (a := a) (b := b) K W hS).Triv := by
    rintro K rfl hS; exact Gens2S.GSteps.sortSteps_pair_triv _ _ hp _ _
  exact key _ hK _

/-- The sort of two events out of order, as a block interchanger. -/
theorem sortSteps_blk {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    {U R Z W F' : Word} {x y k k₁ k₂ kx ky : Nat}
    (hU : wEnd P a U = some x) (hx : s₁.src.gen.id = x) (hS : wEnd P x s₁.cospans = some y)
    (hT : wEnd P x t₁.cospans = some y) (hL : seqOK P y b R [(k, i₂)])
    (hZ : seqApply P R [(k, i₂)] = Z) (hk₁ : k₁ = U.length)
    (hk₂ : k₂ = U.length + t₁.cospans.length + k) (hxy : ¬ ky ≤ kx)
    {K : List KEv} (hK : K = [((k₁, i₁), kx), ((k₂, i₂), ky)]) (hSK : SortOK P K)
    (hW : W = U ++ s₁.cospans ++ R) (hE : seqOK P a b W (K.map Prod.fst))
    (hF : seqApply P W (K.map Prod.fst) = F') (hFZ : F' = U ++ t₁.cospans ++ Z) :
    GConj ((Gens2S.sortSteps (G := G.toGens2S) K W hSK).iso hE hF).hom
      (G.toGens2S.blk hst₁ hU hx hS hT hL hZ).hom := by
  subst hK hW hFZ
  have hk' : k₁ + t₁.cospans.length ≤ k₂ := by omega
  have hk : (k₁, i₁).1 + tgtLen P (k₁, i₁).2 ≤ (k₂, i₂).1 := by
    rw [tgtLen_eq hst₁]; exact hk'
  exact GConj.of_eqConj ((Gens2S.GSteps.sortSteps_pair_swap _ _ hxy _ _ hk hE hF).trans
    ((Gens2S.GSteps.swapK_swap hst₁ hst₂ hk hk' [] hE hF).trans
      (G.toGens2S.swap_blk hst₁ hst₂ hU hx hS hT hL hZ hk₁ hk₂ hk' hE hF)))

/-- The cone part of a merge cospan without 3-cells, whose backward cone is sorted: the sort of the
forward cone. -/
theorem mergeMid_sort {m m' : MergeG} (h : MCospOK P a b w hs m m') {K : List KEv}
    (hK : m.srcK P = K) (hSK : SortOK P K) (hc : m.cells P = []) {p₁ p₂ : KEv}
    (hK' : m'.srcK P = [p₁, p₂]) (hp : p₂.2 ≤ p₁.2)
    (hE : seqOK P a b (seqApply P w (flat (hs.take m.j))) (K.map Prod.fst))
    (hF : seqApply P (seqApply P w (flat (hs.take m.j))) (K.map Prod.fst) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n))) :
    EqConj (G.mergeMid h) ((Gens2S.sortSteps (G := G.toGens2S) K _ hSK).iso hE hF).hom := by
  unfold mergeMid
  exact (EqConj.comp_id_right _ (EqConj.comp_id (G.evalSeq3_nil_of hc _)
    (EqConj.comp_id (EqConj.eqToHom_id _) (EqConj.inv_id _
      (G.sortIso_triv h.src'_eq h.sorts' hK' hp _ _))))).trans
    (G.sortIso_eqConj h.src h.sorts hK hSK _ _ hE hF)

/-- **A contraction of two one-event heights is the block interchanger**: a step of one merge
cospan without 3-cells, on all the heights, whose forward sort swaps two events and whose
backward cone is sorted. -/
theorem ctrStep_blk {s : MStep} {m m' : MergeG} (e : s.segs = [(m, m')]) (h : s.OK P a b w hs)
    (h' : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F)
    (e₁ : flat (hs.take m.j) = []) (e₂ : flat (hs.drop (m.j + m.n)) = [])
    {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    {U R Z : Word} {x y k k₁ k₂ kx ky : Nat}
    (hU : wEnd P a U = some x) (hx : s₁.src.gen.id = x) (hS : wEnd P x s₁.cospans = some y)
    (hT : wEnd P x t₁.cospans = some y) (hL : seqOK P y b R [(k, i₂)])
    (hZ : seqApply P R [(k, i₂)] = Z) (hk₁ : k₁ = U.length)
    (hk₂ : k₂ = U.length + t₁.cospans.length + k) (hxy : ¬ ky ≤ kx)
    (hK : m.srcK P = [((k₁, i₁), kx), ((k₂, i₂), ky)]) (hc : m.cells P = []) {p₁ p₂ : KEv}
    (hK' : m'.srcK P = [p₁, p₂]) (hp : p₂.2 ≤ p₁.2)
    (hW : seqApply P w (flat (hs.take m.j)) = U ++ s₁.cospans ++ R)
    (hFZ : seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) =
      U ++ t₁.cospans ++ Z) :
    GConj (G.mstepVal s h hF) (G.toGens2S.blk hst₁ hU hx hS hT hL hZ).hom := by
  have hfst : (m.srcK P).map Prod.fst = flat ((hs.drop m.j).take m.n) := m.srcK_fst P h'.src
  have hE := hfst ▸ h'.okX
  have hF' : seqApply P (seqApply P w (flat (hs.take m.j))) ((m.srcK P).map Prod.fst) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)) := by
    rw [hfst]
  have hSK : SortOK P (m.srcK P) := h'.sorts.1
  refine (GConj.of_eqConj (G.mstepVal_single e h h' hF)).trans
    ((G.mergeVal_gconj h' hF e₁ e₂).trans
      ((GConj.of_eqConj (G.mergeMid_sort h' rfl hSK hc hK' hp hE hF')).trans ?_))
  exact G.sortSteps_blk hst₁ hst₂ hU hx hS hT hL hZ hk₁ hk₂ hxy hK hSK hW hE hF' hFZ

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- A list of one 3-event has the value of the 3-event. -/
theorem evalSeq3_single_of {E : List Event} {hE : seqOK P a b w E} {hF : seqApply P w E = F}
    {L : List Ev3} {e : Ev3} (eL : L = [e]) (h : seq3OK P a b w E L) (he : ev3OK P a b w E e) :
    EqConj (G.evalSeq3 E hE hF L h) (G.evalEv3 he hF) := by
  subst eL
  exact EqConj.comp_id_right _ (EqConj.refl _)

/-- The sort of a merge cone whose keyed source is one event is trivial. -/
theorem sortIso_triv_single {W : Word} {m : MergeG} {src : List (List Event)}
    (hsrc : m.src P = some src) (hm : m.Sorts P) {p₁ : KEv} (hK : m.srcK P = [p₁]) :
    (G.sortIso (a := a) (b := b) W hsrc hm).Triv := by
  unfold sortIso
  refine Gens2S.GSteps.Triv.trans (Gens2S.GSteps.triv_ofEq _)
    (Gens2S.GSteps.Triv.trans ?_ (Gens2S.GSteps.triv_ofEq _))
  have key : ∀ (K : List KEv) (e : K = [p₁]) (hS : SortOK P K),
      (Gens2S.sortSteps (G := G.toGens2S) (a := a) (b := b) K W hS).Triv := by
    rintro K rfl hS; exact Gens2S.GSteps.sortSteps_single_triv _ _ _
  exact key _ hK _

/-- The cone part of a merge cospan with one 3-cell and trivial sorts: the 3-cell. -/
theorem mergeMid_cell {m m' : MergeG} (h : MCospOK P a b w hs m m')
    (hT : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src h.sorts).Triv)
    (hT' : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h.src'_eq
      h.sorts').Triv)
    {e : Ev3} (hc : m.cells P = [e])
    (he : ev3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P) e)
    (hF : seqApply P (seqApply P w (flat (hs.take m.j))) (m.canon P) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n))) :
    EqConj (G.mergeMid h) (G.evalEv3 he hF) := by
  unfold mergeMid
  refine EqConj.comp_id_left _ (hT _ _) |>.trans ?_
  refine EqConj.comp_id_right _ (EqConj.comp_id (EqConj.eqToHom_id _)
    (EqConj.inv_id _ (hT' _ _))) |>.trans ?_
  exact G.evalSeq3_single_of hc _ he

/-- A merge cospan has the value of its cone part in context. -/
theorem mergeVal_gconj_ctx {m m' : MergeG} (h : MCospOK P a b w hs m m')
    (hF : seqApply P w (flat hs) = F) {W₀ X₀ Y₀ Z₀ : G.obj a ⟶ G.obj b} {A' : W₀ ⟶ X₀}
    {B' : Y₀ ⟶ Z₀} {φ ψ : X₀ ⟶ Y₀} {Θ' : φ ⟶ ψ}
    (hA : EqConj (G.evalSeqTo a b w _ (flat (hs.take m.j)) h.ok₁ rfl) A')
    (hB : ∀ h₂ hF₂, EqConj (G.evalSeqTo a b (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) F (flat (hs.drop (m.j + m.n))) h₂ hF₂) B')
    (hM : GConj (G.mergeMid h) Θ') : GConj (G.mergeVal h hF) (A' ⊲ (Θ' ⊳ B')) := by
  dsimp only [mergeVal, Gens2S.inCtx]
  exact GConj.eqToHom_left _ _ (GConj.eqToHom_left _ _ (GConj.whisk₂ hA (hB _ _) hM))

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- **A shifted 3-event before events `Epost`** is the 3-event whiskered by the word before it,
then by the value of `Epost`, up to transports. -/
theorem evalEv3_lift {x : Nat} {s U Z : Word} {Epost : List Event} (hpre : seqOK P a b w [])
    (hW : seqApply P w [] = U ++ s ++ []) (hU : wEnd P a U = some x) (hs : wEnd P x s = some b)
    (hZ : wEnd P x Z = some b) (hpost : seqOK P a b (U ++ Z ++ []) Epost)
    (hF : seqApply P (U ++ Z ++ []) Epost = F) {E₀ Eb : List Event} {e : Ev3}
    (h₀ : ev3OK P x b s E₀ e) (hZ₀ : seqApply P s E₀ = Z)
    (hEb : Eb = [] ++ (shiftEvs U.length E₀ ++ Epost))
    (hb : ev3OK P a b w Eb (e.shift ([] : List Event).length U.length))
    (hbF : seqApply P w Eb = F) :
    GConj (G.evalEv3 hb hbF)
      ((G.evalW a U x hU ⊴₃ G.evalEv3 h₀ hZ₀) ⊳
        (eqToHom ((G.evalW_append U Z hU (Gens2G.wEnd_cat hU hZ)).symm.trans
          (G.evalW_congr (by simp) _ _)) ≫ G.evalSeqTo a b _ F Epost hpost hF)) := by
  rw [G.evalEv3_whisker hpre hW hU (show wEnd P b [] = some b from rfl) hs hZ hpost hF h₀ hZ₀
    hEb hb hbF]
  refine GConj.eqToHom_left _ _ ?_
  unfold Gens2S.ctx₃
  have r : G.evalW a U x hU ≫ G.evalW x Z b hZ = G.evalW a (U ++ Z ++ []) b (seqOK.src_end P hpost) :=
    (G.evalW_append U Z hU (Gens2G.wEnd_cat hU hZ)).symm.trans (G.evalW_congr (by simp) _ _)
  refine GConj.whiskL_id rfl ((GConj.whiskR (EqConj.refl _)
    (Θ' := (G.evalW a U x hU ⊴₃ G.evalEv3 h₀ hZ₀) ⊳ eqToHom r) ?_).trans
    (GConj.whiskR_comp _ _ _).symm)
  exact (GConj.whisk _ rfl _ rfl (GConj.wr₃_unit (V := G.evalW b [] b rfl) _
    (eqToHom_refl _ _))).trans (GConj.whiskR_eqToHom _ _).symm

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- A 3-cell past a left context is the 3-cell whiskered by the context. -/
theorem liftL_gconj {U R Z : Word} {x : Nat} (hU : wEnd P a U = some x) {L L' : List Event}
    (hL : seqOK P x b R L) (hZ : seqApply P R L = Z) (hL' : seqOK P x b R L')
    (hZ' : seqApply P R L' = Z)
    (Φ : G.evalSeqTo x b R Z L hL hZ ⟶ G.evalSeqTo x b R Z L' hL' hZ') :
    GConj (G.liftL hU hL hZ hL' hZ' Φ) (G.evalW a U x hU ⊴₃ Φ) :=
  GConj.eqToHom_left _ _ (GConj.conj _ _ _)

/-- **A step of one merge cospan with one 3-cell, on all the heights but the first**: the
3-event whiskered by the word before it, after the value of the heights below. -/
theorem cellStep_pre {s : MStep} {m m' : MergeG} (e : s.segs = [(m, m')]) (h : s.OK P a b w hs)
    (h' : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F)
    (hT : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h'.src h'.sorts).Triv)
    (hT' : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h'.src'_eq
      h'.sorts').Triv)
    {x : Nat} {U' s' Z' : Word} {E₀ : List Event} {e₀ : Ev3}
    (hc : m.cells P = [e₀.shift ([] : List Event).length U'.length])
    (he : ev3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P)
      (e₀.shift ([] : List Event).length U'.length))
    (hFc : seqApply P (seqApply P w (flat (hs.take m.j))) (m.canon P) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)))
    (hU' : wEnd P a U' = some x) (hs' : wEnd P x s' = some b) (hZ' : wEnd P x Z' = some b)
    (hW : seqApply P (seqApply P w (flat (hs.take m.j))) [] = U' ++ s' ++ [])
    (h₀ : ev3OK P x b s' E₀ e₀) (hZ₀ : seqApply P s' E₀ = Z')
    (hEb : m.canon P = [] ++ (shiftEvs U'.length E₀ ++ []))
    (hpost : seqOK P a b (U' ++ Z' ++ []) [])
    (hFZ : seqApply P (U' ++ Z' ++ []) [] =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)))
    (e₂ : flat (hs.drop (m.j + m.n)) = [])
    {W₀ X₀ Y₀ : G.obj a ⟶ G.obj b} {φ ψ : X₀ ⟶ Y₀} {Θ'' : φ ⟶ ψ}
    (hΘ : GConj (G.evalW a U' x hU' ⊴₃ G.evalEv3 h₀ hZ₀) Θ'') {A' : W₀ ⟶ X₀}
    (hA : EqConj (G.evalSeqTo a b w _ (flat (hs.take m.j)) h'.ok₁ rfl) A') :
    GConj (G.mstepVal s h hF) (A' ⊲ Θ'') := by
  have hM : GConj (G.mergeMid h') (G.evalW a U' x hU' ⊴₃ G.evalEv3 h₀ hZ₀) :=
    (GConj.of_eqConj (G.mergeMid_cell h' hT hT' hc he hFc)).trans
      ((G.evalEv3_lift (Gens2S.nilOK (seqOK.src_end P h'.okX)) hW hU' hs' hZ' hpost hFZ h₀ hZ₀ hEb he
        hFc).trans (GConj.whiskR_triv _ ⟨(G.evalW_append U' Z' hU' (Gens2G.wEnd_cat hU' hZ')).symm.trans
          (G.evalW_congr (by simpa [seqApply] using hFZ) _ _),
          by rw [G.evalSeqTo_nil_of rfl]; simp⟩))
  have r : G.evalW a U' x hU' ≫ G.evalW x Z' b hZ' = G.evalW a (seqApply P
      (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n))) b
      (seqOK.src_end P h'.ok₂) :=
    (G.evalW_append U' Z' hU' (Gens2G.wEnd_cat hU' hZ')).symm.trans
      (G.evalW_congr (by simpa [seqApply] using hFZ) _ _)
  have hB : ∀ h₂ hF₂, EqConj (G.evalSeqTo a b (seqApply P (seqApply P w (flat (hs.take m.j)))
      (flat ((hs.drop m.j).take m.n))) F (flat (hs.drop (m.j + m.n))) h₂ hF₂)
      (eqToHom (rfl : G.evalW a U' x hU' ≫ G.evalW x Z' b hZ' = _)) := by
    intro h₂ hF₂
    rw [G.evalSeqTo_nil_of e₂]
    exact (EqConj.eqToHom_id _).trans ((EqConj.id r.symm).trans (EqConj.eqToHom_id _).symm)
  have r₁ : G.evalW a (seqApply P w (flat (hs.take m.j))) b (seqOK.src_end P h'.okX) =
      G.evalW a U' x hU' ≫ G.evalW x s' b hs' :=
    (G.evalW_congr (by simpa [seqApply] using hW) _ _).trans
      (G.evalW_append U' s' hU' (Gens2G.wEnd_cat hU' hs'))
  refine (GConj.of_eqConj (G.mstepVal_single e h h' hF)).trans
    ((G.mergeVal_gconj_ctx h' hF (EqConj.comp_eqToHom _ r₁).symm hB hM).trans ?_)
  refine GConj.whiskL ((EqConj.comp_eqToHom _ r₁).trans hA) ?_
  exact (GConj.whiskR_eqToHom _ _).trans hΘ

/-- **A step of one merge cospan with one 3-cell, on all the heights**, the 3-cell acting
before events `Epost`: the 3-event whiskered by the word before it, then by the value of
`Epost`. -/
theorem cellStep_post {s : MStep} {m m' : MergeG} (e : s.segs = [(m, m')]) (h : s.OK P a b w hs)
    (h' : MCospOK P a b w hs m m') (hF : seqApply P w (flat hs) = F)
    (e₁ : flat (hs.take m.j) = []) (e₂ : flat (hs.drop (m.j + m.n)) = [])
    (hT : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h'.src h'.sorts).Triv)
    (hT' : (G.sortIso (a := a) (b := b) (seqApply P w (flat (hs.take m.j))) h'.src'_eq
      h'.sorts').Triv)
    {x : Nat} {U' s' Z' : Word} {E₀ Epost : List Event} {e₀ : Ev3}
    (hc : m.cells P = [e₀.shift ([] : List Event).length U'.length])
    (he : ev3OK P a b (seqApply P w (flat (hs.take m.j))) (m.canon P)
      (e₀.shift ([] : List Event).length U'.length))
    (hFc : seqApply P (seqApply P w (flat (hs.take m.j))) (m.canon P) =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n)))
    (hU' : wEnd P a U' = some x) (hs' : wEnd P x s' = some b) (hZ' : wEnd P x Z' = some b)
    (hW : seqApply P (seqApply P w (flat (hs.take m.j))) [] = U' ++ s' ++ [])
    (h₀ : ev3OK P x b s' E₀ e₀) (hZ₀ : seqApply P s' E₀ = Z')
    (hEb : m.canon P = [] ++ (shiftEvs U'.length E₀ ++ Epost))
    (hpost : seqOK P a b (U' ++ Z' ++ []) Epost)
    (hFZ : seqApply P (U' ++ Z' ++ []) Epost =
      seqApply P (seqApply P w (flat (hs.take m.j))) (flat ((hs.drop m.j).take m.n))) :
    GConj (G.mstepVal s h hF) ((G.evalW a U' x hU' ⊴₃ G.evalEv3 h₀ hZ₀) ⊳
        (eqToHom ((G.evalW_append U' Z' hU' (Gens2G.wEnd_cat hU' hZ')).symm.trans
          (G.evalW_congr (by simp) _ _)) ≫ G.evalSeqTo a b _ _ Epost hpost hFZ)) :=
  (GConj.of_eqConj (G.mstepVal_single e h h' hF)).trans
    ((G.mergeVal_gconj h' hF e₁ e₂).trans
      ((GConj.of_eqConj (G.mergeMid_cell h' hT hT' hc he hFc)).trans
        (G.evalEv3_lift (Gens2S.nilOK (seqOK.src_end P h'.okX)) hW hU' hs' hZ' hpost hFZ h₀ hZ₀
          hEb he hFc)))

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem evalSeqTo_eqConj {W F F' : Word} {es es' : List Event} (e : es = es')
    (h : seqOK P a b W es) (h' : seqOK P a b W es') (hF : seqApply P W es = F)
    (hF' : seqApply P W es' = F') :
    EqConj (G.evalSeqTo a b W F es h hF) (G.evalSeqTo a b W F' es' h' hF') := by
  subst e
  obtain rfl : F = F' := hF.symm.trans hF'
  exact EqConj.refl _

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
theorem evalSeqTo_eqConjW {W W' F F' : Word} {es es' : List Event} (hW : W = W') (e : es = es')
    (h : seqOK P a b W es) (h' : seqOK P a b W' es') (hF : seqApply P W es = F)
    (hF' : seqApply P W' es' = F') :
    EqConj (G.evalSeqTo a b W F es h hF) (G.evalSeqTo a b W' F' es' h' hF') := by
  subst hW; exact G.evalSeqTo_eqConj e h h' hF hF'

/-! ## A 3-cell through a contraction -/

section Thru

variable {i₁ i₂ i₃ : Nat} {S T s₂ t₂ : Diag 1} (hst₁ : bd2 P .cell i₁ = some (S, T))
  (hst₂ : bd2 P .cell i₂ = some (s₂, t₂)) {U R Z : Word} {x y k : Nat}
  (hU : wEnd P a U = some x) (hx : S.src.gen.id = x) (hS : wEnd P x S.cospans = some y)
  (hT : wEnd P x T.cospans = some y) (hL : seqOK P y b R [(k, i₂)])
  (hZ : seqApply P R [(k, i₂)] = Z) (hL' : seqOK P y b R [(k, i₃)])
  (hZ' : seqApply P R [(k, i₃)] = Z) {e₀ : Ev3} (h₀ : ev3OK P y b R [(k, i₂)] e₀)
  (hap : ev3Apply P [(k, i₂)] e₀ = [(k, i₃)])

/-- The 3-cell on the word after the block: the 3-event, ending at its declared event. -/
noncomputable def thruΦ : G.evalSeqTo y b R Z [(k, i₂)] hL hZ ⟶
    G.evalSeqTo y b R Z [(k, i₃)] hL' hZ' :=
  G.evalEv3 h₀ hZ ≫ eqToHom (G.evalSeqTo_congr hap _ _ _ _)

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
include hap in
theorem thruΦ_gconj (V : Word) (hV : wEnd P a V = some y) :
    GConj (G.evalW a V y hV ⊴₃ G.evalEv3 h₀ hZ)
      (G.liftL hV hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)) :=
  ((GConj.wl₃_comp_eqToHom _ _ _).symm).trans (G.liftL_gconj hV hL hZ hL' hZ' _).symm

include hap in
/-- **The 3-cell first, then the contraction**: the source of the naturality of the block
interchanger (`Gens2S.blkNat`) in the 3-cell. -/
theorem thru_src {s₃ t₃ : Diag 1} (hst₃ : bd2 P .cell i₃ = some (s₃, t₃))
    {hs : List (List Event)} (hE : seqOK P a b (U ++ S.cospans ++ R) (flat hs))
    (hF : seqApply P (U ++ S.cospans ++ R) (flat hs) = U ++ T.cospans ++ Z) {σ₁ σ₂ : MStep}
    (hσ : Steps3OK P a b (U ++ S.cospans ++ R) hs [σ₁, σ₂])
    -- the 3-cell step
    {m₁ m₁' : MergeG} (e₁ : σ₁.segs = [(m₁, m₁')])
    (h₁ : MCospOK P a b (U ++ S.cospans ++ R) hs m₁ m₁') {p₁ p₁' : KEv}
    (hK₁ : m₁.srcK P = [p₁]) (hK₁' : m₁'.srcK P = [p₁'])
    (hc₁ : m₁.cells P = [e₀.shift ([] : List Event).length (U ++ T.cospans).length])
    (hb₁ : flat (hs.take m₁.j) = [(U.length, i₁)])
    (ha₁ : flat (hs.drop (m₁.j + m₁.n)) = [])
    (hW₁ : seqApply P (seqApply P (U ++ S.cospans ++ R) (flat (hs.take m₁.j))) [] =
      U ++ T.cospans ++ R ++ [])
    (hEb₁ : m₁.canon P = [] ++ (shiftEvs (U ++ T.cospans).length [(k, i₂)] ++ []))
    (hpost₁ : seqOK P a b (U ++ T.cospans ++ Z ++ []) [])
    (hFZ₁ : seqApply P (U ++ T.cospans ++ Z ++ []) [] =
      seqApply P (seqApply P (U ++ S.cospans ++ R) (flat (hs.take m₁.j)))
        (flat ((hs.drop m₁.j).take m₁.n)))
    -- the contraction
    {m₂ m₂' : MergeG} (e₂ : σ₂.segs = [(m₂, m₂')])
    (h₂ : MCospOK P a b (U ++ S.cospans ++ R) (σ₁.next P hs) m₂ m₂') {kx ky : Nat}
    (hb₂ : flat ((σ₁.next P hs).take m₂.j) = [])
    (ha₂ : flat ((σ₁.next P hs).drop (m₂.j + m₂.n)) = []) (hxy : ¬ ky ≤ kx)
    (hK₂ : m₂.srcK P = [((U.length, i₁), kx), ((U.length + T.cospans.length + k, i₃), ky)])
    (hc₂ : m₂.cells P = []) {q₁ q₂ : KEv} (hK₂' : m₂'.srcK P = [q₁, q₂]) (hq : q₂.2 ≤ q₁.2)
    (hW₂ : seqApply P (U ++ S.cospans ++ R) (flat ((σ₁.next P hs).take m₂.j)) =
      U ++ S.cospans ++ R)
    (hFZ₂ : seqApply P (seqApply P (U ++ S.cospans ++ R) (flat ((σ₁.next P hs).take m₂.j)))
      (flat (((σ₁.next P hs).drop m₂.j).take m₂.n)) = U ++ T.cospans ++ Z) :
    EqConj (G.evalSteps hs hE hF [σ₁, σ₂] hσ)
      (homSrc (G.blkNat hst₁ hU hx hS hT hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)).hom) := by
  dsimp only [homSrc]
  rw [G.evalSteps_cons, G.evalSteps_cons]
  have hU' := Gens2G.wEnd_cat hU hT
  have hsA : GConj (G.mstepVal σ₁ hσ.1.1 hF) _ :=
    G.cellStep_pre e₁ hσ.1.1 h₁ hF (G.sortIso_triv_single h₁.src h₁.sorts hK₁)
      (G.sortIso_triv_single h₁.src'_eq h₁.sorts' hK₁') hc₁ ((hc₁ ▸ h₁.cells).1)
      (((G.sortIso (a := a) (b := b) _ h₁.src h₁.sorts).tgt h₁.okX).trans rfl)
      hU' (seqOK.src_end P hL) (Gens2G.tgtZ hL hZ) hW₁ h₀ hZ hEb₁ hpost₁ hFZ₁ ha₁
      (G.thruΦ_gconj hL hZ hL' hZ' h₀ hap _ hU')
      (G.evalSeqTo_eqConj hb₁ _ (Gens2G.single_ok hst₁ hU hx hS hT (seqOK.src_end P hL)) _
        (Gens2G.single_tgt hst₁))
  have hsB : GConj (G.mstepVal σ₂ hσ.2.1.1 (hσ.1.1.next_tgt.trans hF)) _ :=
    G.ctrStep_blk e₂ hσ.2.1.1 h₂ _ hb₂ ha₂ hst₁ hst₃ hU hx hS hT hL' hZ' rfl rfl hxy hK₂ hc₂
      hK₂' hq hW₂ hFZ₂
  refine EqConj.comp_conj (GConj.eqConj hsA) ?_ _ _
  exact EqConj.comp_id_right _ (EqConj.refl _) |>.trans (GConj.eqConj hsB)

include hst₂ hap in
/-- **The contraction first, then the 3-cell**: the target of the naturality of the block
interchanger (`Gens2S.blkNat`) in the 3-cell. -/
theorem thru_tgt {hs : List (List Event)} (hE : seqOK P a b (U ++ S.cospans ++ R) (flat hs))
    (hF : seqApply P (U ++ S.cospans ++ R) (flat hs) = U ++ T.cospans ++ Z) {τ₁ τ₂ : MStep}
    (hτ : Steps3OK P a b (U ++ S.cospans ++ R) hs [τ₁, τ₂]) {Y₀ : _}
    (pY : G.evalSeqTo a b _ _ (flat (steps3Apply P hs [τ₁, τ₂])) (hτ.apply_ok hE)
      (hτ.apply_tgt.trans hF) = Y₀)
    -- the contraction
    {m₂ m₂' : MergeG} (e₂ : τ₁.segs = [(m₂, m₂')])
    (h₂ : MCospOK P a b (U ++ S.cospans ++ R) hs m₂ m₂') {kx ky : Nat}
    (hb₂ : flat (hs.take m₂.j) = []) (ha₂ : flat (hs.drop (m₂.j + m₂.n)) = []) (hxy : ¬ ky ≤ kx)
    (hK₂ : m₂.srcK P = [((U.length, i₁), kx), ((U.length + T.cospans.length + k, i₂), ky)])
    (hc₂ : m₂.cells P = []) {q₁ q₂ : KEv} (hK₂' : m₂'.srcK P = [q₁, q₂]) (hq : q₂.2 ≤ q₁.2)
    (hW₂ : seqApply P (U ++ S.cospans ++ R) (flat (hs.take m₂.j)) = U ++ S.cospans ++ R)
    (hFZ₂ : seqApply P (seqApply P (U ++ S.cospans ++ R) (flat (hs.take m₂.j)))
      (flat ((hs.drop m₂.j).take m₂.n)) = U ++ T.cospans ++ Z)
    -- the 3-cell step
    {m₁ m₁' : MergeG} (e₁ : τ₂.segs = [(m₁, m₁')])
    (h₁ : MCospOK P a b (U ++ S.cospans ++ R) (τ₁.next P hs) m₁ m₁') {p₁ p₂ p₁' p₂' : KEv}
    (hK₁ : m₁.srcK P = [p₁, p₂]) (hp : p₂.2 ≤ p₁.2) (hK₁' : m₁'.srcK P = [p₁', p₂'])
    (hp' : p₂'.2 ≤ p₁'.2)
    (hc₁ : m₁.cells P = [e₀.shift ([] : List Event).length (U ++ S.cospans).length])
    (hb₁ : flat ((τ₁.next P hs).take m₁.j) = [])
    (ha₁ : flat ((τ₁.next P hs).drop (m₁.j + m₁.n)) = [])
    (hW₁ : seqApply P (seqApply P (U ++ S.cospans ++ R) (flat ((τ₁.next P hs).take m₁.j))) [] =
      U ++ S.cospans ++ R ++ [])
    (hEb₁ : m₁.canon P = [] ++ (shiftEvs (U ++ S.cospans).length [(k, i₂)] ++ [(U.length, i₁)]))
    (hpost₁ : seqOK P a b (U ++ S.cospans ++ Z ++ []) [(U.length, i₁)])
    (hFZ₁ : seqApply P (U ++ S.cospans ++ Z ++ []) [(U.length, i₁)] =
      seqApply P (seqApply P (U ++ S.cospans ++ R) (flat ((τ₁.next P hs).take m₁.j)))
        (flat (((τ₁.next P hs).drop m₁.j).take m₁.n))) :
    EqConj (G.evalSteps hs hE hF [τ₁, τ₂] hτ ≫ eqToHom pY)
      (homTgt (G.blkNat hst₁ hU hx hS hT hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)).hom) := by
  dsimp only [homTgt]
  refine (EqConj.comp_eqToHom _ _).trans ?_
  rw [G.evalSteps_cons, G.evalSteps_cons]
  have hsA : GConj (G.mstepVal τ₁ hτ.1.1 hF) _ :=
    G.ctrStep_blk e₂ hτ.1.1 h₂ _ hb₂ ha₂ hst₁ hst₂ hU hx hS hT hL hZ rfl rfl hxy hK₂ hc₂
      hK₂' hq hW₂ hFZ₂
  have hU' := Gens2G.wEnd_cat hU hS
  have hsB : GConj (G.mstepVal τ₂ hτ.2.1.1 (hτ.1.1.next_tgt.trans hF)) _ :=
    G.cellStep_post e₁ hτ.2.1.1 h₁ _ hb₁ ha₁ (G.sortIso_triv h₁.src h₁.sorts hK₁ hp)
      (G.sortIso_triv h₁.src'_eq h₁.sorts' hK₁' hp') hc₁ ((hc₁ ▸ h₁.cells).1)
      (((G.sortIso (a := a) (b := b) _ h₁.src h₁.sorts).tgt h₁.okX).trans rfl)
      hU' (seqOK.src_end P hL) (Gens2G.tgtZ hL hZ) hW₁ h₀ hZ hEb₁ hpost₁ hFZ₁
  refine EqConj.comp_conj' (GConj.eqConj hsA) ?_ _ _
  refine EqConj.comp_id_right _ (EqConj.refl _) |>.trans (GConj.eqConj ?_)
  refine hsB.trans (GConj.whiskR ?_ (G.thruΦ_gconj hL hZ hL' hZ' h₀ hap _ hU'))
  exact (EqConj.eqToHom_comp _ _).trans (G.evalSeqTo_eqConjW (by simp) rfl _ _ _ _)

/-- **The value of a 3-cell through a contraction**, on all the heights: the naturality of the
block interchanger in the 3-cell (`Gens2S.blkNat`), between the value of the 3-cell step then
the contraction and the value of the contraction then the 3-cell step, given that the two lists
of steps are these values up to transports (`thru_src`, `thru_tgt`). -/
noncomputable def thruVal {hs : List (List Event)} (hE : seqOK P a b (U ++ S.cospans ++ R) (flat hs))
    (hF : seqApply P (U ++ S.cospans ++ R) (flat hs) = U ++ T.cospans ++ Z) {σ τ : List MStep}
    (hσ : Steps3OK P a b (U ++ S.cospans ++ R) hs σ) (hτ : Steps3OK P a b (U ++ S.cospans ++ R) hs τ)
    (pY : G.evalSeqTo a b _ _ (flat (steps3Apply P hs τ)) (hτ.apply_ok hE)
      (hτ.apply_tgt.trans hF) = G.evalSeqTo a b _ _ (flat (steps3Apply P hs σ)) (hσ.apply_ok hE)
      (hσ.apply_tgt.trans hF))
    (i₁ : EqConj (G.evalSteps hs hE hF σ hσ)
      (homSrc (G.blkNat hst₁ hU hx hS hT hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)).hom))
    (i₂ : EqConj (G.evalSteps hs hE hF τ hτ ≫ eqToHom pY)
      (homTgt (G.blkNat hst₁ hU hx hS hT hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)).hom)) :
    G.evalSteps hs hE hF σ hσ ⟶ G.evalSteps hs hE hF τ hτ ≫ eqToHom pY :=
  conj₄ i₁ i₂ (G.blkNat hst₁ hU hx hS hT hL hZ hL' hZ' (G.thruΦ hL hZ hL' hZ' h₀ hap)).hom

end Thru

end Gens3S

end Diagram.Internal.Eval
