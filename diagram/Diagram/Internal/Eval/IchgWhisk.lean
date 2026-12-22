module

public import Diagram.Internal.Eval.GSortS
public import Diagram.Internal.Eval.Ev3Whisker

/-!
# Diagram.Internal.Eval.IchgWhisk — the interchanger whiskered by 1-cells (PLAN §7.1 K1, `n = 4`)

The interchanger `ι` of a `GraySesquiI` whiskered on the left by a 1-cell is the interchanger
of the whiskered 2-cell (`wl₃_ι`); whiskering on the right is strict. On event lists: the
interchanger of two disjoint events of a block, in the context of words `U'` and `V'`, is the
interchanger of the shifted events in the larger word (`Gens2S.ichgIn_whisk`). This is what makes
reorderings, and so the values of contractions and merge cospans, commute with whiskering.

* `gray_conj_of_eq_id`, `gray_solve`: transports around a 2-cell of a Gray category.
* `ι_hom_congr`, `ι_conj`, `ι_wl`: the interchanger of equal, transported and whiskered 2-cells.
* `ichgShape`, `ichgIn_whiskAbs`: the interchanger in context, whiskered, abstractly.
* `Five.whisk`: the cut of a whiskered word around two shifted events.
* `Gens2S.ichgIn_whisk`: the values.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

section Solve
variable {C : Type*} [Category C] [GrayCategory C]

/-- Whiskering on both sides by 1-cells that equal identities. -/
theorem gray_conj_of_eq_id {X Y : C} {ρ σ : X ⟶ Y} (R : ρ ⟶ σ) {I : X ⟶ X} (hI : I = 𝟙 X)
    {J : Y ⟶ Y} (hJ : J = 𝟙 Y) :
    I ⊲ R ⊳ J = eqToHom (by rw [hI, hJ]; simp) ≫ R ≫ eqToHom (by rw [hI, hJ]; simp) := by
  subst hI hJ
  simp only [GrayCategory.id_whiskerLeft, GrayCategory.whiskerRight_id, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- A 2-cell between transported 1-cells, solved for the inner 2-cell. -/
theorem gray_solve {X Y X' Y' : C} {l m : X ⟶ Y} {ρ σ : X' ⟶ Y'} (L : l ⟶ m) (R : ρ ⟶ σ)
    (q₁ : X = X') (q₂ : Y' = Y) (p₁ : l = eqToHom q₁ ≫ ρ ≫ eqToHom q₂)
    (p₂ : eqToHom q₁ ≫ σ ≫ eqToHom q₂ = m)
    (h : L = eqToHom p₁ ≫ (eqToHom q₁ ⊲ R ⊳ eqToHom q₂) ≫ eqToHom p₂) :
    ∃ r u, R = eqToHom r ≫ (eqToHom q₁.symm ⊲ L ⊳ eqToHom q₂.symm) ≫ eqToHom u := by
  subst q₁ q₂ h p₁ p₂
  refine ⟨?r, ?u, ?_⟩
  case r => simp
  case u => simp
  rw [gray_conj_of_eq_id _ (eqToHom_refl _ _) (eqToHom_refl _ _),
    gray_conj_of_eq_id _ (eqToHom_refl _ _) (eqToHom_refl _ _)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  simp

/-- Transports at the ends of a whiskered 2-cell, pulled out. -/
theorem gray_conj_whisk {P Q R S : C} (A : P ⟶ Q) {φ φ' ψ ψ' : Q ⟶ R} (Θ : φ' ⟶ ψ')
    (k₀ : φ = φ') (k₁ : ψ' = ψ) (K : R ⟶ S) :
    A ⊲ ((eqToHom k₀ ≫ Θ ≫ eqToHom k₁) ⊳ K) =
      eqToHom (by rw [k₀]) ≫ A ⊲ (Θ ⊳ K) ≫ eqToHom (by rw [k₁]) := by
  subst k₀ k₁; simp

end Solve

/-- Transports around transports around a morphism, exchanged. -/
theorem eqToHom_conj_conj {D : Type*} [Category D] {X Y X' Y' X'' Y'' Xe Ye : D}
    (Z : X'' ⟶ Y'') (a : X = X') (b : X' = X'') (c : Y'' = Y') (d : Y' = Y) (e : Xe = X'')
    (f : Y'' = Ye) :
    eqToHom a ≫ (eqToHom b ≫ Z ≫ eqToHom c) ≫ eqToHom d =
      eqToHom (a.trans (b.trans e.symm)) ≫ (eqToHom e ≫ Z ≫ eqToHom f) ≫
        eqToHom ((f.symm.trans c).trans d) := by
  subst a b c d e; simp

section Sesqui

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] [GraySesquiI.{w₄, w₃, w₂, v} B]

theorem ι_hom_congr {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {α₁ α₂ : f ⟶ f'} (e : α₁ = α₂)
    (β : g ⟶ g') :
    (ι α₁ β).hom = eqToHom (by rw [e]) ≫ (ι α₂ β).hom ≫ eqToHom (by rw [e]) := by
  subst e; simp

/-- The interchanger of a transported 2-cell. -/
theorem ι_conj {a b c : B} {f f' f₀ f₀' : a ⟶ b} {g g' : b ⟶ c} (p : f = f₀) (α : f₀ ⟶ f₀')
    (q : f₀' = f') (β : g ⟶ g') :
    ∃ r u, (ι (eqToHom p ≫ α ≫ eqToHom q) β).hom = eqToHom r ≫
      (eqToHom (congrArg (· ≫ g) p) ⊲ (ι α β).hom ⊳ eqToHom (congrArg (· ≫ g') q)) ≫
        eqToHom u := by
  subst p q
  refine ⟨?r, ?u, ?_⟩
  case r => simp
  case u => simp
  rw [ι_hom_congr (show eqToHom rfl ≫ α ≫ eqToHom rfl = α by simp),
    gray_conj_of_eq_id _ (eqToHom_refl _ _) (eqToHom_refl _ _)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `wl₃_ι`, solved for the interchanger of the whiskered 2-cell. -/
theorem ι_wl {z a b c : B} (h : z ⟶ a) {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f')
    (β : g ⟶ g') :
    ∃ r u, (ι (h ⊴ α) β).hom = eqToHom r ≫
      (eqToHom (Category.assoc h f g) ⊲ (h ⊴₃ (ι α β).hom) ⊳
        eqToHom (Category.assoc h f' g').symm) ≫ eqToHom u :=
  gray_solve _ _ _ _ _ _ (wl₃_ι h α β)


/-- The interchanger of `(U ⊴ η) ⊵ M` and `θ`, whiskered by `V`, between transported ends. -/
abbrev ichgShape {a x y z t b : B} (U : a ⟶ x) {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁) (M : y ⟶ z)
    {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) (V : t ⟶ b) {X Y : a ⟶ b}
    (w₀ : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (w₁ : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y) :
    eqToHom w₀ ≫ (((U ⊴ η) ⊵ M) ⊵ S₂ ≫ ((U ≫ T₁) ≫ M) ⊴ θ) ⊵ V ≫ eqToHom w₁ ⟶
      eqToHom w₀ ≫ (((U ≫ S₁) ≫ M) ⊴ θ ≫ ((U ⊴ η) ⊵ M) ⊵ T₂) ⊵ V ≫ eqToHom w₁ :=
  eqToHom w₀ ⊲ ((ι ((U ⊴ η) ⊵ M) θ).hom ⊵₃ V ⊳ eqToHom w₁)

/-- The interchanger in context, whiskered, without the transports at its ends. -/
theorem ichgIn_whiskAbs₀ {a' a x y z t b b' : B} (U' : a' ⟶ a) (U : a ⟶ x) {S₁ T₁ : x ⟶ y}
    (η : S₁ ⟶ T₁) (M : y ⟶ z) {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) (V : t ⟶ b) (V' : b ⟶ b')
    {X Y : a ⟶ b} (w₀ : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (w₁ : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y)
    {W₀ : a ⟶ b} (A : W₀ ⟶ X) (pA : W₀ = X) (hA : A = eqToHom pA) {Z : a ⟶ b} (R : Y ⟶ Z)
    {Ub : a' ⟶ x} (hUb : Ub = U' ≫ U) {Vb : t ⟶ b'} (hVb : Vb = V ≫ V')
    {Xb Yb : a' ⟶ b'} (w₀b : Xb = (((Ub ≫ S₁) ≫ M) ≫ S₂) ≫ Vb)
    (w₁b : (((Ub ≫ T₁) ≫ M) ≫ T₂) ≫ Vb = Yb)
    {W₀b : a' ⟶ b'} (Ab : W₀b ⟶ Xb) (pAb : W₀b = Xb) (hAb : Ab = eqToHom pAb)
    {Zb : a' ⟶ b'} (Rb : Yb ⟶ Zb) (c₁ : Yb = (U' ≫ Y) ≫ V') (c₂ : (U' ≫ Z) ≫ V' = Zb)
    (hR : Rb = eqToHom c₁ ≫ (U' ⊴ R) ⊵ V' ≫ eqToHom c₂)
    {N N' : a' ⟶ b'} (Ao : W₀b ⟶ N) (pAo : W₀b = N) (hAo : Ao = eqToHom pAo)
    (e₁ : N = (U' ≫ W₀) ≫ V') (e₂ : (U' ≫ Z) ≫ V' = N') (Bo : N' ⟶ Zb) (pBo : N' = Zb)
    (hBo : Bo = eqToHom pBo) :
    ∃ p q, Ab ⊲ (ichgShape Ub η M θ Vb w₀b w₁b ⊳ Rb) =
      eqToHom p ≫ cx Ao e₁ e₂ Bo (A ⊲ (ichgShape U η M θ V w₀ w₁ ⊳ R)) ≫ eqToHom q := by
  subst hUb hVb
  subst hA hAb hAo hBo hR pA pAb pAo pBo w₀ w₁ w₀b
  refine ⟨?p, ?q, ?_⟩
  case p => simp [comp_wl, wassoc, comp_wr, wr_comp, wl_comp]
  case q => simp [comp_wl, wassoc, comp_wr, wr_comp, wl_comp]
  have hα : ((U' ≫ U) ⊴ η) ⊵ M =
      eqToHom (by simp : ((U' ≫ U) ≫ S₁) ≫ M = U' ≫ ((U ≫ S₁) ≫ M)) ≫ U' ⊴ ((U ⊴ η) ⊵ M) ≫
        eqToHom (by simp : U' ≫ ((U ≫ T₁) ≫ M) = ((U' ≫ U) ≫ T₁) ≫ M) := by
    simp [comp_wl, wassoc, comp_wr]
  unfold ichgShape cx
  rw [ι_hom_congr hα]
  obtain ⟨r₁, u₁, h₁⟩ := ι_conj (by simp : ((U' ≫ U) ≫ S₁) ≫ M = U' ≫ ((U ≫ S₁) ≫ M))
    (U' ⊴ ((U ⊴ η) ⊵ M)) (by simp : U' ≫ ((U ≫ T₁) ≫ M) = ((U' ≫ U) ≫ T₁) ≫ M) θ
  rw [h₁]
  obtain ⟨r₂, u₂, h₂⟩ := ι_wl U' ((U ⊴ η) ⊵ M) θ
  rw [h₂]
  simp only [eqToHom_refl, GrayCategory.whiskerRight_id, GrayCategory.id_whiskerLeft,
    wr₃_comp, wassoc₃, wl₃_whiskerRight, wr₃_whiskerLeft,
    wr₃_whiskerRight, wl₃_comp, comp_wr₃, sesqui_wl₃_eqToHom, sesqui_eqToHom_wr₃,
    GrayCategory.whiskerLeft_comp, GrayCategory.comp_whiskerRight, gray_whiskerLeft_whiskerLeft,
    gray_whiskerRight_whiskerRight, GrayCategory.whisker_assoc, gray_whiskerLeft_eqToHom,
    gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  apply gray_whisk_cancel
  · simp
  · simp

/-- **The interchanger in context, whiskered**, abstractly: the interchanger of `(U ⊴ η) ⊵ M`
and `θ` whiskered by `V`, between the transports `k₀` and `k₁`, after `A` and before `R`, in the
context of `U'` and `V'`, is the interchanger of `((U' ≫ U) ⊴ η) ⊵ M` and `θ` whiskered by
`V ≫ V'`, after and before the whiskered `A` and `R`, up to transports. -/
theorem ichgIn_whiskAbs {a' a x y z t b b' : B} (U' : a' ⟶ a) (U : a ⟶ x) {S₁ T₁ : x ⟶ y}
    (η : S₁ ⟶ T₁) (M : y ⟶ z) {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) (V : t ⟶ b) (V' : b ⟶ b')
    {X Y : a ⟶ b} (w₀ : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (w₁ : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y)
    {Q₀ Q₁ : X ⟶ Y}
    (k₀ : Q₀ = eqToHom w₀ ≫ (((U ⊴ η) ⊵ M) ⊵ S₂ ≫ ((U ≫ T₁) ≫ M) ⊴ θ) ⊵ V ≫ eqToHom w₁)
    (k₁ : eqToHom w₀ ≫ (((U ≫ S₁) ≫ M) ⊴ θ ≫ ((U ⊴ η) ⊵ M) ⊵ T₂) ⊵ V ≫ eqToHom w₁ = Q₁)
    {W₀ : a ⟶ b} (A : W₀ ⟶ X) (pA : W₀ = X) (hA : A = eqToHom pA) {Z : a ⟶ b} (R : Y ⟶ Z)
    {Ub : a' ⟶ x} (hUb : Ub = U' ≫ U) {Vb : t ⟶ b'} (hVb : Vb = V ≫ V')
    {Xb Yb : a' ⟶ b'} (w₀b : Xb = (((Ub ≫ S₁) ≫ M) ≫ S₂) ≫ Vb)
    (w₁b : (((Ub ≫ T₁) ≫ M) ≫ T₂) ≫ Vb = Yb) {Q₀b Q₁b : Xb ⟶ Yb}
    (k₀b : Q₀b = eqToHom w₀b ≫ (((Ub ⊴ η) ⊵ M) ⊵ S₂ ≫ ((Ub ≫ T₁) ≫ M) ⊴ θ) ⊵ Vb ≫ eqToHom w₁b)
    (k₁b : eqToHom w₀b ≫ (((Ub ≫ S₁) ≫ M) ⊴ θ ≫ ((Ub ⊴ η) ⊵ M) ⊵ T₂) ⊵ Vb ≫ eqToHom w₁b = Q₁b)
    {W₀b : a' ⟶ b'} (Ab : W₀b ⟶ Xb) (pAb : W₀b = Xb) (hAb : Ab = eqToHom pAb)
    {Zb : a' ⟶ b'} (Rb : Yb ⟶ Zb) (c₁ : Yb = (U' ≫ Y) ≫ V') (c₂ : (U' ≫ Z) ≫ V' = Zb)
    (hR : Rb = eqToHom c₁ ≫ (U' ⊴ R) ⊵ V' ≫ eqToHom c₂)
    {N N' : a' ⟶ b'} (Ao : W₀b ⟶ N) (pAo : W₀b = N) (hAo : Ao = eqToHom pAo)
    (e₁ : N = (U' ≫ W₀) ≫ V') (e₂ : (U' ≫ Z) ≫ V' = N') (Bo : N' ⟶ Zb) (pBo : N' = Zb)
    (hBo : Bo = eqToHom pBo) :
    ∃ p q, Ab ⊲ ((eqToHom k₀b ≫ ichgShape Ub η M θ Vb w₀b w₁b ≫ eqToHom k₁b) ⊳ Rb) =
      eqToHom p ≫
        cx Ao e₁ e₂ Bo (A ⊲ ((eqToHom k₀ ≫ ichgShape U η M θ V w₀ w₁ ≫ eqToHom k₁) ⊳ R)) ≫
        eqToHom q := by
  obtain ⟨p, q, h⟩ := ichgIn_whiskAbs₀ U' U η M θ V V' w₀ w₁ A pA hA R hUb hVb w₀b w₁b Ab pAb
    hAb Rb c₁ c₂ hR Ao pAo hAo e₁ e₂ Bo pBo hBo
  rw [gray_conj_whisk, gray_conj_whisk, cx_comp', cx_comp', cx_eqToHom, cx_eqToHom, h]
  exact ⟨_, _, eqToHom_conj_conj _ _ _ _ _ _ _⟩

/-- `ichgIn_whiskAbs` between further transports. -/
theorem ichgIn_whiskAbs' {a' a x y z t b b' : B} (U' : a' ⟶ a) (U : a ⟶ x) {S₁ T₁ : x ⟶ y}
    (η : S₁ ⟶ T₁) (M : y ⟶ z) {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) (V : t ⟶ b) (V' : b ⟶ b')
    {X Y : a ⟶ b} (w₀ : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (w₁ : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y)
    {Q₀ Q₁ : X ⟶ Y}
    (k₀ : Q₀ = eqToHom w₀ ≫ (((U ⊴ η) ⊵ M) ⊵ S₂ ≫ ((U ≫ T₁) ≫ M) ⊴ θ) ⊵ V ≫ eqToHom w₁)
    (k₁ : eqToHom w₀ ≫ (((U ≫ S₁) ≫ M) ⊴ θ ≫ ((U ⊴ η) ⊵ M) ⊵ T₂) ⊵ V ≫ eqToHom w₁ = Q₁)
    {W₀ : a ⟶ b} (A : W₀ ⟶ X) (pA : W₀ = X) (hA : A = eqToHom pA) {Z : a ⟶ b} (R : Y ⟶ Z)
    {Ub : a' ⟶ x} (hUb : Ub = U' ≫ U) {Vb : t ⟶ b'} (hVb : Vb = V ≫ V')
    {Xb Yb : a' ⟶ b'} (w₀b : Xb = (((Ub ≫ S₁) ≫ M) ≫ S₂) ≫ Vb)
    (w₁b : (((Ub ≫ T₁) ≫ M) ≫ T₂) ≫ Vb = Yb) {Q₀b Q₁b : Xb ⟶ Yb}
    (k₀b : Q₀b = eqToHom w₀b ≫ (((Ub ⊴ η) ⊵ M) ⊵ S₂ ≫ ((Ub ≫ T₁) ≫ M) ⊴ θ) ⊵ Vb ≫ eqToHom w₁b)
    (k₁b : eqToHom w₀b ≫ (((Ub ≫ S₁) ≫ M) ⊴ θ ≫ ((Ub ⊴ η) ⊵ M) ⊵ T₂) ⊵ Vb ≫ eqToHom w₁b = Q₁b)
    {W₀b : a' ⟶ b'} (Ab : W₀b ⟶ Xb) (pAb : W₀b = Xb) (hAb : Ab = eqToHom pAb)
    {Zb : a' ⟶ b'} (Rb : Yb ⟶ Zb) (c₁ : Yb = (U' ≫ Y) ≫ V') (c₂ : (U' ≫ Z) ≫ V' = Zb)
    (hR : Rb = eqToHom c₁ ≫ (U' ⊴ R) ⊵ V' ≫ eqToHom c₂)
    {N N' : a' ⟶ b'} (Ao : W₀b ⟶ N) (pAo : W₀b = N) (hAo : Ao = eqToHom pAo)
    (e₁ : N = (U' ≫ W₀) ≫ V') (e₂ : (U' ≫ Z) ≫ V' = N') (Bo : N' ⟶ Zb) (pBo : N' = Zb)
    (hBo : Bo = eqToHom pBo) {L₀ L₁ : W₀b ⟶ Zb} {K₀ K₁ : W₀ ⟶ Z}
    (α : L₀ = Ab ≫ (Q₀b ≫ Rb)) (β : Ab ≫ (Q₁b ≫ Rb) = L₁)
    (α' : K₀ = A ≫ (Q₀ ≫ R)) (β' : A ≫ (Q₁ ≫ R) = K₁) :
    ∃ p q, eqToHom α ≫ Ab ⊲ ((eqToHom k₀b ≫ ichgShape Ub η M θ Vb w₀b w₁b ≫ eqToHom k₁b) ⊳ Rb) ≫
        eqToHom β =
      eqToHom p ≫
        cx Ao e₁ e₂ Bo (eqToHom α' ≫
          A ⊲ ((eqToHom k₀ ≫ ichgShape U η M θ V w₀ w₁ ≫ eqToHom k₁) ⊳ R) ≫ eqToHom β') ≫
        eqToHom q := by
  obtain ⟨p, q, h⟩ := ichgIn_whiskAbs U' U η M θ V V' w₀ w₁ k₀ k₁ A pA hA R hUb hVb w₀b w₁b
    k₀b k₁b Ab pAb hAb Rb c₁ c₂ hR Ao pAo hAo e₁ e₂ Bo pBo hBo
  rw [cx_comp', cx_comp', cx_eqToHom, cx_eqToHom, h]
  exact ⟨_, _, eqToHom_conj_conj _ _ _ _ _ _ _⟩

end Sesqui

/-! ## Whiskered cuts -/

namespace Five

variable {P : CheckedPres} {s₁ t₁ s₂ t₂ : Diag 1}

/-- **The cut of a whiskered word** around two shifted events: the prefix is whiskered by `U'`,
the suffix by `V'`, and the middle and the end points are those of the cut of the block. -/
theorem whisk {a b x y : Nat} {w wb U' V' : Word} (hU' : wEnd P a U' = some x)
    (hwb : wb = U' ++ w ++ V') (f : Five P x y w s₁ t₁ s₂ t₂) (fb : Five P a b wb s₁ t₁ s₂ t₂)
    (hl : fb.U.length = U'.length + f.U.length) (hm : fb.M.length = f.M.length) :
    fb.U = U' ++ f.U ∧ fb.M = f.M ∧ fb.V = f.V ++ V' ∧ fb.x = f.x ∧ fb.y = f.y ∧
      fb.z = f.z ∧ fb.t = f.t := by
  have e := fb.hw.symm.trans (hwb.trans (by rw [f.hw]))
  simp only [List.append_assoc] at e
  obtain ⟨hU, e⟩ := List.append_inj (s₁ := fb.U) (s₂ := U' ++ f.U) (by simpa using e)
    (by simp [hl])
  rw [List.append_cancel_left_eq] at e
  obtain ⟨hM, e⟩ := List.append_inj e hm
  rw [List.append_cancel_left_eq] at e
  have hx : fb.x = f.x := by
    have := fb.hU
    rw [hU, wEnd_append_of P _ hU', f.hU] at this
    exact (Option.some.inj this).symm
  have hy : fb.y = f.y := by
    have := fb.hs₁
    rw [hx, f.hs₁] at this
    exact (Option.some.inj this).symm
  have hz : fb.z = f.z := by
    have := fb.hM
    rw [hy, hM, f.hM] at this
    exact (Option.some.inj this).symm
  have ht : fb.t = f.t := by
    have := fb.hs₂
    rw [hz, f.hs₂] at this
    exact (Option.some.inj this).symm
  exact ⟨hU, hM, by simpa using e, hx, hy, hz, ht⟩

end Five

/-! ## The values -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  [GraySesquiI.{w₄, w₃, w₂, v} B] (G : Gens2S P B)
  {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

omit [GraySesquiI.{w₄, w₃, w₂, v} B] in
/-- Shifted events on a whiskered word: the whiskered value, between transports. -/
theorem evalSeqTo_whiskShift {a b x y : Nat} {U V W₂ Z W'' : Word} {E₂ : List Event}
    (hU : wEnd P a U = some x) (hV : wEnd P y V = some b) (hE₂ : seqOK P x y W₂ E₂)
    (hZ₂ : seqApply P W₂ E₂ = Z) (hZ : wEnd P x Z = some y) (hW'' : W'' = U ++ W₂ ++ V)
    (h'' : seqOK P a b W'' (shiftEvs U.length E₂))
    (hF'' : seqApply P W'' (shiftEvs U.length E₂) = U ++ Z ++ V)
    (c₁ : G.evalW a W'' b (seqOK.src_end P h'') =
      (G.evalW a U x hU ≫ G.evalW x W₂ y (seqOK.src_end P hE₂)) ≫ G.evalW y V b hV)
    (c₂ : (G.evalW a U x hU ≫ G.evalW x Z y hZ) ≫ G.evalW y V b hV =
      G.evalW a (U ++ Z ++ V) b (by rw [← hF'']; exact seqOK.tgt_end P h'')) :
    G.evalSeqTo a b W'' (U ++ Z ++ V) (shiftEvs U.length E₂) h'' hF'' = eqToHom c₁ ≫
      (G.evalW a U x hU ⊴ G.evalSeqTo x y W₂ Z E₂ hE₂ hZ₂) ⊵ G.evalW y V b hV ≫ eqToHom c₂ := by
  rw [G.evalSeqTo_shiftIn hU hV (Epost := []) (E'' := shiftEvs U.length E₂) (F := U ++ Z ++ V)
    hE₂ hZ₂ hZ (wEnd_append₃ P hU hZ hV) rfl hW'' (List.append_nil _).symm h'' hF'' c₁]
  rw [show G.evalSeqTo a b (U ++ Z ++ V) (U ++ Z ++ V) [] (wEnd_append₃ P hU hZ hV) rfl =
    eqToHom rfl from Category.id_comp _, eqToHom_trans]

/-- **The interchanger of two shifted events is the interchanger in context**: on a word
`U' w V'`, the interchanger of two disjoint events of the block `w`, shifted by `|U'|`, followed by
the shifted events `rest`, is the interchanger on `w` in the context of `U'` and `V'`. -/
theorem ichgIn_whisk {a b x y : Nat} {w U' V' F : Word} (hU' : wEnd P a U' = some x)
    (hV' : wEnd P y V' = some b) (f : Five P x y (seqApply P w []) s₁ t₁ s₂ t₂)
    (fb : Five P a b (seqApply P (U' ++ w ++ V') []) s₁ t₁ s₂ t₂)
    (hl : fb.U.length = U'.length + f.U.length)
    (hm : fb.M.length = f.M.length) (rest : List Event)
    (h : seqOK P x y w
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ rest)))
    (h' : seqOK P x y w
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ rest)))
    (hF : seqApply P w
      ([] ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ rest)) = F)
    (hF' : seqApply P w
      ([] ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ rest)) = F)
    (hb : seqOK P a b (U' ++ w ++ V') ([] ++ ([(fb.U.length, i₁),
      (fb.U.length + t₁.cospans.length + fb.M.length, i₂)] ++ shiftEvs U'.length rest)))
    (hb' : seqOK P a b (U' ++ w ++ V') ([] ++ ([(fb.U.length + s₁.cospans.length + fb.M.length, i₂),
      (fb.U.length, i₁)] ++ shiftEvs U'.length rest)))
    (hFb : seqApply P (U' ++ w ++ V') ([] ++ ([(fb.U.length, i₁),
      (fb.U.length + t₁.cospans.length + fb.M.length, i₂)] ++ shiftEvs U'.length rest)) =
        U' ++ F ++ V')
    (hFb' : seqApply P (U' ++ w ++ V') ([] ++ ([(fb.U.length + s₁.cospans.length + fb.M.length, i₂),
      (fb.U.length, i₁)] ++ shiftEvs U'.length rest)) = U' ++ F ++ V')
    (hs : wEnd P x w = some y) (hZ : wEnd P x F = some y) :
    ∃ p q, (G.ichgIn hst₁ hst₂ (E₁ := []) (E₂ := shiftEvs U'.length rest) fb hb hb' hFb hFb').hom =
      eqToHom p ≫
      G.ctx₃ (E₁ := []) (E₂ := []) (seqOK.src_end P hb) hU' hV' hs hZ rfl
        (show wEnd P a (U' ++ F ++ V') = some b from hFb ▸ seqOK.tgt_end P hb) rfl
        (G.ichgIn hst₁ hst₂ (E₁ := []) (E₂ := rest) f h h' hF hF').hom ≫ eqToHom q := by
  obtain ⟨hU, hM, hV, hx, hy, hz, ht⟩ := Five.whisk hU' rfl f fb hl hm
  rcases f with ⟨Uf, Mf, Vf, xf, yf, zf, tf, hwf, hUf, hsx₁, hs₁, ht₁, hMf, hsx₂, hs₂, ht₂, hVf⟩
  rcases fb with ⟨Ub, Mb, Vb, xb, yb, zb, tb, hwb', hUb, hsx₁', hs₁', ht₁', hMb, hsx₂', hs₂',
    ht₂', hVb⟩
  dsimp only at hU hM hV hx hy hz ht hl hm
  subst hU hM hV hx hy hz ht
  unfold ichgIn ichg
  dsimp only [Iso.trans_hom, eqToIso.hom, grayWLIso, grayWRIso, wr₃Iso]
  unfold ctx₃
  refine ichgIn_whiskAbs' (G.evalW a U' x hU') (G.evalW x Uf xb hUf) _ _ _ _ (G.evalW y V' b hV')
    ?_ ?_ ?_ ?_ _ ?_ ?hA _ ?hUb ?hVb ?_ ?_ ?_ ?_ _ ?_ ?hAb _ ?_ ?_ ?hR _ ?_ ?hAo ?_ ?_ _ ?_ ?hBo
    ?_ ?_ ?_ ?_
  all_goals try rfl
  case hA => exact Category.id_comp _
  case hAb => exact Category.id_comp _
  case hBo => exact Category.id_comp _
  case hUb => exact G.evalW_append _ _ hU' _
  case hVb => exact G.evalW_append _ _ hVf _
  case refine_4 => exact (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU' hZ hV' _).symm
  case refine_3 =>
    have h2 : wEnd P x (Uf ++ t₁.cospans) = some yb := by rw [wEnd_append_of P _ hUf]; exact ht₁
    have h3 : wEnd P x (Uf ++ t₁.cospans ++ Mb) = some zb := by
      rw [wEnd_append_of P _ h2]; exact hMf
    have h4 : wEnd P x (Uf ++ t₁.cospans ++ Mb ++ t₂.cospans) = some tb := by
      rw [wEnd_append_of P _ h3]; exact ht₂
    have h5 : wEnd P x (Uf ++ t₁.cospans ++ Mb ++ t₂.cospans ++ Vf) = some y := by
      rw [wEnd_append_of P _ h4]; exact hVf
    rw [G.evalW_congr (w' := U' ++ (Uf ++ t₁.cospans ++ Mb ++ t₂.cospans ++ Vf) ++ V') (by simp) _
      (wEnd_append₃ P hU' h5 hV'), G.evalW_append₃ _ _ _ hU' h5 hV', Category.assoc]
  case hR => exact G.evalSeqTo_whiskShift hU' hV' _ _ hZ (by simp) _ _ _ _

end Gens2S

end Diagram.Internal.Eval
