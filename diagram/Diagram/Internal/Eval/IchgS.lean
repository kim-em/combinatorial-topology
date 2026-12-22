module

public import Diagram.Internal.Eval.GraySesquiI
public import Diagram.Internal.Eval.SesquiEval
public import Diagram.Internal.Eval.Ichg

/-!
# Diagram.Internal.Eval.IchgS — the interchanger on event lists in a Gray-enriched
sesquicategory (PLAN §7.1 K1, `n = 4`)

The values of `Eval.Ichg` in a `GraySesquiI`: the two orders of two disjoint events differ by the
interchanger 3-cell `ι` of 2-cells along a 0-cell. These are the values of the interchanger
steps of 3-diagrams, one dimension below the 4-cells.

* `sesquiPair₁`, `sesquiPair₂`: the two orders of `η` on `S₁` and `θ` on `S₂` in `U S₁ M S₂ V`,
  with their reassociations, are the source and target of `ι α θ` whiskered by `V`, where
  `α = (U ⊴ η) ⊵ M`.
* `Gens2S.pair₁`, `Gens2S.pair₂`: the values of the two orders of the events on a cut word
  (`Five`).
* `Gens2S.ichg`: the interchanger as an invertible 3-cell between the values of the two orders.
  `Gens2S.ichgIn`: the same with event lists before and after.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## Invertible 3-cells, whiskered -/

section Isos

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

/-- Right whiskering of an invertible 3-cell by a 1-cell. -/
def wr₃Iso {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ≅ θ) (h : b ⟶ c) :
    η ⊵ h ≅ θ ⊵ h where
  hom := Θ.hom ⊵₃ h
  inv := Θ.inv ⊵₃ h
  hom_inv_id := by rw [← comp_wr₃]; simp
  inv_hom_id := by rw [← comp_wr₃]; simp

variable {C : Type u} [Category.{v} C] [GrayCategory.{w₃, w₂, v} C]

/-- Left whiskering of an invertible 2-cell by a 1-cell, in a Gray category. -/
def grayWLIso {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (Θ : g ≅ h) : f ≫ g ≅ f ≫ h where
  hom := f ⊲ Θ.hom
  inv := f ⊲ Θ.inv
  hom_inv_id := by rw [← GrayCategory.whiskerLeft_comp]; simp
  inv_hom_id := by rw [← GrayCategory.whiskerLeft_comp]; simp

/-- Right whiskering of an invertible 2-cell by a 1-cell, in a Gray category. -/
def grayWRIso {a b c : C} {f g : a ⟶ b} (Θ : f ≅ g) (h : b ⟶ c) : f ≫ h ≅ g ≫ h where
  hom := Θ.hom ⊳ h
  inv := Θ.inv ⊳ h
  hom_inv_id := by rw [← GrayCategory.comp_whiskerRight]; simp
  inv_hom_id := by rw [← GrayCategory.comp_whiskerRight]; simp

end Isos

/-! ## The interchanger of whiskered 2-cells -/

section Pairs

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

/-- The 2-cell `η` on `S₁` then `θ` on `S₂`, in `U S₁ M S₂ V`, with any reassociations, is the
source of the interchanger of `(U ⊴ η) ⊵ M` and `θ`, whiskered by `V`. -/
theorem sesquiPair₁ {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y : a ⟶ b}
    (p : X = (U ≫ S₁) ≫ M ≫ S₂ ≫ V) (q : (U ≫ T₁) ≫ M ≫ S₂ ≫ V = ((U ≫ T₁ ≫ M) ≫ S₂) ≫ V)
    {Y' : a ⟶ b} (r : ((U ≫ T₁ ≫ M) ≫ T₂) ≫ V = Y') (r₂ : Y' = Y)
    (p' : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (r' : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y) :
    (eqToHom p ≫ (U ⊴ η) ⊵ (M ≫ S₂ ≫ V) ≫ eqToHom q ≫ ((U ≫ T₁ ≫ M) ⊴ θ) ⊵ V ≫ eqToHom r) ≫
      eqToHom r₂ =
      eqToHom p' ≫ (((U ⊴ η) ⊵ M) ⊵ S₂ ≫ ((U ≫ T₁) ≫ M) ⊴ θ) ⊵ V ≫ eqToHom r' := by
  subst p r₂ r
  simp only [comp_wl, wassoc, comp_wr, wl_comp, wr_comp, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, sesqui_eqToHom_wr, sesqui_wl_eqToHom, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- The 2-cell `θ` on `S₂` then `η` on `S₁`, in `U S₁ M S₂ V`, with any reassociations, is the
target of the interchanger of `(U ⊴ η) ⊵ M` and `θ`, whiskered by `V`. -/
theorem sesquiPair₂ {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y : a ⟶ b}
    (p : X = ((U ≫ S₁ ≫ M) ≫ S₂) ≫ V) (q : ((U ≫ S₁ ≫ M) ≫ T₂) ≫ V = (U ≫ S₁) ≫ M ≫ T₂ ≫ V)
    {Y' : a ⟶ b} (r : (U ≫ T₁) ≫ M ≫ T₂ ≫ V = Y') (r₂ : Y' = Y)
    (p' : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (r' : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y) :
    (eqToHom p ≫ ((U ≫ S₁ ≫ M) ⊴ θ) ⊵ V ≫ eqToHom q ≫ (U ⊴ η) ⊵ (M ≫ T₂ ≫ V) ≫ eqToHom r) ≫
      eqToHom r₂ =
      eqToHom p' ≫ (((U ≫ S₁) ≫ M) ⊴ θ ≫ ((U ⊴ η) ⊵ M) ⊵ T₂) ⊵ V ≫ eqToHom r' := by
  subst p r₂ r
  simp only [comp_wl, wassoc, comp_wr, wl_comp, wr_comp, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, sesqui_eqToHom_wr, sesqui_wl_eqToHom, eqToHom_refl, Category.id_comp,
    Category.comp_id]

end Pairs

/-! ## The two orders of two disjoint events -/

namespace Five

variable {P : CheckedPres} {a b : Nat} {w : Word} {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (f : Five P a b w s₁ t₁ s₂ t₂)
  {C : Type u} [Category.{v} C] (G : Gens1 P C)

/-- The value of the cut word. -/
theorem w₀ (h : wEnd P a w = some b) : G.evalW a w b h =
    (((G.evalW a f.U f.x f.hU ≫ G.evalW f.x s₁.cospans f.y f.hs₁) ≫ G.evalW f.y f.M f.z f.hM) ≫
      G.evalW f.z s₂.cospans f.t f.hs₂) ≫ G.evalW f.t f.V b f.hV := by
  have hUs : wEnd P a (f.U ++ s₁.cospans) = some f.y := by
    rw [wEnd_append_of P _ f.hU]; exact f.hs₁
  have hUsM : wEnd P a (f.U ++ s₁.cospans ++ f.M) = some f.z := by
    rw [wEnd_append_of P _ hUs]; exact f.hM
  have hUsMs : wEnd P a (f.U ++ s₁.cospans ++ f.M ++ s₂.cospans) = some f.t := by
    rw [wEnd_append_of P _ hUsM]; exact f.hs₂
  rw [G.evalW_congr f.hw h (by rw [← f.hw]; exact h), G.evalW_append _ _ hUsMs,
    G.evalW_append _ _ hUsM, G.evalW_append _ _ hUs, G.evalW_append _ _ f.hU]

/-- The value of the word after both events. -/
theorem w₁ {F : Word} (hF : F = f.U ++ t₁.cospans ++ f.M ++ t₂.cospans ++ f.V)
    (h : wEnd P a F = some b) :
    (((G.evalW a f.U f.x f.hU ≫ G.evalW f.x t₁.cospans f.y f.ht₁) ≫ G.evalW f.y f.M f.z f.hM) ≫
      G.evalW f.z t₂.cospans f.t f.ht₂) ≫ G.evalW f.t f.V b f.hV = G.evalW a F b h := by
  subst hF
  have hUs : wEnd P a (f.U ++ t₁.cospans) = some f.y := by
    rw [wEnd_append_of P _ f.hU]; exact f.ht₁
  have hUsM : wEnd P a (f.U ++ t₁.cospans ++ f.M) = some f.z := by
    rw [wEnd_append_of P _ hUs]; exact f.hM
  have hUsMs : wEnd P a (f.U ++ t₁.cospans ++ f.M ++ t₂.cospans) = some f.t := by
    rw [wEnd_append_of P _ hUsM]; exact f.ht₂
  rw [G.evalW_append _ _ hUsMs, G.evalW_append _ _ hUsM, G.evalW_append _ _ hUs,
    G.evalW_append _ _ f.hU]

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B] (G : Gens2S P B)
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

/-- The first 2-cell, `i₁` on `s₁`. -/
abbrev ηS : G.evalW f.x s₁.cospans f.y f.hs₁ ⟶ G.evalW f.x t₁.cospans f.y f.ht₁ :=
  G.hom2 i₁ s₁ t₁ hst₁ f.x f.y f.hsx₁ f.hs₁ f.ht₁

/-- The second 2-cell, `i₂` on `s₂`. -/
abbrev θS : G.evalW f.z s₂.cospans f.t f.hs₂ ⟶ G.evalW f.z t₂.cospans f.t f.ht₂ :=
  G.hom2 i₂ s₂ t₂ hst₂ f.z f.t f.hsx₂ f.hs₂ f.ht₂

/-- The first 2-cell, whiskered by `U` and `M`: the left argument of the interchanger. -/
abbrev αS := (G.evalW a f.U f.x f.hU ⊴ f.ηS G hst₁) ⊵ G.evalW f.y f.M f.z f.hM

end Five

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

/-- The value of two events. -/
theorem evalSeq_pair {a b : Nat} {w : Word} {e f : Event} (h : seqOK P a b w [e, f]) :
    G.evalSeq a b w [e, f] h = G.evalEv a b w e h.1 ≫ G.evalEv a b (evApply P w e) f h.2.1 :=
  congrArg (G.evalEv a b w e h.1 ≫ ·) (Category.comp_id _)

variable {a b : Nat} {w F : Word} {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (f : Five P a b w s₁ t₁ s₂ t₂)
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

/-- **The first order**: the source of the interchanger, whiskered by `V`. -/
theorem pair₁ (hF : seqApply P w
      [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] = F) :
    G.evalSeqTo a b w F _ (f.ok₁ hst₁ hst₂) hF =
      eqToHom (f.w₀ G.toGens1 _) ≫
        ((f.αS G hst₁) ⊵ G.evalW f.z s₂.cospans f.t f.hs₂ ≫
          ((G.evalW a f.U f.x f.hU ≫ G.evalW f.x t₁.cospans f.y f.ht₁) ≫
            G.evalW f.y f.M f.z f.hM) ⊴ f.θS G hst₂) ⊵ G.evalW f.t f.V b f.hV ≫
        eqToHom (f.w₁ G.toGens1 (hF.symm.trans (f.tgt₁ hst₁ hst₂)) _) := by
  obtain ⟨U, M, V, x, y, z, t, hw, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  subst hw
  have A₁ := Gens2.evApply₅_fst (U := U) (M := M) (V := V) (s₂ := s₂) hst₁
  have h₁ := Five.ok₁ ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩
    hst₁ hst₂
  unfold evalSeqTo
  rw [G.evalSeq_pair, G.evalEv_split h₁.1 hst₁ (by rw [take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [drop₅_fst]; exact wEnd_append₃ P hM hs₂ hV) (G.evalW_congr (take₅_fst ..) _ hU)
      (Gens1.evalW_eq₃ _ (drop₅_fst ..) _ hM hs₂ hV),
    G.evalEv_split h₁.2.1 hst₂ (by rw [A₁, take₅_snd]; exact wEnd_append₃ P hU ht₁ hM) hs₂ hsx₂ ht₂
      (by rw [A₁, drop₅_snd]; exact hV) (Gens1.evalW_eq₃ _ (by rw [A₁, take₅_snd]) _ hU ht₁ hM)
      (G.evalW_congr (by rw [A₁, drop₅_snd]) _ hV)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact sesquiPair₁ (B := B) _ _ _ _ _ _ _ _

/-- **The second order**: the target of the interchanger, whiskered by `V`. -/
theorem pair₂ (hF : seqApply P w
      [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] = F) :
    G.evalSeqTo a b w F _ (f.ok₂ hst₁ hst₂) hF =
      eqToHom (f.w₀ G.toGens1 _) ≫
        (((G.evalW a f.U f.x f.hU ≫ G.evalW f.x s₁.cospans f.y f.hs₁) ≫
            G.evalW f.y f.M f.z f.hM) ⊴ f.θS G hst₂ ≫
          (f.αS G hst₁) ⊵ G.evalW f.z t₂.cospans f.t f.ht₂) ⊵ G.evalW f.t f.V b f.hV ≫
        eqToHom (f.w₁ G.toGens1 (hF.symm.trans (f.tgt₂ hst₁ hst₂)) _) := by
  obtain ⟨U, M, V, x, y, z, t, hw, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  subst hw
  have A₂ := Gens2.evApply₅_snd (U := U) (s₁ := s₁) (M := M) (V := V) hst₂
  have h₂ := Five.ok₂ ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩
    hst₁ hst₂
  unfold evalSeqTo
  rw [G.evalSeq_pair, G.evalEv_split h₂.1 hst₂ (by rw [take₅_snd]; exact wEnd_append₃ P hU hs₁ hM)
      hs₂ hsx₂ ht₂ (by rw [drop₅_snd]; exact hV) (Gens1.evalW_eq₃ _ (take₅_snd ..) _ hU hs₁ hM)
      (G.evalW_congr (drop₅_snd ..) _ hV),
    G.evalEv_split h₂.2.1 hst₁ (by rw [A₂, take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [A₂, drop₅_fst]; exact wEnd_append₃ P hM ht₂ hV)
      (G.evalW_congr (by rw [A₂, take₅_fst]) _ hU)
      (Gens1.evalW_eq₃ _ (by rw [A₂, drop₅_fst]) _ hM ht₂ hV)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact sesquiPair₂ (B := B) _ _ _ _ _ _ _ _

/-- An event list in three parts: the composite of the values of the parts. -/
theorem evalSeqTo_split₃ {E₁ L E₂ : List Event} {W' : Word}
    (h : seqOK P a b w (E₁ ++ (L ++ E₂))) (hF : seqApply P w (E₁ ++ (L ++ E₂)) = F)
    (h₁ : seqOK P a b w E₁) (hL : seqOK P a b (seqApply P w E₁) L)
    (hW' : seqApply P (seqApply P w E₁) L = W') (h₂ : seqOK P a b W' E₂)
    (hF₂ : seqApply P W' E₂ = F) :
    G.evalSeqTo a b w F _ h hF = G.evalSeqTo a b w _ E₁ h₁ rfl ≫
      G.evalSeqTo a b _ W' L hL hW' ≫ G.evalSeqTo a b W' F E₂ h₂ hF₂ := by
  subst hW'
  unfold evalSeqTo
  rw [G.evalSeq_append w E₁ _ h, G.evalSeq_append _ L E₂ _]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

/-- **The interchanger on events**: on `U s₁ M s₂ V`, the invertible 3-cell from the value of
`i₁` on `s₁` then `i₂` on `s₂` to the value of the other order. -/
def ichg (hF₁ : seqApply P w
      [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] = F)
    (hF₂ : seqApply P w
      [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] = F) :
    G.evalSeqTo a b w F _ (f.ok₁ hst₁ hst₂) hF₁ ≅ G.evalSeqTo a b w F _ (f.ok₂ hst₁ hst₂) hF₂ :=
  eqToIso (G.pair₁ f hst₁ hst₂ hF₁) ≪≫
    grayWLIso (eqToHom (f.w₀ G.toGens1 _))
      (grayWRIso
        (wr₃Iso (ι (f.αS G hst₁) (f.θS G hst₂)) (G.evalW f.t f.V b f.hV))
        (eqToHom (f.w₁ G.toGens1 (hF₁.symm.trans (f.tgt₁ hst₁ hst₂)) _))) ≪≫
    eqToIso (G.pair₂ f hst₁ hst₂ hF₂).symm

/-- **The interchanger in context**: the events `E₁`, the two orders of two disjoint events,
then the events `E₂`. -/
def ichgIn {E₁ E₂ : List Event} (f : Five P a b (seqApply P w E₁) s₁ t₁ s₂ t₂)
    (h : seqOK P a b w
      (E₁ ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ E₂)))
    (h' : seqOK P a b w
      (E₁ ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ E₂)))
    (hF : seqApply P w
      (E₁ ++ ([(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] ++ E₂)) = F)
    (hF' : seqApply P w
      (E₁ ++ ([(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] ++ E₂)) = F) :
    G.evalSeqTo a b w F _ h hF ≅ G.evalSeqTo a b w F _ h' hF' :=
  have h₁ := ((seqOK_append P).mp h).1
  eqToIso (G.evalSeqTo_split₃ h hF h₁ (f.ok₁ hst₁ hst₂) (f.tgt₁ hst₁ hst₂)
      (Gens2G.post_ok h (f.tgt₁ hst₁ hst₂)) (Gens2G.post_tgt hF (f.tgt₁ hst₁ hst₂))) ≪≫
    grayWLIso (G.evalSeqTo a b w _ _ h₁ rfl)
      (grayWRIso (G.ichg f hst₁ hst₂ (f.tgt₁ hst₁ hst₂) (f.tgt₂ hst₁ hst₂))
        (G.evalSeqTo a b _ F _ (Gens2G.post_ok h (f.tgt₁ hst₁ hst₂))
          (Gens2G.post_tgt hF (f.tgt₁ hst₁ hst₂)))) ≪≫
    eqToIso (G.evalSeqTo_split₃ h' hF' h₁ (f.ok₂ hst₁ hst₂) (f.tgt₂ hst₁ hst₂)
      (Gens2G.post_ok h (f.tgt₁ hst₁ hst₂)) (Gens2G.post_tgt hF (f.tgt₁ hst₁ hst₂))).symm

end Gens2S

end Diagram.Internal.Eval
