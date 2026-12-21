module

public import Diagram.Internal.Eval.Model3
public import Diagram.Internal.Eval.Schedule
public import Diagram.Internal.Eval.Height

/-!
# Diagram.Internal.Eval.Ichg — the interchanger on event lists in a Gray category (PLAN §7.1 K1)

In a strict 2-category two consecutive disjoint events commute (`Gens2.evalSeq_swap`). In a
Gray category they do not: the two orders differ by the interchanger 3-cell.

* `grayPair₁`, `grayPair₂`: the two orders of `η` on `S₁` and `θ` on `S₂` in `U S₁ M S₂ V`, with
  their reassociations, are `α ⊳ S₂ ≫ f' ⊲ θ` and `f ⊲ θ ≫ α ⊳ T₂` whiskered by `V`, where
  `α = (U ⊲ η) ⊳ M`. These are the source and target of `interchange α θ`.
* `Five`: a word cut into `U s₁ M s₂ V` around two events, with its typed parts.
  `five_of_swap`: two consecutive disjoint events give one.
* `Gens2G.pair₁`, `Gens2G.pair₂`: the values of the two orders of the events on such a word.
* `Gens2G.ichg`: the interchanger as an invertible 3-cell between the values of the two orders.
  `Gens2G.ichgIn`: the same with event lists before and after.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

/-! ## The interchanger of whiskered 2-cells -/

section GrayLemmas

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- Right whiskering of an invertible 3-cell by a 1-cell. -/
def whiskerRight₃Iso {a b c : B} {f g : a ⟶ b} {η θ : f ⟶ g} (Θ : η ≅ θ) (h : b ⟶ c) :
    η ⊳ h ≅ θ ⊳ h where
  hom := Θ.hom ⊳₃ h
  inv := Θ.inv ⊳₃ h
  hom_inv_id := by rw [← comp_whiskerRight₃, Θ.hom_inv_id, id_whiskerRight₃]
  inv_hom_id := by rw [← comp_whiskerRight₃, Θ.inv_hom_id, id_whiskerRight₃]

/-- The 2-cell `η` on `S₁` then `θ` on `S₂`, in `U S₁ M S₂ V`, with any reassociations, is the
source of the interchanger of `(U ⊲ η) ⊳ M` and `θ`, whiskered by `V`. -/
theorem grayPair₁ {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y : a ⟶ b}
    (p : X = (U ≫ S₁) ≫ M ≫ S₂ ≫ V) (q : (U ≫ T₁) ≫ M ≫ S₂ ≫ V = ((U ≫ T₁ ≫ M) ≫ S₂) ≫ V)
    {Y' : a ⟶ b} (r : ((U ≫ T₁ ≫ M) ≫ T₂) ≫ V = Y') (r₂ : Y' = Y)
    (p' : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (r' : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y) :
    (eqToHom p ≫ (U ⊲ η) ⊳ (M ≫ S₂ ≫ V) ≫ eqToHom q ≫ ((U ≫ T₁ ≫ M) ⊲ θ) ⊳ V ≫ eqToHom r) ≫
      eqToHom r₂ =
      eqToHom p' ≫ (((U ⊲ η) ⊳ M) ⊳ S₂ ≫ ((U ≫ T₁) ≫ M) ⊲ θ) ⊳ V ≫ eqToHom r' := by
  subst p r₂ r
  simp only [comp_whiskerLeft, whisker_assoc, comp_whiskerRight, whiskerLeft_comp,
    whiskerRight_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    gray_eqToHom_whiskerRight, gray_whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- The 2-cell `θ` on `S₂` then `η` on `S₁`, in `U S₁ M S₂ V`, with any reassociations, is the
target of the interchanger of `(U ⊲ η) ⊳ M` and `θ`, whiskered by `V`. -/
theorem grayPair₂ {a x y z t b : B} {U : a ⟶ x} {S₁ T₁ : x ⟶ y} (η : S₁ ⟶ T₁)
    {M : y ⟶ z} {S₂ T₂ : z ⟶ t} (θ : S₂ ⟶ T₂) {V : t ⟶ b} {X Y : a ⟶ b}
    (p : X = ((U ≫ S₁ ≫ M) ≫ S₂) ≫ V) (q : ((U ≫ S₁ ≫ M) ≫ T₂) ≫ V = (U ≫ S₁) ≫ M ≫ T₂ ≫ V)
    {Y' : a ⟶ b} (r : (U ≫ T₁) ≫ M ≫ T₂ ≫ V = Y') (r₂ : Y' = Y)
    (p' : X = (((U ≫ S₁) ≫ M) ≫ S₂) ≫ V) (r' : (((U ≫ T₁) ≫ M) ≫ T₂) ≫ V = Y) :
    (eqToHom p ≫ ((U ≫ S₁ ≫ M) ⊲ θ) ⊳ V ≫ eqToHom q ≫ (U ⊲ η) ⊳ (M ≫ T₂ ≫ V) ≫ eqToHom r) ≫
      eqToHom r₂ =
      eqToHom p' ≫ (((U ≫ S₁) ≫ M) ⊲ θ ≫ ((U ⊲ η) ⊳ M) ⊳ T₂) ⊳ V ≫ eqToHom r' := by
  subst p r₂ r
  simp only [comp_whiskerLeft, whisker_assoc, comp_whiskerRight, whiskerLeft_comp,
    whiskerRight_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    gray_eqToHom_whiskerRight, gray_whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp,
    Category.comp_id]

end GrayLemmas

/-! ## Words cut around two events -/

section Five

variable (P : CheckedPres)

/-- A word `w` cut into `U s₁ M s₂ V` around the declared sources `s₁` and `s₂` of two events,
with typed parts. -/
structure Five (a b : Nat) (w : Word) (s₁ t₁ s₂ t₂ : Diag 1) where
  /-- The prefix. -/
  U : Word
  /-- The word between the two blocks. -/
  M : Word
  /-- The suffix. -/
  V : Word
  /-- The end point of `U`. -/
  x : Nat
  /-- The end point of the first block. -/
  y : Nat
  /-- The end point of `M`. -/
  z : Nat
  /-- The end point of the second block. -/
  t : Nat
  hw : w = U ++ s₁.cospans ++ M ++ s₂.cospans ++ V
  hU : wEnd P a U = some x
  hsx₁ : s₁.src.gen.id = x
  hs₁ : wEnd P x s₁.cospans = some y
  ht₁ : wEnd P x t₁.cospans = some y
  hM : wEnd P y M = some z
  hsx₂ : s₂.src.gen.id = z
  hs₂ : wEnd P z s₂.cospans = some t
  ht₂ : wEnd P z t₂.cospans = some t
  hV : wEnd P t V = some b

variable {P}

/-- Two consecutive disjoint events cut their word into five typed parts. -/
theorem five_of_swap {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + t₁.cospans.length ≤ k₂) (h : seqOK P a b w [(k₁, i₁), (k₂, i₂)]) :
    ∃ f : Five P a b w s₁ t₁ s₂ t₂, k₁ = f.U.length ∧
      k₂ = f.U.length + t₁.cospans.length + f.M.length := by
  obtain ⟨U, M, V, x, y, z, t, hw, hk₁, hk₂, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ :=
    swap_split hst₁ hst₂ hk h
  exact ⟨⟨U, M, V, x, y, z, t, hw, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩, hk₁, hk₂⟩

end Five

theorem Gens1.evalW_eq₃ {P : CheckedPres} {C : Type u} [Category.{v} C] (G : Gens1 P C)
    {a x y b : Nat} {w u s v : Word} (hw : w = u ++ s ++ v) (h : wEnd P a w = some b)
    (hu : wEnd P a u = some x) (hs : wEnd P x s = some y) (hv : wEnd P y v = some b) :
    G.evalW a w b h = G.evalW a u x hu ≫ G.evalW x s y hs ≫ G.evalW y v b hv :=
  (G.evalW_congr hw _ (wEnd_append₃ P hu hs hv)).trans (G.evalW_append₃ _ _ _ hu hs hv _)

/-! ## The two orders of two disjoint events -/

namespace Five

variable {P : CheckedPres} {a b : Nat} {w : Word} {i₁ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (f : Five P a b w s₁ t₁ s₂ t₂)
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))

include hst₁ hst₂ in
/-- The first block's event, then the second's, is typed. -/
theorem ok₁ : seqOK P a b w
    [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] := by
  obtain ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  exact Gens2.interchange_ok₁ hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV

include hst₁ hst₂ in
/-- The second block's event, then the first's, is typed. -/
theorem ok₂ : seqOK P a b w
    [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] := by
  obtain ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  exact Gens2.interchange_ok₂ hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV

include hst₁ hst₂ in
/-- The first order ends at `U t₁ M t₂ V`. -/
theorem tgt₁ : seqApply P w
    [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] =
      f.U ++ t₁.cospans ++ f.M ++ t₂.cospans ++ f.V := by
  obtain ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  simp only [seqApply]
  rw [Gens2.evApply₅_fst hst₁, Gens2.evApply₅_snd' hst₂]

include hst₁ hst₂ in
/-- The second order ends at `U t₁ M t₂ V`. -/
theorem tgt₂ : seqApply P w
    [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] =
      f.U ++ t₁.cospans ++ f.M ++ t₂.cospans ++ f.V := by
  obtain ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  simp only [seqApply]
  rw [Gens2.evApply₅_snd hst₂, Gens2.evApply₅_fst hst₁]

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens2G P B)

/-- The value of the cut word. -/
theorem e₀ (h : wEnd P a w = some b) : G.evalW a w b h =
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
theorem e₁ {F : Word} (hF : F = f.U ++ t₁.cospans ++ f.M ++ t₂.cospans ++ f.V)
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

/-- The first 2-cell, `η = i₁` on `s₁`. -/
abbrev η : G.evalW f.x s₁.cospans f.y f.hs₁ ⟶ G.evalW f.x t₁.cospans f.y f.ht₁ :=
  G.hom2 i₁ s₁ t₁ hst₁ f.x f.y f.hsx₁ f.hs₁ f.ht₁

/-- The second 2-cell, `θ = i₂` on `s₂`. -/
abbrev θ : G.evalW f.z s₂.cospans f.t f.hs₂ ⟶ G.evalW f.z t₂.cospans f.t f.ht₂ :=
  G.hom2 i₂ s₂ t₂ hst₂ f.z f.t f.hsx₂ f.hs₂ f.ht₂

/-- The first 2-cell, whiskered by `U` and `M`: the left argument of the interchanger. -/
abbrev α := (G.evalW a f.U f.x f.hU ⊲ f.η hst₁ G) ⊳ G.evalW f.y f.M f.z f.hM

end Five

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B)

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
      eqToHom (f.e₀ G _) ≫
        ((f.α hst₁ G) ⊳ G.evalW f.z s₂.cospans f.t f.hs₂ ≫
          ((G.evalW a f.U f.x f.hU ≫ G.evalW f.x t₁.cospans f.y f.ht₁) ≫
            G.evalW f.y f.M f.z f.hM) ⊲ f.θ hst₂ G) ⊳ G.evalW f.t f.V b f.hV ≫
        eqToHom (f.e₁ G (hF.symm.trans (f.tgt₁ hst₁ hst₂)) _) := by
  obtain ⟨U, M, V, x, y, z, t, hw, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  subst hw
  have A₁ := Gens2.evApply₅_fst (U := U) (M := M) (V := V) (s₂ := s₂) hst₁
  have h₁ := Five.ok₁ ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩
    hst₁ hst₂
  unfold evalSeqTo
  rw [G.evalSeq_pair, G.evalEv_split h₁.1 hst₁ (by rw [take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [drop₅_fst]; exact wEnd_append₃ P hM hs₂ hV) (G.evalW_congr (take₅_fst ..) _ hU)
      (G.evalW_eq₃ (drop₅_fst ..) _ hM hs₂ hV),
    G.evalEv_split h₁.2.1 hst₂ (by rw [A₁, take₅_snd]; exact wEnd_append₃ P hU ht₁ hM) hs₂ hsx₂ ht₂
      (by rw [A₁, drop₅_snd]; exact hV) (G.evalW_eq₃ (by rw [A₁, take₅_snd]) _ hU ht₁ hM)
      (G.evalW_congr (by rw [A₁, drop₅_snd]) _ hV)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact grayPair₁ (B := B) _ _ _ _ _ _ _ _

/-- **The second order**: the target of the interchanger, whiskered by `V`. -/
theorem pair₂ (hF : seqApply P w
      [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] = F) :
    G.evalSeqTo a b w F _ (f.ok₂ hst₁ hst₂) hF =
      eqToHom (f.e₀ G _) ≫
        (((G.evalW a f.U f.x f.hU ≫ G.evalW f.x s₁.cospans f.y f.hs₁) ≫
            G.evalW f.y f.M f.z f.hM) ⊲ f.θ hst₂ G ≫
          (f.α hst₁ G) ⊳ G.evalW f.z t₂.cospans f.t f.ht₂) ⊳ G.evalW f.t f.V b f.hV ≫
        eqToHom (f.e₁ G (hF.symm.trans (f.tgt₂ hst₁ hst₂)) _) := by
  obtain ⟨U, M, V, x, y, z, t, hw, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ := f
  subst hw
  have A₂ := Gens2.evApply₅_snd (U := U) (s₁ := s₁) (M := M) (V := V) hst₂
  have h₂ := Five.ok₂ ⟨U, M, V, x, y, z, t, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩
    hst₁ hst₂
  unfold evalSeqTo
  rw [G.evalSeq_pair, G.evalEv_split h₂.1 hst₂ (by rw [take₅_snd]; exact wEnd_append₃ P hU hs₁ hM)
      hs₂ hsx₂ ht₂ (by rw [drop₅_snd]; exact hV) (G.evalW_eq₃ (take₅_snd ..) _ hU hs₁ hM)
      (G.evalW_congr (drop₅_snd ..) _ hV),
    G.evalEv_split h₂.2.1 hst₁ (by rw [A₂, take₅_fst]; exact hU) hs₁ hsx₁ ht₁
      (by rw [A₂, drop₅_fst]; exact wEnd_append₃ P hM ht₂ hV)
      (G.evalW_congr (by rw [A₂, take₅_fst]) _ hU) (G.evalW_eq₃ (by rw [A₂, drop₅_fst]) _ hM ht₂ hV)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact grayPair₂ (B := B) _ _ _ _ _ _ _ _

/-- **The interchanger on events**: on `U s₁ M s₂ V`, the invertible 3-cell from the value of
`i₁` on `s₁` then `i₂` on `s₂` to the value of the other order. -/
def ichg (hF₁ : seqApply P w
      [(f.U.length, i₁), (f.U.length + t₁.cospans.length + f.M.length, i₂)] = F)
    (hF₂ : seqApply P w
      [(f.U.length + s₁.cospans.length + f.M.length, i₂), (f.U.length, i₁)] = F) :
    G.evalSeqTo a b w F _ (f.ok₁ hst₁ hst₂) hF₁ ≅ G.evalSeqTo a b w F _ (f.ok₂ hst₁ hst₂) hF₂ :=
  eqToIso (G.pair₁ f hst₁ hst₂ hF₁) ≪≫
    Bicategory.whiskerLeftIso (eqToHom (f.e₀ G _))
      (Bicategory.whiskerRightIso
        (whiskerRight₃Iso (interchange (f.α hst₁ G) (f.θ hst₂ G)) (G.evalW f.t f.V b f.hV))
        (eqToHom (f.e₁ G (hF₁.symm.trans (f.tgt₁ hst₁ hst₂)) _))) ≪≫
    eqToIso (G.pair₂ f hst₁ hst₂ hF₂).symm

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

/-- The events after the first order of two disjoint events are typed on the word after it. -/
theorem post_ok {E₁ L E₂ : List Event} {W' : Word} (h : seqOK P a b w (E₁ ++ (L ++ E₂)))
    (hW' : seqApply P (seqApply P w E₁) L = W') : seqOK P a b W' E₂ :=
  hW' ▸ ((seqOK_append P).mp ((seqOK_append P).mp h).2).2

theorem post_tgt {E₁ L E₂ : List Event} {W' : Word}
    (hF : seqApply P w (E₁ ++ (L ++ E₂)) = F) (hW' : seqApply P (seqApply P w E₁) L = W') :
    seqApply P W' E₂ = F := by
  rw [← hF, ← hW', seqApply_append, seqApply_append]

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
      (post_ok h (f.tgt₁ hst₁ hst₂)) (post_tgt hF (f.tgt₁ hst₁ hst₂))) ≪≫
    Bicategory.whiskerLeftIso (G.evalSeqTo a b w _ _ h₁ rfl)
      (Bicategory.whiskerRightIso (G.ichg f hst₁ hst₂ (f.tgt₁ hst₁ hst₂) (f.tgt₂ hst₁ hst₂))
        (G.evalSeqTo a b _ F _ (post_ok h (f.tgt₁ hst₁ hst₂))
          (post_tgt hF (f.tgt₁ hst₁ hst₂)))) ≪≫
    eqToIso (G.evalSeqTo_split₃ h' hF' h₁ (f.ok₂ hst₁ hst₂) (f.tgt₂ hst₁ hst₂)
      (post_ok h (f.tgt₁ hst₁ hst₂)) (post_tgt hF (f.tgt₁ hst₁ hst₂))).symm

end Gens2G

end Diagram.Internal.Eval
