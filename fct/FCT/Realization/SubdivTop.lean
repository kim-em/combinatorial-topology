module

public import FCT.Realization.SubdivTower
public import FCT.Realization.PullbackDescent

/-!
# Towards DD Lemma 4.133: the top space of the refined tower

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat), stated as `FramedSubdivFlat` in `FCT.Realization.CellSubdiv`.
`FCT.Realization.SubdivTower` builds the refined tower `subdivTower` of a framed subdivision
`F : CStr Y → CStr X`. This file identifies its top space and its top strata with those of `Y`.

* **`MeshTower.pullbackTopHomeo`** (the top space of a pullback along a homeomorphism),
  `MeshTower.pullbackTopHomeo_toPullback` and **`MeshTower.topStrat_pullback_eq_iff`** (top
  strata, for an injective map of labels).
* `MeshFamily.toRefineTot`, **`MeshTower.refineTopHomeo`** (the top space of the refined tower is
  that of the tower), `MeshTower.refineTopHomeo_refineHom` (compatible with the maps of the pieces)
  and **`MeshTower.topStrat_refineTower_iff`** (the top strata of the refined tower are the images
  of the top strata of the pieces).
* `subdivTopHomeo`, `subdivTopHomeo_subdivHom`, `topStrat_subdivTower_iff`: the same for the
  refined tower of a framed subdivision. `subdivLab`, `subdivLab_topMap`, `exists_topMap_eq_of_le`
  and **`topStrat_subdivTower_eq_iff`**: two top points lie in one top stratum exactly when they lie
  over one open dual cell of `Y` under `F`.
* `subdivPt`, `subdivLab_subdivPt`, **`subdivModel`** (the top space of `subdivTower` is a cellular
  model of `Y`), **`subdivFposIso`** (its top entrance path poset is the cellular poset of `Y`, with
  the face order), `NMesh.meshCplxTopIso` and **`subdivCplxIso`** (the cellular poset of the mesh
  complex of `subdivTower` is that of `Y`).

**Not yet done.** The framings: that `subdivCplxIso` carries the framing of `Y` to that of the
mesh complex, which then gives `FramedSubdivFlat` by `IsCombFlat.of_equiv`.
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry

universe u v w

namespace FCT.Mesh

attribute [local instance] MeshTower.ImgPiece.top₀

/-! ### Pullbacks along homeomorphisms -/

namespace MeshTower

/-- **The top space of a pullback along a homeomorphism**: the top maps of total spaces
(`G`, then the maps `pullbackMap` stage by stage) form a homeomorphism. -/
def pullbackTopHomeo : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    (T : MeshTower n σ) → (G : B'' → B) → (hG : Continuous G) → (g : S'' → S) →
    (hσ : ∀ b, σ (G b) = g (σ'' b)) → (G' : B → B'') → Continuous G' →
    (∀ b, G (G' b) = b) → (∀ b, G' (G b) = b) → (T.pullback G hG g hσ).TopSp ≃ₜ T.TopSp
  | 0, _, _, _, _, _, _, _, _, _, G, hG, _, _, G', hG', h₁, h₂ =>
    { toFun := G
      invFun := G'
      left_inv := h₂
      right_inv := h₁
      continuous_toFun := hG
      continuous_invFun := hG' }
  | _ + 1, _, _, _, _, _, _, S'', _, ⟨F, T⟩, _, hG, g, hσ, G', hG', h₁, h₂ =>
    pullbackTopHomeo T _ MeshFamily.continuous_pullbackMap (fun t : S'' × ℕ => (g t.1, t.2))
      MeshFamily.tot_pullbackMap (F.pullbackInv hG hσ G' h₁)
      (MeshFamily.continuous_pullbackInv (F := F) (hG := hG) (hσ := hσ) hG' h₁)
      (MeshFamily.pullbackMap_pullbackInv (F := F) (hG := hG) (hσ := hσ) h₁)
      (MeshFamily.pullbackInv_pullbackMap (F := F) (hG := hG) (hσ := hσ) h₁ h₂)

/-- **Maps into pullbacks, on top spaces**: the top map of `Hom.toPullback`, followed by
`pullbackTopHomeo`, is the top map of the original map. -/
theorem pullbackTopHomeo_toPullback : {n : ℕ} → {B₀ : Type u} → [TopologicalSpace B₀] →
    {S₀ : Type v} → {σ₀ : B₀ → S₀} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T₀ : MeshTower n σ₀} → {T : MeshTower n σ} → {β : StratMap σ₀ σ} → (h : T₀.Hom T β) →
    (G : B'' → B) → (hG : Continuous G) → (g : S'' → S) → (hσ : ∀ b, σ (G b) = g (σ'' b)) →
    (β'' : StratMap σ₀ σ'') → (hβ : ∀ x, G (β''.toFun x) = β.toFun x) → (G' : B → B'') →
    (hG' : Continuous G') → (h₁ : ∀ b, G (G' b) = b) → (h₂ : ∀ b, G' (G b) = b) →
    (x : T₀.TopSp) → pullbackTopHomeo T G hG g hσ G' hG' h₁ h₂
      ((h.toPullback G hG g hσ β'' hβ).topMap.toFun x) = h.topMap.toFun x
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ, _, _, _, _, x => hβ x
  | _ + 1, _, _, _, _, _, _, _, _, _, _, S'', _, ⟨_, _⟩, ⟨F, _⟩, _, h, _, hG, g, hσ, β'', hβ, _,
      hG', h₁, h₂, x =>
    pullbackTopHomeo_toPullback h.2 _ MeshFamily.continuous_pullbackMap
      (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap _
      (MeshFamily.Hom.pullbackMap_toPullback h.1 hG hσ β'' hβ) _
      (MeshFamily.continuous_pullbackInv (F := F) (hG := hG) (hσ := hσ) hG' h₁)
      (MeshFamily.pullbackMap_pullbackInv (F := F) (hG := hG) (hσ := hσ) h₁)
      (MeshFamily.pullbackInv_pullbackMap (F := F) (hG := hG) (hσ := hσ) h₁ h₂) x

/-- **Top strata of a pullback along a homeomorphism** with an injective map of labels: two points
lie in one top stratum exactly when their images under `pullbackTopHomeo` do. -/
theorem topStrat_pullback_eq_iff : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} →
    {σ'' : B'' → S''} → (T : MeshTower n σ) → (G : B'' → B) → (hG : Continuous G) →
    (g : S'' → S) → (hσ : ∀ b, σ (G b) = g (σ'' b)) → (G' : B → B'') → (hG' : Continuous G') →
    (h₁ : ∀ b, G (G' b) = b) → (h₂ : ∀ b, G' (G b) = b) → Function.Injective g →
    (p q : (T.pullback G hG g hσ).TopSp) →
    ((T.pullback G hG g hσ).topStrat p = (T.pullback G hG g hσ).topStrat q ↔
      T.topStrat (pullbackTopHomeo T G hG g hσ G' hG' h₁ h₂ p) =
        T.topStrat (pullbackTopHomeo T G hG g hσ G' hG' h₁ h₂ q))
  | 0, _, _, _, _, _, _, _, _, _, _, _, g, hσ, _, _, _, _, hg, p, q =>
    ⟨fun h => (hσ p).trans ((congrArg g h).trans (hσ q).symm),
      fun h => hg ((hσ p).symm.trans (h.trans (hσ q)))⟩
  | _ + 1, _, _, _, _, _, _, S'', _, ⟨F, T⟩, _, hG, g, hσ, G', hG', h₁, h₂, hg, p, q =>
    topStrat_pullback_eq_iff T _ MeshFamily.continuous_pullbackMap
      (fun t : S'' × ℕ => (g t.1, t.2)) MeshFamily.tot_pullbackMap (F.pullbackInv hG hσ G' h₁)
      (MeshFamily.continuous_pullbackInv (F := F) (hG := hG) (hσ := hσ) hG' h₁)
      (MeshFamily.pullbackMap_pullbackInv (F := F) (hG := hG) (hσ := hσ) h₁)
      (MeshFamily.pullbackInv_pullbackMap (F := F) (hG := hG) (hσ := hσ) h₁ h₂)
      (fun a b e => by simp only [Prod.mk.injEq] at e; exact Prod.ext (hg e.1) e.2) p q

end MeshTower

/-! ### The top space of the refined tower -/

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}
  (c : ∀ i, Hom (F i) F' (β i))
  [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}
  (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- The inverse of `ofRefine` (the identity on points). -/
def toRefineTot (q : F'.total) : (refineData c hF' hF hβ hc hρ hT).toFamily.total :=
  ⟨q.1, by rw [total_refineData c hF' hF hβ hc hρ hT]; exact q.2⟩

lemma continuous_toRefineTot : Continuous (toRefineTot c hF' hF hβ hc hρ hT) :=
  continuous_subtypeVal.subtype_mk _

lemma ofRefine_toRefineTot (q : F'.total) :
    ofRefine c hF' hF hβ hc hρ hT (toRefineTot c hF' hF hβ hc hρ hT q) = q := rfl

lemma toRefineTot_ofRefine (q : (refineData c hF' hF hβ hc hρ hT).toFamily.total) :
    toRefineTot c hF' hF hβ hc hρ hT (ofRefine c hF' hF hβ hc hρ hT q) = q := rfl

end MeshFamily

namespace MeshTower

/-- **The top space of the refined tower is the top space of the tower**: the refined stages have
the same total spaces as the stages of `T'` (`MeshFamily.total_refineData`), read through the
pullbacks along `ofRefine` (`pullbackTopHomeo`). -/
def refineTopHomeo {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} → [TopologicalSpace B'] →
    [T2Space B'] → {S' : Type v} → {σ' : B' → S'} → (T' : MeshTower n σ') →
    (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') → (hP : ∀ i, (P i).IsGood) →
    (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) →
    (refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀).TopSp ≃ₜ T'.TopSp
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Homeomorph.refl _
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀ =>
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    (pullbackTopHomeo _ _ (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
      (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
      (MeshFamily.continuous_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.ofRefine_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot_ofRefine _ _ _ _ _ _ _)).trans
    (refineTopHomeo T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
        (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
          (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
        (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
        (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i)))

/-- **The maps of the pieces into the refined tower, on top spaces**: followed by
`refineTopHomeo`, they are the top maps of the pieces into `T'`. -/
theorem refineTopHomeo_refineHom {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} →
    [TopologicalSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    (T' : MeshTower n σ') → (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') →
    (hP : ∀ i, (P i).IsGood) → (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) → (i : ι) →
    (β' : StratMap (P i).σ₀ ρ) → (hβ' : ∀ v, β'.toFun v = (P i).β.toFun v) →
    (x : (P i).T₀.TopSp) →
    refineTopHomeo T' hT' P hP hLP ρ hρ hρ' hpc hpc₀
      ((refineHom T' hT' P hP hLP ρ hρ hρ' hpc hpc₀ i β' hβ').topMap.toFun x) =
      (P i).b.topMap.toFun x
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ', x => hβ' x
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀, i, β', hβ', x => by
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    exact (congrArg _ (pullbackTopHomeo_toPullback
      (refineHom T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
          (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
          (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
          (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i)) i
          (MeshFamily.refineStratMap (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base hρ' hpc i β'.lab)
          (fun _ => rfl))
      _ (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
      (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _) _ (fun _ => rfl)
      (MeshFamily.toRefineTot (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
      (MeshFamily.continuous_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.ofRefine_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot_ofRefine _ _ _ _ _ _ _) x)).trans
      (refineTopHomeo_refineHom T'.2 hT'.2 _ _ hLP.2 _ _ _ _ _ i _ _ x)

/-- **The top strata of the refined tower are the images of the top strata of the pieces**: a
point lies in the top stratum of the image of a point `v` of a piece exactly when it is the image
of a point of the top stratum of `v`. -/
theorem topStrat_refineTower_iff {ι : Type w} [Finite ι] : {n : ℕ} → {B' : Type u} →
    [TopologicalSpace B'] → [T2Space B'] → {S' : Type v} → {σ' : B' → S'} →
    (T' : MeshTower n σ') → (hT' : T'.IsClosedTower) → (P : ι → ImgPiece T') →
    (hP : ∀ i, (P i).IsGood) → (hLP : ImgPiece.LevelPartition P) → {R : Type v} → (ρ : B' → R) →
    (hρ : ∀ i v b', ρ b' = ρ ((P i).β.toFun v) →
      ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ (P i).β.toFun v' = b') →
    (hρ' : ∀ i v v', (P i).σ₀ v = (P i).σ₀ v' → ρ ((P i).β.toFun v) = ρ ((P i).β.toFun v')) →
    (hpc : ∀ r, IsPreconnected (ρ ⁻¹' {r})) →
    (hpc₀ : ∀ i s, IsPreconnected ((P i).σ₀ ⁻¹' {s})) → (i : ι) →
    (β' : StratMap (P i).σ₀ ρ) → (hβ' : ∀ v, β'.toFun v = (P i).β.toFun v) →
    (v : (P i).T₀.TopSp) → (q : (refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀).TopSp) →
    ((refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀).topStrat q =
        (refineTower T' hT' P hP hLP ρ hρ hρ' hpc hpc₀).topStrat
          ((refineHom T' hT' P hP hLP ρ hρ hρ' hpc hpc₀ i β' hβ').topMap.toFun v) ↔
      ∃ v', (P i).T₀.topStrat v' = (P i).T₀.topStrat v ∧
        (refineHom T' hT' P hP hLP ρ hρ hρ' hpc hpc₀ i β' hβ').topMap.toFun v' = q)
  | 0, _, _, _, _, _, _, _, P, _, _, _, ρ, hρ, hρ', _, _, i, β', hβ', v, q => by
    change ρ q = ρ (β'.toFun v) ↔ ∃ v', (P i).σ₀ v' = (P i).σ₀ v ∧ β'.toFun v' = q
    refine ⟨fun h => ?_, fun ⟨v', hv', e⟩ => ?_⟩
    · obtain ⟨v', h1, h2⟩ := hρ i v q (h.trans (congrArg ρ (hβ' v)))
      exact ⟨v', h1, (hβ' v').trans h2⟩
    · rw [← e]
      exact (congrArg ρ (hβ' v')).trans ((hρ' i v' v hv').trans (congrArg ρ (hβ' v)).symm)
  | _ + 1, _, _, _, _, _, T', hT', P, hP, hLP, _, _, hρ, hρ', hpc, hpc₀, i, β', hβ', v, q => by
    have : ∀ i, CompactSpace (P i).B₀ := fun i => (hP i).compact
    have e := pullbackTopHomeo_toPullback
      (refineHom T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
          (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
          (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
          (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
          (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i)) i
          (MeshFamily.refineStratMap (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
            (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base hρ' hpc i β'.lab)
          (fun _ => rfl))
      _ (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
      (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _)
      (MeshFamily.toRefineHom (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base hρ' hpc i β' hβ').toStratMap
      (fun _ => rfl)
      (MeshFamily.toRefineTot (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
      (MeshFamily.continuous_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.ofRefine_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot_ofRefine _ _ _ _ _ _ _)
    refine (topStrat_pullback_eq_iff
      (refineTower T'.2 hT'.2 (fun i => (P i).down) (fun i => (hP i).down) hLP.2
        (MeshFamily.refineLab (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
          (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
        (MeshFamily.refineLab_sat _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.refineLab_comp _ _ _ _ _ _ _ hρ' hpc)
        (MeshFamily.isPreconnected_refineLab _ _ _ _ _ _ _ hρ' hpc hpc₀)
        (fun i => MeshFamily.isPreconnected_tot_preimage (hP i).closed.1.2 (hpc₀ i)))
      (MeshFamily.ofRefine (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
      (MeshFamily.continuous_ofRefine _ _ _ _ _ _ _) id
      (MeshFamily.refineLab_ofRefine _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot (fun i => (P i).b.1) hT'.1 (fun i => (hP i).closed.1)
        (fun i => (hP i).injβ) (fun i => (hP i).inj.1) hρ hLP.2.base)
      (MeshFamily.continuous_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.ofRefine_toRefineTot _ _ _ _ _ _ _)
      (MeshFamily.toRefineTot_ofRefine _ _ _ _ _ _ _) Function.injective_id q
      ((refineHom T' hT' P hP hLP _ hρ hρ' hpc hpc₀ i β' hβ').topMap.toFun v)).trans ?_
    erw [e v]
    refine (topStrat_refineTower_iff T'.2 hT'.2 _ _ hLP.2 _ _ _ _ _ i _ _ v _).trans ?_
    refine exists_congr fun v' => and_congr_right fun _ => ?_
    erw [← e v']
    exact (pullbackTopHomeo _ _ _ _ _ _ _ _ _).injective.eq_iff

end MeshTower

/-! ### The top space of the refined tower of a framed subdivision -/

variable {n : ℕ}

open Classical in
/-- **The top space of the refined tower of a framed subdivision is the top space of
`cellMsh X`** (`MeshTower.refineTopHomeo`). -/
def subdivTopHomeo (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    (subdivTower Y X F h hinj htop).TopSp ≃ₜ (cellMsh X).TopSp :=
  have : Finite Y.X := inferInstance
  MeshTower.refineTopHomeo (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)

open Classical in
/-- **The cellwise maps into the refined tower, on top spaces**: followed by `subdivTopHomeo`,
they are the cellwise maps into `cellMsh X`. -/
theorem subdivTopHomeo_subdivHom (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X)
    (p : (cellMsh (Y.flSubcell y)).TopSp) :
    subdivTopHomeo Y X F h hinj htop ((subdivHom Y X F h hinj htop y).topMap.toFun p) =
      (h y).topMap.toFun p :=
  have : Finite Y.X := inferInstance
  MeshTower.refineTopHomeo_refineHom (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)
    y _ _ p

open Classical in
/-- The top strata of the refined tower of a framed subdivision are the images of the top strata
of the cell meshes (`MeshTower.topStrat_refineTower_iff`). -/
theorem topStrat_subdivTower_iff (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X)
    (p : (cellMsh (Y.flSubcell y)).TopSp) (q : (subdivTower Y X F h hinj htop).TopSp) :
    (subdivTower Y X F h hinj htop).topStrat q =
        (subdivTower Y X F h hinj htop).topStrat ((subdivHom Y X F h hinj htop y).topMap.toFun p) ↔
      ∃ p' : (cellMsh (Y.flSubcell y)).TopSp,
        (cellMsh (Y.flSubcell y)).topStrat p' = (cellMsh (Y.flSubcell y)).topStrat p ∧
        (subdivHom Y X F h hinj htop y).topMap.toFun p' = q :=
  have : Finite Y.X := inferInstance
  MeshTower.topStrat_refineTower_iff (cellMsh X) (isClosedTower_cellMsh X) (cellImgPiece Y X h)
    (isGood_cellImgPiece Y X h hinj) (levelPartition_cellImgPiece Y X F h hinj htop) pointStrat
    (fun _ _ b' _ => ⟨b', rfl, rfl⟩) (fun _ _ _ _ => rfl)
    (fun _ => Set.subsingleton_of_subsingleton.isPreconnected)
    (fun _ _ => Set.Subsingleton.isPreconnected fun a _ b _ => Subsingleton.elim (α := PUnit) a b)
    y _ _ p q

open Classical in
/-- The cell of `Y` of a point of the top space of `cellMsh X`: the least vertex of its image in
`|Δ Y|` under the inverse of the framed subdivision. -/
def subdivLab (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X)) (p : (cellMsh X).TopSp) : Y.X :=
  OrdReal.leastVertex (F.toHomeomorph.symm ((cellModel X).φ p))

open Classical in
lemma subdivLab_topMap (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (y : Y.X)
    (p : (cellMsh (Y.flSubcell y)).TopSp) :
    subdivLab Y X F ((h y).topMap.toFun p) =
      (OrdReal.leastVertex ((cellModel (Y.flSubcell y)).φ p) : Ici y).1 := by
  rw [subdivLab, htop y p]
  change OrdReal.leastVertex (F.toHomeomorph.symm (F.toHomeomorph
    ((OrdReal.cellIncl y).toFun ((cellModel (Y.flSubcell y)).φ p)))) = _
  rw [Homeomorph.symm_apply_apply]
  exact (OrdReal.cellIncl y).comm _

open Classical in
/-- Every point of the top space of `cellMsh X` lies in the image of the cell mesh of every cell
below its cell. -/
lemma exists_topMap_eq_of_le (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (p : (cellMsh X).TopSp) {y : Y.X}
    (hy : y ≤ subdivLab Y X F p) :
    ∃ r : (cellMsh (Y.flSubcell y)).TopSp, (h y).topMap.toFun r = p := by
  obtain ⟨x', hx'⟩ := OrdReal.exists_cellIncl_eq_of_le _ hy
  refine ⟨(cellModel (Y.flSubcell y)).φ.symm x', (cellModel X).φ.injective ?_⟩
  rw [htop]
  have e : (cellModel (Y.flSubcell y)).φ ((cellModel (Y.flSubcell y)).φ.symm x') = x' :=
    Homeomorph.apply_symm_apply _ x'
  refine (congrArg (fun z => F.toHomeomorph ((OrdReal.cellIncl y).toFun z)) e).trans ?_
  rw [hx']
  exact F.toHomeomorph.apply_symm_apply _

open Classical in
/-- **The top strata of the refined tower of a framed subdivision are the cells of `Y`**: two
points lie in one top stratum exactly when they have the same cell (`subdivLab`). -/
theorem topStrat_subdivTower_eq_iff (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p))
    (q q' : (subdivTower Y X F h hinj htop).TopSp) :
    (subdivTower Y X F h hinj htop).topStrat q = (subdivTower Y X F h hinj htop).topStrat q' ↔
      subdivLab Y X F (subdivTopHomeo Y X F h hinj htop q) =
        subdivLab Y X F (subdivTopHomeo Y X F h hinj htop q') := by
  have key : ∀ (y : Y.X) (r : (cellMsh (Y.flSubcell y)).TopSp),
      (subdivTower Y X F h hinj htop).topStrat q = (subdivTower Y X F h hinj htop).topStrat
        ((subdivHom Y X F h hinj htop y).topMap.toFun r) ↔
      subdivLab Y X F (subdivTopHomeo Y X F h hinj htop q) = subdivLab Y X F
        (subdivTopHomeo Y X F h hinj htop ((subdivHom Y X F h hinj htop y).topMap.toFun r)) := by
    intro y r
    have hlab : ∀ r' : (cellMsh (Y.flSubcell y)).TopSp,
        subdivLab Y X F (subdivTopHomeo Y X F h hinj htop
          ((subdivHom Y X F h hinj htop y).topMap.toFun r')) =
          (OrdReal.leastVertex ((cellModel (Y.flSubcell y)).φ r') : Ici y).1 := fun r' => by
      rw [subdivTopHomeo_subdivHom]
      exact subdivLab_topMap Y X F h htop y r'
    have hstrat : ∀ r₁ r₂ : (cellMsh (Y.flSubcell y)).TopSp,
        (cellMsh (Y.flSubcell y)).topStrat r₁ = (cellMsh (Y.flSubcell y)).topStrat r₂ ↔
          (OrdReal.leastVertex ((cellModel (Y.flSubcell y)).φ r₁) : Ici y).1 =
            (OrdReal.leastVertex ((cellModel (Y.flSubcell y)).φ r₂) : Ici y).1 := fun r₁ r₂ => by
      rw [(cellModel _).label, (cellModel _).label, (cellModel _).injective.eq_iff]
      exact Subtype.ext_iff
    rw [topStrat_subdivTower_iff Y X F h hinj htop y r q, hlab]
    constructor
    · rintro ⟨r', hr', rfl⟩
      rw [hlab]
      exact (hstrat r' r).1 hr'
    · intro he
      obtain ⟨r', hr''⟩ := exists_topMap_eq_of_le Y X F h htop
        (subdivTopHomeo Y X F h hinj htop q) (y := y)
        (he ▸ (OrdReal.leastVertex ((cellModel (Y.flSubcell y)).φ r) : Ici y).2)
      have hr'q : (subdivHom Y X F h hinj htop y).topMap.toFun r' = q :=
        (subdivTopHomeo Y X F h hinj htop).injective
          ((subdivTopHomeo_subdivHom Y X F h hinj htop y r').trans hr'')
      refine ⟨r', (hstrat r' r).2 ?_, hr'q⟩
      rw [← hlab, hr'q]
      exact he
  obtain ⟨r, hr⟩ := exists_topMap_eq_of_le Y X F h htop (subdivTopHomeo Y X F h hinj htop q')
    (le_refl _)
  have hq' : (subdivHom Y X F h hinj htop _).topMap.toFun r = q' :=
    (subdivTopHomeo Y X F h hinj htop).injective
      ((subdivTopHomeo_subdivHom Y X F h hinj htop _ r).trans hr)
  have := key _ r
  rw [hq'] at this
  exact this

open Classical in
/-- A point of the top space of the refined tower of a framed subdivision in the stratum of the
cell `z` of `Y`: the image of the vertex `z` of the cell mesh of `Y^{≥ z}`. -/
def subdivPt (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (z : Y.X) :
    (subdivTower Y X F h hinj htop).TopSp :=
  (subdivTopHomeo Y X F h hinj htop).symm
    ((h z).topMap.toFun ((cellModel (Y.flSubcell z)).pt ⟨z, le_rfl⟩))

open Classical in
lemma subdivLab_subdivPt (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) (z : Y.X) :
    subdivLab Y X F (subdivTopHomeo Y X F h hinj htop (subdivPt Y X F h hinj htop z)) = z := by
  rw [subdivPt, Homeomorph.apply_symm_apply, subdivLab_topMap Y X F h htop]
  exact congrArg Subtype.val ((cellModel (Y.flSubcell z)).leastVertex_pt ⟨z, le_rfl⟩)

open Classical in
/-- **The top space of the refined tower of a framed subdivision is a cellular model of `Y`**:
through `subdivTopHomeo`, the cellular model of `X` and the inverse of the framed subdivision,
it is `|Δ Y|`, and its top strata are the images of the open dual cells of `Y`
(`topStrat_subdivTower_eq_iff`). -/
def subdivModel (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    CellModel (subdivTower Y X F h hinj htop).topStrat Y.X where
  φ := (subdivTopHomeo Y X F h hinj htop).trans ((cellModel X).φ.trans F.toHomeomorph.symm)
  ι z := (subdivTower Y X F h hinj htop).topStrat (subdivPt Y X F h hinj htop z)
  injective a b hab := by
    have := (topStrat_subdivTower_eq_iff Y X F h hinj htop _ _).1 hab
    rwa [subdivLab_subdivPt, subdivLab_subdivPt] at this
  label x := (topStrat_subdivTower_eq_iff Y X F h hinj htop _ _).2 (by
    rw [subdivLab_subdivPt]; rfl)

open Classical in
/-- **The top entrance path poset of the refined tower of a framed subdivision is the cellular
poset of `Y`** (`CellModel.fposIso` of `subdivModel`; the order is the face order of `Y`). -/
def subdivFposIso (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    FPos (subdivTower Y X F h hinj htop).topStrat ≃o Y.X :=
  (subdivModel Y X F h hinj htop).fposIso

namespace NMesh

/-- **The cellular poset of the mesh complex is the top entrance path poset** of a closed
`n`-mesh (`MeshTower.topIso`, through the rebasing over the point). -/
def meshCplxTopIso (M : NMesh n) (hM : M.IsClosedTower) :
    (meshCplx M hM).obj.X ≃o FPos M.topStrat :=
  (FCT.Truss.Tower.Iso.top (FCT.Truss.Tower.reBaseIso
    (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)) ptIso)).trans
    (MeshTower.topIso M _)

end NMesh

open Classical in
/-- **The cellular poset of the mesh complex of the refined tower of a framed subdivision is the
cellular poset of `Y`.** -/
def subdivCplxIso (Y : FrCellComplex.{0} n) (X : FlFrCellComplex.{0} n)
    (F : CrsMap (OrdReal.leastVertex : OrdReal Y.X → Y.X)
      (OrdReal.leastVertex : OrdReal X.obj.X → X.obj.X))
    (h : ∀ y : Y.X, (cellMsh (Y.flSubcell y)).Hom (cellMsh X) (StratMap.id pointStrat))
    (hinj : ∀ y, (h y).IsLevelInj)
    (htop : ∀ y p, (cellModel X).φ ((h y).topMap.toFun p) =
      (F.cellRestr y).toFun ((cellModel (Y.flSubcell y)).φ p)) :
    (NMesh.meshCplx (subdivTower Y X F h hinj htop)
      (isClosedTower_subdivTower Y X F h hinj htop)).obj.X ≃o Y.X :=
  (NMesh.meshCplxTopIso _ _).trans (subdivFposIso Y X F h hinj htop)

end FCT.Mesh
