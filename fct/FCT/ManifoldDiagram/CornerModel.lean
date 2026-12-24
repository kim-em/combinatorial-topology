module

public import FCT.ManifoldDiagram.CornerNormal
public import FCT.ManifoldDiagram.ClosedStarMesh

/-!
# The corner model `𝕀^σ × cone` is compact combinatorially conical

MD arXiv:2208.13758, Lemma 2.3.1 (1) and (2) in the compact case, on meshes, as used in the
framed ⇒ combinatorial direction of Thm. 2.3.8.  The truss form (`LSTower.isCompactCombConicalAt_cornerShift`)
is read on the model mesh `𝕀^σ × N₀` through `ETrs (𝕀^σ × N₀) ≅ 𝕋^σ × ETrs N₀`; corner cells are
detected by dimension signatures and the cone point by its label.

* `Tower.proj_pullTop_toSnoc`, `Tower.dimSig_pull_toSnoc`: pullbacks of towers, read bottom-up, lie
  over the base map and keep signatures.
* `MeshTower.topFlat_fst`; `NMesh.dimSig_cellOf_famCons_zero`, `dimSig_cellOf_famCons_succ`,
  `topFlat_famCons_zero`: the signature of a cell of `F × M` is the parity of the height of its
  bottom coordinate, followed by the signature of the cell of its projection to `M`.
* **`NMesh.dimSig_cellOf_cornerMeshIter`**: at the closed end of a half-open corner coordinate the
  cell of a point of `𝕀^σ × M` is singular at that level.
* `LSTower.dimSig_cornerConsProj`, `isCornerCell_of_dimSig`, **`isCornerCellShift_of_dimSig`**:
  corner cells of `𝕋^σ × U` are the cells singular at every half-open corner level.
* `LSTower.isCompRefining_of_injective`: injective relabellings are component-refining.
* **`NMesh.isCompactCombConicalAt_cone`**: the cone point of an open cone is compact combinatorially
  conical, in any open refining mesh.
* **`NMesh.isCompactCombConicalAt_cornerModel`**: for an open mesh `N₀` refining an open cone on
  `𝕀^{m+1}`, the stratified entrance path truss of `𝕀^σ × N₀`, for any stratification with the
  strata of the cone on the last `m + 1` coordinates, is compact combinatorially conical at every
  point whose cone coordinates vanish and whose half-open corner coordinates are at the closed ends.
* `NMesh.mem_cornerSuppIter_cubes`, `mem_cornerCubeSupp_iff`: the supports of `𝕀^σ × 𝕀^{m+1}` and
  of `𝕀^σ` are corner cubes; `NMesh.refines_cornerMeshIter`: `𝕀^σ × N₀` refines every
  stratification pulled back from one refined by `N₀`.
* `LSTower.isCornerCone_of_zero`, `isCompactCombConicalAt_of_zero`, `IsCornerCellUnit`,
  **`isCompactCombConicalAt_cornerUnit`**: corner trusses over a point are compact combinatorially
  conical at their corner cells; `NMesh.dimSig_cellOf_cornerCubeMesh`,
  **`isCompactCombConicalAt_cornerCubeModel`**: the pure corner model, on meshes.
* **`NMesh.isCompactCombConicalAt_model`** (with `_pos`, `_zero`): MD Lemma 2.3.1 in the compact
  case in the form used by Thm. 2.3.8 (the compact analogue of `coneCrit_model`).  For a tame link,
  in every bundle mesh refining the model `𝕀^σ × cone(g)` on the corner cube, the stratified
  entrance path truss is compact combinatorially conical at every corner cone point (cone
  coordinates zero, half-open corner coordinates at the closed ends).  By mesh independence the
  mesh may be taken to be `𝕀^σ × N₀`, or the corner cube mesh if the cone is a point.
  `isEntrAntisymm_cornerConeLabel`: the model is posetal if the link is.
* **`NMesh.CompactTameFramedConicalAt`**: compact framed conicality at a corner point with a tame
  posetal link, whose neighbourhood descends to refining bundle meshes with a cell-tracking lower
  embedding of entrance path trusses (the compact analogue of `TameFramedConicalAt`).
* **`NMesh.IsClosedNormalizedOf.isCompactCombMDiag_of_compactTame`**: MD Thm. 2.3.8, framed ⇒
  combinatorial, for compact tame neighbourhoods; **`isCompactCombMDiag_iff_of_compactTame`**:
  the iff `N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z`, given that compact framed
  conical points are compact tame framed conical (the compact form of MD Rmk. 2.1.9).
* `NMesh.compactTameFramedConicalAt_model`: the model is compact tame framed conical at its corner
  cone points, so the tame notion is not vacuous.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory FCT.Truss

namespace FCT.Truss.Tower

universe u

/-- **Pullbacks of towers lie over the base map.** -/
theorem proj_pullTop_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → (G : B' →o B) → (t : Tower n B) →
    (e : (pull G t).top) → t.toSnoc.proj (pullTop G t e) = G ((pull G t).toSnoc.proj e)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, G, ⟨E, p, t⟩, e => by
    change (STower.cons p t.toSnoc).proj _ = G ((STower.cons (p.pullback G)
      (pull (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t).toSnoc).proj e)
    rw [STower.proj_cons, STower.proj_cons]
    have ih := proj_pullTop_toSnoc (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t e
    exact (congrArg p.proj ih).trans
      ((pull (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t).toSnoc.proj e).2.symm

/-- **Pullbacks of towers keep signatures**, read bottom-up. -/
theorem dimSig_pull_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → (G : B' →o B) → (t : Tower n B) →
    (e : (pull G t).top) → (pull G t).toSnoc.dimSig e = t.toSnoc.dimSig (pullTop G t e)
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | _ + 1, _, _, G, ⟨E, p, t⟩, e => by
    have h₁ := STower.dimSig_cons (p.pullback G) (pull (B' := PartOrd.of (Bundle.PullTotal p G))
      (p.pullSnd G) t).toSnoc (e : (pull (B' := PartOrd.of (Bundle.PullTotal p G))
      (p.pullSnd G) t).top)
    have h₂ := STower.dimSig_cons p t.toSnoc (pullTop (B' := PartOrd.of (Bundle.PullTotal p G))
      (p.pullSnd G) t e)
    refine h₁.trans (h₂.trans ?_).symm
    rw [← dimSig_pull_toSnoc (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t e,
      proj_pullTop_toSnoc (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t e,
      Bundle.dim_pullback]
    rfl

end FCT.Truss.Tower


namespace FCT.Mesh

namespace MeshTower

universe u v

/-- **The base point of a top point is the first part of its flattening.** -/
theorem topFlat_fst : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → (p : T.TopSp) → (T.topFlat p).1.1 = T.baseMap p
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, ⟨F, T⟩, p => by
    change ((T.topFlat p).1.1).1.1 = (T.baseMap p).1.1
    rw [topFlat_fst T p]

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ} (F : MeshFamily pointStrat.{0, 0}) (M : NMesh n)

/-- **The bottom signature entry of a cell of `F × M`** is read off the height of the bottom
coordinate in `F`. -/
theorem dimSig_cellOf_famCons_zero (hM' : (famCons F M).HasEntrBundles)
    (p : (famCons F M).TopSp) :
    (ETrsGen (famCons F M) hM').toSnoc.dimSig (cellOf _ hM' p) 0 =
      if (F.tot ((famPull F M).baseMap p)).2 % 2 = 0 then 1 else 0 := by
  have h := STower.dimSig_cons (B := PartOrd.of (FPos pointStrat.{0, 0}))
    (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hM'.1) (ETrsGen (famPull F M) hM'.2).toSnoc
    (cellAt (famPull F M) hM'.2 p)
  refine (congrFun h 0).trans ?_
  rw [Fin.cons_zero, proj_cellAt (famPull F M) hM'.2 p]
  rfl

/-- **Above the bottom, the signature of a cell of `F × M` is that of the cell of its projection
to `M`.** -/
theorem dimSig_cellOf_famCons_succ (hM : M.HasEntrBundles) (hM' : (famCons F M).HasEntrBundles)
    (p : (famCons F M).TopSp) (j : Fin n) :
    (ETrsGen (famCons F M) hM').toSnoc.dimSig (cellOf _ hM' p) j.succ =
      (ETrsGen M hM).toSnoc.dimSig (cellOf M hM (famTop F M p)) j := by
  have h := STower.dimSig_cons (B := PartOrd.of (FPos pointStrat.{0, 0}))
    (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hM'.1) (ETrsGen (famPull F M) hM'.2).toSnoc
    (cellAt (famPull F M) hM'.2 p)
  refine (congrFun h j.succ).trans ?_
  rw [Fin.cons_succ, ← famCellMap_cellOf F M hM hM' p]
  exact (congrFun (Tower.Iso.dimSig_toSnoc (etrsFamPullIso F M hM hM') _).symm j).trans
    (congrFun (Tower.dimSig_pull_toSnoc _ _ _) j)

/-- The bottom coordinate of a point of `F × M` is the fibre coordinate of its base point. -/
theorem topFlat_famCons_zero (p : (famCons F M).TopSp) :
    ((famCons F M).topFlat p).1.2 0 = ((famPull F M).baseMap p).1.2 := by
  exact congrArg (fun x : F.total => x.1.2) (topFlat_fst (famPull F M) p)

/-- **At an end of a half-open corner the bottom level of a cell is singular.** -/
theorem dimSig_cellOf_cornerCons_zero (c : Corner) (hc : c ≠ .mid)
    (hM' : (cornerCons c M).HasEntrBundles) (p : (cornerCons c M).TopSp)
    (hp : ((cornerCons c M).topFlat p).1.2 0 ∉ Ioo (-1 : ℝ) 1) :
    (ETrsGen (cornerCons c M) hM').toSnoc.dimSig (cellOf _ hM' p) 0 = 0 := by
  rw [dimSig_cellOf_famCons_zero]
  set b := (famPull (MeshFamily.cornerFam c) M).baseMap p
  have hb : b.1.2 ∈ c.interval := (MeshFamily.mem_supp_cornerFam c).1 b.2
  rw [topFlat_famCons_zero] at hp
  have hcut : b.1.2 ∈ (MeshFamily.cornerFam c).cutSet b.1.1 := by
    rw [MeshFamily.mem_cutSet]
    cases c with
    | mid => exact absurd rfl hc
    | lo =>
      refine ⟨0, Nat.one_pos, ?_⟩
      obtain ⟨h₁, h₂⟩ := hb
      have : b.1.2 = -1 := by
        by_contra hne
        exact hp ⟨lt_of_le_of_ne h₁ (Ne.symm hne), h₂⟩
      rw [this]
      rfl
    | hi =>
      refine ⟨0, Nat.one_pos, ?_⟩
      obtain ⟨h₁, h₂⟩ := hb
      have : b.1.2 = 1 := by
        by_contra hne
        exact hp ⟨h₁, lt_of_le_of_ne h₂ hne⟩
      rw [this]
      rfl
  have hodd : (MeshFamily.cornerFam c).height b.1.1 b.1.2 % 2 = 1 := by
    simp only [MeshFamily.height, hcut, ↓reduceIte]
    omega
  change (if (MeshFamily.cornerFam c).height b.1.1 b.1.2 % 2 = 0 then (1 : Fin 2) else 0) = 0
  rw [hodd]
  rfl

variable {m : ℕ} {M₀ : NMesh (m + 1)} (hB : M₀.IsBundleTower) (hL : M₀.HasSingularLimits)

/-- **At the ends of the half-open corners of `𝕀^σ × M` cells are singular** at those levels. -/
theorem dimSig_cellOf_cornerMeshIter : (k : ℕ) → (σ : Fin k → Corner) →
    (p : (cornerMeshIter M₀ k σ).TopSp) → (j : Fin k) → σ j ≠ .mid →
    ((cornerMeshIter M₀ k σ).topFlat p).1.2 ⟨j, by omega⟩ ∉ Ioo (-1 : ℝ) 1 →
    (ETrsGen (cornerMeshIter M₀ k σ) (hasEntrBundles_cornerMeshIter hB hL k σ)).toSnoc.dimSig
      (cellOf _ (hasEntrBundles_cornerMeshIter hB hL k σ) p) ⟨j, by omega⟩ = 0
  | 0, _, _, j, _, _ => j.elim0
  | k + 1, σ, p, j, hj, hp => by
    refine Fin.cases (motive := fun j : Fin (k + 1) => σ j ≠ .mid →
      ((cornerMeshIter M₀ (k + 1) σ).topFlat p).1.2 ⟨j, by omega⟩ ∉ Ioo (-1 : ℝ) 1 →
      (ETrsGen (cornerMeshIter M₀ (k + 1) σ)
        (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ)).toSnoc.dimSig
        (cellOf _ (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ) p) ⟨j, by omega⟩ = 0)
      ?_ ?_ j hj hp
    · intro h0 hp0
      exact dimSig_cellOf_cornerCons_zero _ (σ 0) h0 _ p hp0
    · intro j hj hpj
      have e : (⟨(j.succ : Fin (k + 1)), by omega⟩ : Fin (m + k + 1 + 1)) =
          (⟨j, by omega⟩ : Fin (m + k + 1)).succ := Fin.ext (by simp)
      rw [e]
      refine (dimSig_cellOf_famCons_succ (MeshFamily.cornerFam (σ 0)) (cornerMeshIter M₀ k (Fin.tail σ))
        (hasEntrBundles_cornerMeshIter hB hL k (Fin.tail σ))
        (hasEntrBundles_cornerMeshIter hB hL (k + 1) σ) p _).trans ?_
      refine dimSig_cellOf_cornerMeshIter k (Fin.tail σ) _ j hj ?_
      rw [topFlat_famTop (MeshFamily.cornerFam (σ 0)) (cornerMeshIter M₀ k (Fin.tail σ))
        (p : (famCons (MeshFamily.cornerFam (σ 0)) (cornerMeshIter M₀ k (Fin.tail σ))).TopSp)]
      rw [e] at hpj
      exact hpj

end NMesh

end FCT.Mesh

namespace FCT.Truss.LSTower

universe u u₁ v₁

variable {B : PartOrd.{0}} {C : Type u₁} [Category.{v₁} C]

/-- Above the bottom entry, `𝕋^c × A` has the signature of `A` at the projection. -/
theorem dimSig_cornerConsProj {m : ℕ} (c : Corner) (A : LSTower B m C)
    (y : (cornerCons c A).top) (i : Fin m) :
    A.tower.dimSig (cornerConsProj c A y) i = (cornerCons c A).tower.dimSig y i.succ := by
  cases c with
  | mid =>
    have := STower.dimSig_cons (Bundle.unit B) A.tower (y : A.top)
    exact ((congrFun this i.succ).trans (Fin.cons_succ _ _ _)).symm
  | lo =>
    have := STower.dimSig_cons (halfBundle 0 B) (A.tower.pull (halfProj 0 B))
      (y : STower.pullTop A.tower (halfProj 0 B))
    refine (((congrFun this i.succ).trans (Fin.cons_succ _ _ _)).trans ?_).symm
    exact congrFun (STower.dimSig_pull A.tower (halfProj 0 B) _) i
  | hi =>
    have := STower.dimSig_cons (halfBundle 1 B) (A.tower.pull (halfProj 1 B))
      (y : STower.pullTop A.tower (halfProj 1 B))
    refine (((congrFun this i.succ).trans (Fin.cons_succ _ _ _)).trans ?_).symm
    exact congrFun (STower.dimSig_pull A.tower (halfProj 1 B) _) i

/-- **Corner cells are read off the bottom signature entry.** -/
theorem isCornerCell_of_dimSig {m : ℕ} (c : Corner) (A : LSTower B m C)
    (y : (cornerCons c A).top) (h : c ≠ .mid → (cornerCons c A).tower.dimSig y 0 = 0) :
    IsCornerCell c A y := by
  cases c with
  | mid => trivial
  | lo =>
    have := STower.dimSig_cons (halfBundle 0 B) (A.tower.pull (halfProj 0 B))
      (y : STower.pullTop A.tower (halfProj 0 B))
    exact (congrFun this 0).symm.trans (h (by decide))
  | hi =>
    have := STower.dimSig_cons (halfBundle 1 B) (A.tower.pull (halfProj 1 B))
      (y : STower.pullTop A.tower (halfProj 1 B))
    exact (congrFun this 0).symm.trans (h (by decide))

/-- **Corner cells of `𝕋^σ × U` are read off the signature**: cells singular at every half-open
corner level. -/
theorem isCornerCellShift_of_dimSig {m : ℕ} (U : LSTower B (m + 1) C) : (k : ℕ) →
    (σ : Fin k → Corner) → (y : (U.cornerShift k σ).top) →
    (∀ j : Fin k, σ j ≠ .mid → (U.cornerShift k σ).tower.dimSig y ⟨j, by omega⟩ = 0) →
    IsCornerCellShift U k σ y
  | 0, _, _, _ => trivial
  | k + 1, σ, y, h => by
    refine ⟨isCornerCell_of_dimSig (σ 0) _ y fun h0 => h 0 h0, ?_⟩
    refine isCornerCellShift_of_dimSig U k (Fin.tail σ) _ fun j hj => ?_
    refine (dimSig_cornerConsProj (σ 0) (U.cornerShift k (Fin.tail σ)) y _).trans ?_
    have e : (⟨j, by omega⟩ : Fin (m + k + 1)).succ =
        (⟨(j.succ : Fin (k + 1)), by omega⟩ : Fin (m + k + 1 + 1)) := Fin.ext (by simp)
    rw [e]
    exact h j.succ hj

end FCT.Truss.LSTower


namespace FCT.Truss.LSTower

universe u₁ u₂

variable {B : PartOrd.{0}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- **Injective relabellings are component-refining.** -/
theorem isCompRefining_of_injective (A : LSTower B n Q) {π : Q →o P}
    (hπ : Function.Injective π) : A.IsCompRefining π := by
  intro a b hab
  induction hab with
  | refl => rfl
  | tail _ hst _ => exact (hπ hst.2.1).symm

end FCT.Truss.LSTower

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {m : ℕ} {J : Type*} {g : (Fin (m + 1) → ℝ) → Option J}

/-- **The cone point of an open cone is compact combinatorially conical**, in any open mesh
refining the cone (MD arXiv:2208.13758, Lemma 2.3.1 (2), compact form): on fibrewise-open
trusses compact combinatorial conicality is the cone criterion. -/
theorem isCompactCombConicalAt_cone (hg : IsConeStrat g)
    [Fact (IsEntrAntisymm (fun v : cubes (m + 1) (Fin.last (m + 1)) => g v.1))] (N : NMesh (m + 1))
    (hO : N.IsOpenTower) (hR : N.Refines (cubes (m + 1)) (fun v => g v.1))
    (z : cubes (m + 1) (Fin.last (m + 1))) (hz : z.1 = 0) :
    (N.strTruss (N.hasEntrBundlesOpen hO) hR).IsCompactCombConicalAt
      (cellOf N (N.hasEntrBundlesOpen hO) ((N.zHomeo hR.supp).symm z)) := by
  have hA : (N.strTruss (N.hasEntrBundlesOpen hO) hR).tower.IsFibOpen :=
    Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen N hO (N.hasEntrBundlesOpen hO))
  exact (LSTower.isCompactCombConicalAt_iff_of_isFibOpen _ hA _).2
    ((LSTower.isCombConicalAt_iff _ hA _).2 (coneCrit_cone hg N hO hR z hz))

/-- **The corner model `𝕀^σ × cone` is compact combinatorially conical at its corner cone
points** (MD arXiv:2208.13758, Lemma 2.3.1 (1) and (2), compact case, as used in the framed ⇒
combinatorial direction of Thm. 2.3.8).  Let `N₀` be an open mesh refining an open cone `g` on
`𝕀^{m+1}`, and let the corner product `𝕀^σ × N₀` refine a stratification `f` of its supports `W`
whose strata are those of `g` on the last `m + 1` coordinates.  At a point `w` whose last `m + 1`
coordinates vanish and whose half-open corner coordinates lie at the closed ends, the stratified
entrance path truss of `𝕀^σ × N₀` is compact combinatorially conical. -/
theorem isCompactCombConicalAt_cornerModel (hg : IsConeStrat g)
    [Fact (IsEntrAntisymm (fun v : cubes (m + 1) (Fin.last (m + 1)) => g v.1))] (N₀ : NMesh (m + 1))
    (hO : N₀.IsOpenTower) (hR₀ : N₀.Refines (cubes (m + 1)) (fun v => g v.1))
    (k : ℕ) (σ : Fin k → Corner) {W : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)} {I : Type*}
    (f : W (Fin.last (m + k + 1)) → I) [Fact (IsEntrAntisymm f)]
    (hR : (cornerMeshIter N₀ k σ).Refines W f)
    (hf : ∀ w w' : W (Fin.last (m + k + 1)), f w = f w' ↔
      g (fun i => w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩) =
        g (fun i => w'.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩))
    (w : W (Fin.last (m + k + 1)))
    (hw0 : ∀ i : Fin (m + 1), w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩ = 0)
    (hwc : ∀ j : Fin k, σ j ≠ .mid → w.1 ⟨j, by simp only [Fin.val_last]; omega⟩ ∉ Ioo (-1 : ℝ) 1) :
    ((cornerMeshIter N₀ k σ).strTruss (hasEntrBundles_cornerMeshIter hO.isBundleTower
        (hasSingularLimits_of_isOpenTower N₀ hO) k σ) hR).IsCompactCombConicalAt
      (cellOf _ (hasEntrBundles_cornerMeshIter hO.isBundleTower
        (hasSingularLimits_of_isOpenTower N₀ hO) k σ) (((cornerMeshIter N₀ k σ).zHomeo hR.supp).symm w)) := by
  have hB₀ := hO.isBundleTower
  have hL₀ := hasSingularLimits_of_isOpenTower N₀ hO
  have hM₀ : N₀.HasEntrBundles := hasEntrBundles_of_isBundleTower N₀ hB₀ hL₀
  set P := cornerMeshIter N₀ k σ
  have hP := hasEntrBundles_cornerMeshIter hB₀ hL₀ k σ
  have hY := hR₀.supp
  have hWσ := mem_cornerMeshIter_iff hY k σ
  set g₀ : cubes (m + 1) (Fin.last (m + 1)) → Option J := fun v => g v.1
  -- the projection to the cone coordinates
  let wσ : W (Fin.last (m + k + 1)) → cornerSuppIter (cubes (m + 1)) k σ (Fin.last (m + k + 1)) :=
    fun w => ⟨w.1, (hWσ _ _).1 ((hR.supp _ _).2 w.2)⟩
  let τ : W (Fin.last (m + k + 1)) → cubes (m + 1) (Fin.last (m + 1)) :=
    fun w => cornerTailIter k σ (wσ w)
  have hτv : ∀ w i, (τ w).1 i = w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩ := fun w i =>
    cornerTailIter_val k σ (wσ w) i
  have hτ : Continuous τ := by
    refine continuous_induced_rng.2 ?_
    have e : (Subtype.val ∘ τ) = fun w : W (Fin.last (m + k + 1)) =>
        fun i : Fin (m + 1) => w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩ :=
      funext fun w => funext fun i => hτv w i
    rw [e]
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtypeVal
  have hfg : ∀ w w', f w = f w' ↔ g₀ (τ w) = g₀ (τ w') := by
    intro w w'
    rw [hf]
    change _ ↔ g (τ w).1 = g (τ w').1
    rw [show (τ w).1 = _ from funext (hτv w), show (τ w').1 = _ from funext (hτv w')]
    exact Iff.rfl
  let ψ : FPos f →o FPos g₀ := refineMap τ hτ fun w w' h => (hfg w w').1 h
  have hψ : Function.Injective ψ := by
    intro a b h
    rw [← FPos.of_rep a, ← FPos.of_rep b] at h ⊢
    rw [refineMap_of, refineMap_of] at h
    exact Subtype.ext ((hfg _ _).2 (congrArg Subtype.val h))
  -- step A: relabel along the injective map `ψ`
  refine (LSTower.isCompactCombConicalAt_relabel_iff (π := ψ) _
    (LSTower.isCompRefining_of_injective _ hψ)).1 ?_
  -- step B: the relabelled truss is `ETrs (𝕀^σ × N₀)` labelled through the cell map
  set L : (ETrsGen N₀ hM₀).top ⥤ FPos g₀ := (N₀.strLabel hM₀ hR₀).monotone.functor
  have hpp : ∀ q : P.TopSp, P.zHomeo hWσ q = wσ (P.zHomeo hR.supp q) := fun q => rfl
  have hsym : ∀ z, (P.zHomeo hWσ).symm (wσ z) = (P.zHomeo hR.supp).symm z := by
    intro z
    apply (P.zHomeo hWσ).injective
    rw [Homeomorph.apply_symm_apply, hpp, Homeomorph.apply_symm_apply]
  have hct : ∀ z, cornerTop k σ ((P.zHomeo hR.supp).symm z) = (N₀.zHomeo hY).symm (τ z) := by
    intro z
    rw [← hsym, Homeomorph.eq_symm_apply]
    exact zHomeo_cornerTop hY k σ (wσ z)
  have hlab : ((P.strTruss hP hR).relabel ψ).label = cornerLab hB₀ hL₀ L k σ := by
    refine CategoryTheory.Functor.ext (fun e => ?_) fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨z, rfl⟩ := exists_cellOf_eq P hP hR e
    change ψ (P.strLabel hP hR _) = _
    rw [strLabel_cellOf, cornerLab_obj, cornerCellMap_cellOf]
    change refineMap τ hτ _ (FPos.of f z) = N₀.strLabel hM₀ hR₀ _
    rw [refineMap_of, hct, strLabel_cellOf]
  let c₀ : LSTower.Coarsening ((P.strTruss hP hR).relabel ψ)
      ((ETrsGen P hP).toLS (cornerLab hB₀ hL₀ L k σ)) :=
    LSTower.Coarsening.ofLabel _ _ hlab
  have hc₀ : c₀.IsIso := ⟨LSTower.Coarsening.ofLabel _ _ hlab.symm, LSTower.Coarsening.eq_id _,
    LSTower.Coarsening.eq_id _⟩
  refine (hc₀.isEP.isCompactCombConicalAt_iff _).1 ?_
  -- step C: `ETrs (𝕀^σ × N₀) ≅ 𝕋^σ × ETrs N₀`
  obtain ⟨g₁, hg₁⟩ := exists_isIso_etrsCornerMeshIter hB₀ hL₀ L k σ
  refine (hg₁.isEP.isCompactCombConicalAt_iff _).1 ?_
  -- step D: corner cells of `𝕋^σ × U` over the cone point
  refine LSTower.isCompactCombConicalAt_cornerShift _ k σ _ ?_ ?_
  · refine LSTower.isCornerCellShift_of_dimSig _ k σ _ fun j hj => ?_
    rw [hg₁.dimSig_eq]
    refine dimSig_cellOf_cornerMeshIter hB₀ hL₀ k σ _ j hj ?_
    rw [topFlat_zHomeo_symm]
    exact hwc j hj
  · set u := LSTower.cornerShiftProj _ k σ (g₁.toFun (cellOf P hP ((P.zHomeo hR.supp).symm w)))
    have hu : N₀.strLabel hM₀ hR₀ u = FPos.of g₀ (τ w) := by
      have h₂ := CategoryTheory.Functor.congr_obj g₁.label (cellOf P hP ((P.zHomeo hR.supp).symm w))
      change (LSTower.cornerShift _ k σ).label.obj _ = (cornerLab hB₀ hL₀ L k σ).obj _ at h₂
      rw [LSTower.cornerShift_label_obj, cornerLab_obj, cornerCellMap_cellOf, hct] at h₂
      refine h₂.trans ?_
      exact strLabel_cellOf N₀ hM₀ hR₀ (τ w)
    have hτ0 : (τ w).1 = 0 := funext fun i => (hτv w i).trans (hw0 i)
    have hue : u = cellOf N₀ hM₀ ((N₀.zHomeo hY).symm (τ w)) := by
      set r := (topIso N₀ hM₀ u).rep
      have hr : N₀.strLabel hM₀ hR₀ u = FPos.of g₀ (N₀.zHomeo hY r) := by
        change refineMap (N₀.zHomeo hR₀.supp) (N₀.zHomeo hR₀.supp).continuous hR₀.strat
          (topIso N₀ hM₀ u) = _
        conv_lhs => rw [← FPos.of_rep (topIso N₀ hM₀ u)]
        exact refineMap_of _
      have he : g (N₀.zHomeo hY r).1 = g (τ w).1 := congrArg Subtype.val (hr.symm.trans hu)
      rw [hτ0, hg.zero, hg.eq_none_iff] at he
      have hr' : r = (N₀.zHomeo hY).symm (τ w) := by
        rw [Homeomorph.eq_symm_apply]
        exact Subtype.ext (he.trans hτ0.symm)
      change u = (topIso N₀ hM₀).symm (FPos.of N₀.topStrat _)
      rw [← hr', FPos.of_rep]
      exact ((topIso N₀ hM₀).symm_apply_apply u).symm
    change ((ETrsGen N₀ hM₀).toLS L).IsCompactCombConicalAt u
    rw [hue]
    exact isCompactCombConicalAt_cone hg N₀ hO hR₀ (τ w) hτ0
end NMesh

end FCT.Mesh

namespace FCT.Mesh

namespace NMesh

open MeshTower

/-- The corner type of `𝕀^σ × 𝕀^{m+1}` at a coordinate: `σ` on the first `k`, open above. -/
def cornerAt {k : ℕ} (σ : Fin k → Corner) (i : ℕ) : Corner :=
  if h : i < k then σ ⟨i, h⟩ else .mid

lemma cornerAt_zero {k : ℕ} (σ : Fin (k + 1) → Corner) : cornerAt σ 0 = σ 0 := by
  simp [cornerAt]

lemma cornerAt_succ {k : ℕ} (σ : Fin (k + 1) → Corner) (i : ℕ) :
    cornerAt σ (i + 1) = cornerAt (Fin.tail σ) i := by
  by_cases h : i < k
  · simp [cornerAt, h, Fin.tail]
  · simp [cornerAt, h]

variable {m : ℕ}

/-- **The stages of `𝕀^σ × 𝕀^{m+1}` are corner cubes.** -/
theorem mem_cornerSuppIter_cubes : (k : ℕ) → (σ : Fin k → Corner) →
    ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ),
      v ∈ cornerSuppIter (cubes (m + 1)) k σ j ↔ ∀ i : Fin j, v i ∈ (cornerAt σ i).interval
  | 0, σ, j, v => by
    change v ∈ openCube j ↔ _
    simp only [cornerAt, Nat.not_lt_zero, ↓reduceDIte]
    rfl
  | k + 1, σ, j, v => by
    refine Fin.cases (motive := fun j : Fin (m + (k + 1) + 1 + 1) => ∀ v : Fin j → ℝ,
      v ∈ cornerSuppIter (cubes (m + 1)) (k + 1) σ j ↔ ∀ i : Fin j, v i ∈ (cornerAt σ i).interval)
      ?_ (fun j v => ?_) j v
    · intro v
      exact ⟨fun _ i => i.elim0, fun _ => mem_univ _⟩
    · refine (mem_cornerSuppCons_succ (σ 0) j v).trans ?_
      rw [mem_cornerSuppIter_cubes k (Fin.tail σ) j (Fin.tail v)]
      change _ ↔ ∀ i : Fin (j + 1), v i ∈ (cornerAt σ i).interval
      rw [Fin.forall_fin_succ]
      simp only [Fin.val_zero, cornerAt_zero, Fin.val_succ, cornerAt_succ]
      rfl

/-- **`𝕀^σ × N₀` refines every stratification of its supports pulled back from a stratification
refined by `N₀`.** -/
theorem refines_cornerMeshIter {N₀ : NMesh (m + 1)} (hB₀ : N₀.IsBundleTower)
    (hL₀ : N₀.HasSingularLimits) {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)} {I₀ : Type*}
    {f₀ : Y (Fin.last (m + 1)) → I₀} (hR₀ : N₀.Refines Y f₀) (k : ℕ) (σ : Fin k → Corner)
    {W : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hW : ∀ j v, v ∈ cornerSuppIter Y k σ j ↔ v ∈ W j) {I : Type*}
    (f : W (Fin.last (m + k + 1)) → I)
    (hf : ∀ w w' : W (Fin.last (m + k + 1)),
      f₀ (cornerTailIter k σ ⟨w.1, (hW _ _).2 w.2⟩) =
        f₀ (cornerTailIter k σ ⟨w'.1, (hW _ _).2 w'.2⟩) → f w = f w') :
    (cornerMeshIter N₀ k σ).Refines W f where
  supp j v := (mem_cornerMeshIter_iff hR₀.supp k σ j v).trans (hW j v)
  le := by
    have hM₀ : N₀.HasEntrBundles := hasEntrBundles_of_isBundleTower N₀ hB₀ hL₀
    have hP := hasEntrBundles_cornerMeshIter hB₀ hL₀ k σ
    set P := cornerMeshIter N₀ k σ
    have hWσ := mem_cornerMeshIter_iff hR₀.supp k σ
    have hsupp : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), P.Mem j ((), v) ↔ v ∈ W j :=
      fun j v => (hWσ j v).trans (hW j v)
    have hsym : ∀ w : W (Fin.last (m + k + 1)), (P.zHomeo hsupp).symm w =
        (P.zHomeo hWσ).symm ⟨w.1, (hW _ _).2 w.2⟩ := fun w => by
      apply (P.zHomeo hWσ).injective
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (congrArg Prod.snd (topFlat_zHomeo_symm (N := P) hsupp w))
    have key : ∀ w : W (Fin.last (m + k + 1)), f₀ (cornerTailIter k σ ⟨w.1, (hW _ _).2 w.2⟩) =
        f₀ (N₀.zHomeo hR₀.supp (cornerTop k σ ((P.zHomeo hsupp).symm w))) := fun w => by
      rw [hsym, zHomeo_cornerTop]
    rintro x y (h | h)
    · subst h; rfl
    · apply hf
      rw [key, key]
      apply hR₀.strat
      have hxy : P.topStrat ((P.zHomeo hsupp).symm x) = P.topStrat ((P.zHomeo hsupp).symm y) := by
        refine (rel_topFlat P _ _).1 ?_
        rw [topFlat_zHomeo_symm, topFlat_zHomeo_symm]
        exact h
      have hc : cellOf P hP ((P.zHomeo hsupp).symm x) = cellOf P hP ((P.zHomeo hsupp).symm y) :=
        congrArg (topIso P hP).symm (Subtype.ext hxy)
      have hc' := congrArg (cornerCellMap hB₀ hL₀ k σ) hc
      rw [cornerCellMap_cellOf, cornerCellMap_cellOf] at hc'
      exact congrArg Subtype.val ((topIso N₀ hM₀).symm.injective hc')

/-- **The corner model is compact combinatorially conical at its corner cone points, in every
refining bundle mesh** (MD arXiv:2208.13758, Lemma 2.3.1 (1) and (2), compact case, as used in
Thm. 2.3.8; the compact analogue of `coneCrit_model`): if the link is tame (the open cone on `g`
has an open refining mesh), then in every bundle mesh refining the model `𝕀^σ × cone(g)` on the
corner cube, `σ` open above `k`, the stratified entrance path truss is compact combinatorially
conical at every point of `𝕀^σ × 0` whose half-open corner coordinates are at the closed ends.
Here the cone has positive dimension `m`; `isCompactCombConicalAt_model` covers all `m`.  By mesh
independence the mesh may be taken to be
`𝕀^σ × N₀` (`isCompactCombConicalAt_cornerModel`). -/
theorem isCompactCombConicalAt_model_pos {n k m : ℕ} (h : k + m = n) (hm : 0 < m)
    (σ : Fin n → Corner) (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) {J : Type}
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g)
    [Fact (IsEntrAntisymm (cornerConeLabel (σ := σ) k m h g))]
    (hl : ∃ N₀ : NMesh m, N₀.IsOpenTower ∧
      ∃ (_ : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)),
        N₀.Refines (cubes m) (fun v => g v.1))
    (P : NMesh n) (hPB : P.IsBundleTower) (hP : P.HasEntrBundles)
    (hR : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g))
    (p : cornerCube (Corner.restr σ (Fin.last n))) (hp0 : ∀ j : Fin n, k ≤ j.val → p.1 j = 0)
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) :
    (P.strTruss hP hR).IsCompactCombConicalAt (cellOf P hP ((P.zHomeo hR.supp).symm p)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain rfl : n = m + k + 1 := by omega
  obtain ⟨N₀, hO, hanti, hR₀⟩ := hl
  have : Fact (IsEntrAntisymm (fun v : cubes (m + 1) (Fin.last (m + 1)) => g v.1)) := ⟨hanti⟩
  have hB₀ := hO.isBundleTower
  have hL₀ := hasSingularLimits_of_isOpenTower N₀ hO
  set σk : Fin k → Corner := fun i => σ ⟨i, by omega⟩
  have hca : ∀ (i : ℕ) (hi : i < m + k + 1), cornerAt σk i = σ ⟨i, hi⟩ := by
    intro i hi
    by_cases hik : i < k
    · simp only [cornerAt, hik, ↓reduceDIte, σk]
    · simp only [cornerAt, hik, ↓reduceDIte]
      exact (hσ _ (by simp only; omega)).symm
  have hW : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ),
      v ∈ cornerSuppIter (cubes (m + 1)) k σk j ↔ v ∈ cornerCube (Corner.restr σ j) := by
    intro j v
    rw [mem_cornerSuppIter_cubes]
    refine forall_congr' fun i => ?_
    rw [hca i (lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.1 j.isLt))]
    rfl
  have hR' : (cornerMeshIter N₀ k σk).Refines (fun j => cornerCube (Corner.restr σ j))
      (cornerConeLabel k (m + 1) h g) := by
    refine refines_cornerMeshIter hB₀ hL₀ hR₀ k σk hW _ fun w w' e => ?_
    change g _ = g _ at e
    change g _ = g _
    rw [show (cornerTailIter k σk ⟨w.1, (hW _ _).2 w.2⟩).1 = _ from funext (cornerTailIter_val _ _ _),
      show (cornerTailIter k σk ⟨w'.1, (hW _ _).2 w'.2⟩).1 = _ from
        funext (cornerTailIter_val _ _ _)] at e
    exact e
  have hBP := isBundleTower_cornerMeshIter hB₀ hL₀ k σk
  refine (isCompactCombConicalAt_cellOf_iff
    (regEndsMono_cornerMeshIter (MeshTower.IsOpenTower.regEndsMono hO) k σk) hR'.supp P
    (cornerMeshIter N₀ k σk) hPB hBP.1 hP (hasEntrBundles_cornerMeshIter hB₀ hL₀ k σk) hR hR'
    p).2 ?_
  exact isCompactCombConicalAt_cornerModel hg N₀ hO hR₀ k σk _ hR' (fun _ _ => Iff.rfl) p
    (fun i => hp0 _ (by simp only; omega)) (fun j hj => hpc _ hj)

end NMesh

end FCT.Mesh

namespace FCT.Truss.LSTower

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C]

/-- **Height-zero towers over a point are corner cones** (the point cone, `k = n = 0`). -/
theorem isCornerCone_of_zero {B : PartOrd.{0}} [Subsingleton B] (b₀ : B) (N : LSTower B 0 C) :
    N.IsCornerCone := by
  obtain ⟨F, T, L⟩ := N
  cases T
  refine .inl ⟨Fin.elim0, L, ⟨b₀, fun b => (Subsingleton.elim b b₀).le, fun b _ =>
    Subsingleton.elim b b₀⟩, Coarsening.id _, Coarsening.id _, Coarsening.eq_id _,
    Coarsening.eq_id _⟩

variable {P : Type u₁} [PartialOrder P]

/-- **Height-zero towers over a point are compact combinatorially conical everywhere.** -/
theorem isCompactCombConicalAt_of_zero {B : PartOrd.{0}} [Subsingleton B] (A : LSTower B 0 P)
    (x : A.top) : A.IsCompactCombConicalAt x := by
  have : Subsingleton (PartOrd.of (Set.Iic (A.tower.proj x))) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  exact isCornerCone_of_zero (B := PartOrd.of (Set.Iic (A.tower.proj x)))
    ⟨A.tower.proj x, le_rfl⟩ _

/-- **Corner cells of `𝕋^σ`**: corner cells at every corner level. -/
def IsCornerCellUnit {B : PartOrd.{0}} {C : Type*} [Category C] (K : B ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) → (cornerUnit K k σ).top → Prop
  | 0, _, _ => True
  | k + 1, σ, y => IsCornerCell (σ 0) (cornerUnit K k (Fin.tail σ)) y ∧
      IsCornerCellUnit K k (Fin.tail σ) (cornerConsProj (σ 0) _ y)

/-- **Corner cells of `𝕋^σ` are read off the signature.** -/
theorem isCornerCellUnit_of_dimSig {B : PartOrd.{0}} {C : Type*} [Category C] (K : B ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) → (y : (cornerUnit K k σ).top) →
    (∀ j : Fin k, σ j ≠ .mid → (cornerUnit K k σ).tower.dimSig y j = 0) →
    IsCornerCellUnit K k σ y
  | 0, _, _, _ => trivial
  | k + 1, σ, y, h => by
    refine ⟨isCornerCell_of_dimSig (σ 0) _ y fun h0 => h 0 h0, ?_⟩
    refine isCornerCellUnit_of_dimSig K k (Fin.tail σ) _ fun j hj => ?_
    exact (dimSig_cornerConsProj (σ 0) (cornerUnit K k (Fin.tail σ)) y j).trans (h j.succ hj)

/-- **Corner trusses over a point are compact combinatorially conical at their corner cells**
(MD arXiv:2208.13758, Lemma 2.3.1 (1), compact case, the pure corner). -/
theorem isCompactCombConicalAt_cornerUnit {B : PartOrd.{0}} [Subsingleton B] (K : B ⥤ P) :
    (k : ℕ) → (σ : Fin k → Corner) → (y : (cornerUnit K k σ).top) →
      IsCornerCellUnit K k σ y → (cornerUnit K k σ).IsCompactCombConicalAt y
  | 0, _, y, _ => isCompactCombConicalAt_of_zero _ y
  | k + 1, σ, y, ⟨h₀, h₁⟩ => isCompactCombConicalAt_cornerCons (σ 0) _ y h₀
      (isCompactCombConicalAt_cornerUnit K k (Fin.tail σ) _ h₁)

end FCT.Truss.LSTower

namespace FCT.Mesh

namespace NMesh

open MeshTower

/-- **At the ends of the half-open corners of `𝕀^σ` cells are singular** at those levels. -/
theorem dimSig_cellOf_cornerCubeMesh : (k : ℕ) → (σ : Fin k → Corner) →
    (p : (cornerCubeMesh k σ).TopSp) → (j : Fin k) → σ j ≠ .mid →
    ((cornerCubeMesh k σ).topFlat p).1.2 j ∉ Ioo (-1 : ℝ) 1 →
    (ETrsGen (cornerCubeMesh k σ) (hasEntrBundles_cornerCubeMesh k σ)).toSnoc.dimSig
      (cellOf _ (hasEntrBundles_cornerCubeMesh k σ) p) j = 0
  | 0, _, _, j, _, _ => j.elim0
  | k + 1, σ, p, j, hj, hp => by
    refine Fin.cases (motive := fun j : Fin (k + 1) => σ j ≠ .mid →
      ((cornerCubeMesh (k + 1) σ).topFlat p).1.2 j ∉ Ioo (-1 : ℝ) 1 →
      (ETrsGen (cornerCubeMesh (k + 1) σ) (hasEntrBundles_cornerCubeMesh (k + 1) σ)).toSnoc.dimSig
        (cellOf _ (hasEntrBundles_cornerCubeMesh (k + 1) σ) p) j = 0) ?_ ?_ j hj hp
    · intro h0 hp0
      exact dimSig_cellOf_cornerCons_zero _ (σ 0) h0 _ p hp0
    · intro j hj hpj
      refine (dimSig_cellOf_famCons_succ (MeshFamily.cornerFam (σ 0))
        (cornerCubeMesh k (Fin.tail σ)) (hasEntrBundles_cornerCubeMesh k (Fin.tail σ))
        (hasEntrBundles_cornerCubeMesh (k + 1) σ) p _).trans ?_
      refine dimSig_cellOf_cornerCubeMesh k (Fin.tail σ) _ j hj ?_
      rw [topFlat_famTop (MeshFamily.cornerFam (σ 0)) (cornerCubeMesh k (Fin.tail σ))
        (p : (famCons (MeshFamily.cornerFam (σ 0)) (cornerCubeMesh k (Fin.tail σ))).TopSp)]
      exact hpj

/-- **The corner cube `𝕀^σ` is compact combinatorially conical at its corner points**, for a
constant stratification (MD arXiv:2208.13758, Lemma 2.3.1 (1), compact case, the pure corner).
At a point whose half-open corner coordinates are at the closed ends, the stratified entrance path
truss of the corner cube mesh is compact combinatorially conical. -/
theorem isCompactCombConicalAt_cornerCubeModel (k : ℕ) (σ : Fin k → Corner)
    {W : ∀ j : Fin (k + 1), Set (Fin j → ℝ)} {I : Type*} (f : W (Fin.last k) → I)
    [Fact (IsEntrAntisymm f)] (hR : (cornerCubeMesh k σ).Refines W f) (hf : ∀ w w', f w = f w')
    (w : W (Fin.last k)) (hwc : ∀ j : Fin k, σ j ≠ .mid → w.1 j ∉ Ioo (-1 : ℝ) 1) :
    ((cornerCubeMesh k σ).strTruss (hasEntrBundles_cornerCubeMesh k σ) hR).IsCompactCombConicalAt
      (cellOf _ (hasEntrBundles_cornerCubeMesh k σ) (((cornerCubeMesh k σ).zHomeo hR.supp).symm w)) := by
  set P := cornerCubeMesh k σ
  have hP := hasEntrBundles_cornerCubeMesh k σ
  have : Subsingleton (FPos f) := ⟨fun a b => by
    rw [← FPos.of_rep a, ← FPos.of_rep b]
    exact Subtype.ext (hf _ _)⟩
  have : Subsingleton (PartOrd.of (FPos pointStrat.{0, 0})) :=
    ⟨fun a b => MeshFamily.fpos_pointStrat_subsingleton a b⟩
  let K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ FPos f := (Functor.const _).obj (FPos.of f w)
  have hlab : (P.strTruss hP hR).label = cornerCubeLab K k σ :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  let c₀ : LSTower.Coarsening (P.strTruss hP hR) ((ETrsGen P hP).toLS (cornerCubeLab K k σ)) :=
    LSTower.Coarsening.ofLabel _ _ hlab
  have hc₀ : c₀.IsIso := ⟨LSTower.Coarsening.ofLabel _ _ hlab.symm, LSTower.Coarsening.eq_id _,
    LSTower.Coarsening.eq_id _⟩
  refine (hc₀.isEP.isCompactCombConicalAt_iff _).1 ?_
  obtain ⟨g₁, hg₁⟩ := exists_isIso_etrsCornerCubeMesh K k σ
  refine (hg₁.isEP.isCompactCombConicalAt_iff _).1 ?_
  refine LSTower.isCompactCombConicalAt_cornerUnit K k σ _
    (LSTower.isCornerCellUnit_of_dimSig K k σ _ fun j hj => ?_)
  rw [hg₁.dimSig_eq]
  refine dimSig_cellOf_cornerCubeMesh k σ _ j hj ?_
  rw [topFlat_zHomeo_symm]
  exact hwc j hj

end NMesh

end FCT.Mesh


namespace FCT.Mesh

namespace NMesh

open MeshTower

/-- **The stages of the corner cube mesh are corner cubes.** -/
theorem mem_cornerCubeSupp_iff : (k : ℕ) → (σ : Fin k → Corner) →
    ∀ (j : Fin (k + 1)) (v : Fin j → ℝ),
      v ∈ cornerCubeSupp k σ j ↔ ∀ i : Fin j, v i ∈ (cornerAt σ i).interval
  | 0, σ, j, v => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    exact ⟨fun _ i => i.elim0, fun _ => mem_univ _⟩
  | k + 1, σ, j, v => by
    refine Fin.cases (motive := fun j : Fin (k + 1 + 1) => ∀ v : Fin j → ℝ,
      v ∈ cornerCubeSupp (k + 1) σ j ↔ ∀ i : Fin j, v i ∈ (cornerAt σ i).interval)
      ?_ (fun j v => ?_) j v
    · intro v
      exact ⟨fun _ i => i.elim0, fun _ => mem_univ _⟩
    · refine (mem_cornerSuppCons_succ (σ 0) j v).trans ?_
      rw [mem_cornerCubeSupp_iff k (Fin.tail σ) j (Fin.tail v)]
      change _ ↔ ∀ i : Fin (j + 1), v i ∈ (cornerAt σ i).interval
      rw [Fin.forall_fin_succ]
      simp only [Fin.val_zero, cornerAt_zero, Fin.val_succ, cornerAt_succ]
      rfl

lemma cornerAt_eq {n : ℕ} (σ : Fin n → Corner) (i : ℕ) (hi : i < n) :
    cornerAt σ i = σ ⟨i, hi⟩ := by
  simp [cornerAt, hi]

/-- **The pure corner model is compact combinatorially conical at its corner points, in every
refining bundle mesh** (the case `m = 0` of `isCompactCombConicalAt_model`). -/
theorem isCompactCombConicalAt_model_zero {n k : ℕ} (h : k + 0 = n) (σ : Fin n → Corner) {J : Type}
    (g : (Fin 0 → ℝ) → Option J) [Fact (IsEntrAntisymm (cornerConeLabel (σ := σ) k 0 h g))]
    (P : NMesh n) (hPB : P.IsBundleTower) (hP : P.HasEntrBundles)
    (hR : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k 0 h g))
    (p : cornerCube (Corner.restr σ (Fin.last n)))
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) :
    (P.strTruss hP hR).IsCompactCombConicalAt (cellOf P hP ((P.zHomeo hR.supp).symm p)) := by
  have hconst : ∀ w w' : cornerCube (Corner.restr σ (Fin.last n)),
      cornerConeLabel (σ := σ) k 0 h g w = cornerConeLabel (σ := σ) k 0 h g w' :=
    fun _ _ => congrArg g (funext fun i => i.elim0)
  have hW : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ),
      (cornerCubeMesh n σ).Mem j ((), v) ↔ v ∈ cornerCube (Corner.restr σ j) := by
    intro j v
    rw [mem_cornerCubeMesh_iff, mem_cornerCubeSupp_iff]
    refine forall_congr' fun i => ?_
    rw [cornerAt_eq σ i (lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.1 j.isLt))]
    rfl
  have hR' : (cornerCubeMesh n σ).Refines (fun j => cornerCube (Corner.restr σ j))
      (cornerConeLabel k 0 h g) := ⟨hW, fun x y _ => hconst x y⟩
  refine (isCompactCombConicalAt_cellOf_iff (regEndsMono_cornerCubeMesh n σ) hR'.supp P
    (cornerCubeMesh n σ) hPB (isBundleTower_cornerCubeMesh n σ).1 hP
    (hasEntrBundles_cornerCubeMesh n σ) hR hR' p).2 ?_
  exact isCompactCombConicalAt_cornerCubeModel n σ _ hR' hconst p hpc

/-- **The corner model is posetal if the link is**: it is the cone on the last `m` coordinates
pulled back along the projection. -/
theorem isEntrAntisymm_cornerConeLabel {n k m : ℕ} (h : k + m = n) (σ : Fin n → Corner)
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) {J : Type*} {g : (Fin m → ℝ) → Option J}
    (hg : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)) :
    IsEntrAntisymm (cornerConeLabel (σ := σ) k m h g) := by
  let π : cornerCube (Corner.restr σ (Fin.last n)) → cubes m (Fin.last m) :=
    fun p => ⟨fun i => p.1 ⟨k + i, by have := i.isLt; simp only [Fin.val_last] at this ⊢; omega⟩,
      fun i => by
      have := p.2 ⟨k + i, by have := i.isLt; simp only [Fin.val_last] at this ⊢; omega⟩
      change p.1 _ ∈ (σ ⟨k + i, _⟩).interval at this
      rw [hσ _ (by simp only; omega)] at this
      exact this⟩
  have hπ : Continuous π := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtypeVal
  exact isEntrAntisymm_comp hg hπ

/-- **The corner model is compact combinatorially conical at its corner cone points, in every
refining bundle mesh** (MD arXiv:2208.13758, Lemma 2.3.1 (1) and (2), compact case, as used in
Thm. 2.3.8), for a tame link: `isCompactCombConicalAt_model_pos` for cones of positive dimension,
`isCompactCombConicalAt_model_zero` for the pure corner. -/
theorem isCompactCombConicalAt_model {n k m : ℕ} (h : k + m = n)
    (σ : Fin n → Corner) (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) {J : Type}
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g)
    [Fact (IsEntrAntisymm (cornerConeLabel (σ := σ) k m h g))]
    (hl : ∃ N₀ : NMesh m, N₀.IsOpenTower ∧
      ∃ (_ : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)),
        N₀.Refines (cubes m) (fun v => g v.1))
    (P : NMesh n) (hPB : P.IsBundleTower) (hP : P.HasEntrBundles)
    (hR : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g))
    (p : cornerCube (Corner.restr σ (Fin.last n))) (hp0 : ∀ j : Fin n, k ≤ j.val → p.1 j = 0)
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) :
    (P.strTruss hP hR).IsCompactCombConicalAt (cellOf P hP ((P.zHomeo hR.supp).symm p)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isCompactCombConicalAt_model_zero h σ g P hPB hP hR p hpc
  · exact isCompactCombConicalAt_model_pos h hm σ hσ hg hl P hPB hP hR p hp0 hpc

end NMesh

end FCT.Mesh

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- **Compact tame framed conicality at a point** (MD arXiv:2208.13758, Defn. 2.1.11 in its tame
form, as used in the proof of Thm. 2.3.8; the compact analogue of `TameFramedConicalAt`): the
data of `CompactFramedConicalAt` (a corner `σ`, open on the top `m` coordinates, a cone
stratification `g` of `ℝᵐ`, a framed open embedding `U` of `𝕀^σ × (𝕀ᵐ, g)` that is a
substratification), and moreover:
* the chart point `p` is a *corner point*: its half-open corner coordinates are at the closed
  ends (any chart can be shrunk around its point to one of this form);
* the link is tame and posetal: the open cone `(𝕀ᵐ, g)` has an open refining mesh, and its
  entrance path order is antisymmetric;
* the neighbourhood descends to refining meshes: a bundle mesh `P` with singular limits refines
  the model `𝕀^σ × cone(g)` on the corner cube, a bundle mesh `M` refines `f`, and a lower
  embedding of entrance path trusses `ETrs P ↪ ETrs M` carries the cell of every point `v` to
  the cell of `U v`.
As in the open case, the mesh map of MD's tame framed stratified maps is replaced by its
cell-tracking lower embedding, and conservativity and constancy on strata are kept. -/
def CompactTameFramedConicalAt (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) (z : Z (Fin.last n)) : Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (σ : Fin n → Corner) (J : Type) (g : (Fin m → ℝ) → Option J)
    (U : FramedCornerEmb Z σ), (∀ j : Fin n, k ≤ j.val → σ j = .mid) ∧ IsConeStrat g ∧
    (∀ p q, cornerConeLabel k m h g p = cornerConeLabel k m h g q →
      f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | cornerConeLabel k m h g r = cornerConeLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → cornerConeLabel k m h g p = cornerConeLabel k m h g q) ∧
    (∃ p : cornerCube (Corner.restr σ (Fin.last n)), (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧
      (∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) ∧ U.φ _ p = z) ∧
    IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1) ∧
    (∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1)) ∧
    ∃ (M : NMesh n) (_ : M.IsBundleTower) (hM : M.HasEntrBundles) (hR : M.Refines Z f)
      (P : NMesh n) (_ : P.IsBundleTower) (_ : P.HasSingularLimits) (hP : P.HasEntrBundles)
      (hRP : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g))
      (φ : (ETrsGen P hP).top →o (ETrsGen M hM).top),
      (ETrsGen P hP).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ ∧
      ∀ v, φ (cellOf P hP ((P.zHomeo hRP.supp).symm v)) =
        cellOf M hM ((M.zHomeo hR.supp).symm (U.φ _ v))

/-- **Compact tame framed conical points are compact framed conical.** -/
theorem CompactTameFramedConicalAt.compactFramedConicalAt {z : Z (Fin.last n)}
    (h : CompactTameFramedConicalAt Z f z) : CompactFramedConicalAt Z f z := by
  obtain ⟨k, m, hkm, σ, J, g, U, hσ, hg, hs, hcons, ⟨p, hp0, -, hpz⟩, -⟩ := h
  exact ⟨k, m, hkm, σ, J, g, U, hσ, hg, hs, hcons, p, hp0, hpz⟩

variable [Fact (IsEntrAntisymm f)]

/-- **Compact tame framed conicality ⇒ compact combinatorial manifold diagram** (MD
arXiv:2208.13758, Thm. 2.3.8, framed ⇒ combinatorial, for compact tame framed neighbourhoods):
if `f` is compact tame framed conical at every point, every normalized stratified truss of `f`
with respect to closed meshes is a compact combinatorial manifold diagram.  The chart is a
stratified subtruss (`isCompactCombMDiag_of_charts`) and the model is compact combinatorially
conical at its corner cone points (`isCompactCombConicalAt_model`). -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_of_compactTame
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N) (ht : ∀ z, CompactTameFramedConicalAt Z f z) :
    N.IsCompactCombMDiag := by
  refine h.isCompactCombMDiag_of_charts fun z => ?_
  obtain ⟨k, m, hkm, σ, J, g, U, hσ, hg, hs, hcons, ⟨p, hp0, hpc, hpz⟩, hla, ⟨N₀, hO₀, hR₀⟩,
    M, hMB, hM, hR, P, hPB, hPL, hP, hRP, φ, hφ, hc⟩ := ht z
  have hfa : Fact (IsEntrAntisymm (cornerConeLabel (σ := σ) k m hkm g)) :=
    ⟨isEntrAntisymm_cornerConeLabel hkm σ hσ hla⟩
  have hmod := isCompactCombConicalAt_model hkm σ hσ hg ⟨N₀, hO₀, hla, hR₀⟩ P hPB hP hRP p hp0 hpc
  refine ⟨M, hMB, hM, hR, fun j => cornerCube (Corner.restr σ j), Option J,
    cornerConeLabel k m hkm g, hfa, P, hPB, hPL, hP, hRP, U.φ (Fin.last n),
    U.isOpenEmbedding.continuous, hs, hcons, φ, hφ, hc, p, hpz, hmod⟩

/-- **MD Thm. 2.3.8, given compact tame charts** (MD arXiv:2208.13758, Thm. 2.3.8 with the compact
form of Rmk. 2.1.9 as a hypothesis): for a normalized stratified truss `N` of `f` with respect to
closed meshes, compact tame framed conicality everywhere implies that `N` is a compact
combinatorial manifold diagram, which implies compact framed conicality everywhere.  If every
compact framed conical point is compact tame framed conical (`hT`), the three are equivalent. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_iff_of_compactTame
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (h : IsClosedNormalizedOf Z f N)
    (hT : ∀ z, CompactFramedConicalAt Z f z → CompactTameFramedConicalAt Z f z) :
    N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z :=
  ⟨h.compactFramedConicalAt, fun H => h.isCompactCombMDiag_of_compactTame fun z => hT z (H z)⟩

end NMesh

end FCT.Mesh

namespace FCT.Mesh

namespace NMesh

variable {n : ℕ}

/-- **The corner model is compact tame framed conical at its corner cone points**, with respect to
any refining bundle mesh with singular limits, if the link is tame: the identity is a compact tame
framed neighbourhood.  So `CompactTameFramedConicalAt` is not vacuous. -/
theorem compactTameFramedConicalAt_model {k m : ℕ} (h : k + m = n) (σ : Fin n → Corner)
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) {J : Type} {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) (hla : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1))
    (hl : ∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1))
    (P : NMesh n) (hPB : P.IsBundleTower) (hPL : P.HasSingularLimits)
    (hR : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g))
    (p : cornerCube (Corner.restr σ (Fin.last n))) (hp0 : ∀ j : Fin n, k ≤ j.val → p.1 j = 0)
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p.1 j ∉ Ioo (-1 : ℝ) 1) :
    CompactTameFramedConicalAt (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g)
      p := by
  let U : FramedCornerEmb (fun j => cornerCube (Corner.restr σ j)) σ :=
    ⟨fun _ q => q, fun _ _ _ => rfl, IsOpenEmbedding.id⟩
  have hP := MeshTower.hasEntrBundles_of_isBundleTower P hPB hPL
  exact ⟨k, m, h, σ, J, g, U, hσ, hg, fun _ _ e => e, fun _ _ _ e => e, ⟨p, hp0, hpc, rfl⟩, hla,
    hl, P, hPB, hP, hR, P, hPB, hPL, hP, hR, OrderHom.id, STower.IsLowerEmbOver.refl _,
    fun _ => rfl⟩

end NMesh

end FCT.Mesh
