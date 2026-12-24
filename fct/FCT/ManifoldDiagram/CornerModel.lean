module

public import FCT.ManifoldDiagram.CornerNormal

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
