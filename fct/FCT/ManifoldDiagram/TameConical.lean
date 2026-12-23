module

public import FCT.ManifoldDiagram.CellConverse
public import FCT.ManifoldDiagram.ConeInvariance

/-!
# Tame framed conicality ⇒ combinatorial conicality

MD arXiv:2208.13758, Thm. 2.3.3 (1), for tame framed tubular neighbourhoods.

* **`MeshTower.exists_lift_of_strat`**: over a base point in the stratum of the base point of `p`
  there is a point of the top total space in the stratum of `p`.
* **`MeshTower.exists_ne_of_dimSig_eq_one`**, **`NMesh.dimSig_cellOf_eq_zero`**: a cell regular at
  some level has two points; so a cell that is a single point is singular at every level (the
  converse of `NMesh.eq_of_fpos_eq_of_dimSig`).
* **`NMesh.coneCrit_cone`**: MD Lemma 2.3.1 (2) in the form needed, for any open mesh refining an
  open cone `cone(l)` on `𝕀ᵐ`: the cell of the cone point satisfies the cone criterion.  The cone
  point is its own stratum, so the cone criterion is the transversality of its (zero) dimension
  signature (`LSTower.coneCrit_iff_of_isOwnStratum`).
* **`NMesh.coneCrit_cellOf_iff`**: the cone criterion at the cell of a point does not depend on
  the open refining mesh (both meshes coarsen onto the coarsest one, and the cone criterion is
  invariant under coarsenings, `LSTower.Coarsening.coneCrit_iff`).
* **`NMesh.coneCrit_model`**: in any open mesh refining the model `𝕀ᵏ × cone(l)` with a tame link,
  the cells of points of `𝕀ᵏ × 0` satisfy the cone criterion.
* **`NMesh.TameFramedConicalAt`** (MD Defn. 2.1.3, tame form, as used in Rmk. 2.1.9 and
  Thm. 2.3.3): framed conicality with a tame posetal link whose neighbourhood descends to a lower
  embedding of entrance path trusses of open refining meshes, tracking cells;
  **`tameFramedConicalAt_model`**: the model is tame framed conical at `𝕀ᵏ × 0`.
  Fields that follow from the others are not asked for: the labels of the subtruss
  (**`lowerEmbOfCells`**) and the antisymmetry of the model (**`isEntrAntisymm_coneLabel`**, from
  **`isEntrAntisymm_comp`**).  The definition's docstring lists exactly how it differs from MD's
  notion (the mesh map is replaced by its cell-tracking lower embedding into the given mesh; the
  open rather than the closed cone is asked to be tame) and why conservativity, constancy on
  strata and the tame link are kept.
* **`NMesh.coneCrit_of_tameFramedConicalAt`**, **`isCombConicalAt_of_tameFramedConicalAt`**,
  **`coneCrit_of_isTameFramedConicalAt`**: MD Thm. 2.3.3 (1), framed conical ⇒ combinatorially
  conical, for tame neighbourhoods and any `k ≤ n`.  No (epi, mono)-factorization is needed: the
  cone criterion is invariant under labelled lower embeddings and under coarsenings separately.
* **`NMesh.IsNormalizedOf.isCombMDiag_of_isTameFramedConicalAt`**,
  **`IsNormalizedOf.framedConicalAt_of_isCombMDiag`**, **`IsNormalizedOf.tame_imp_comb_imp_framed`**:
  for normalized stratified trusses with respect to open meshes, tame framed conical everywhere ⇒
  combinatorial manifold diagram ⇒ framed conical everywhere.
-/

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory FCT.Truss

namespace FCT.Mesh

namespace MeshTower

universe u v

/-- **Lifting along a stratum of the base**: over a base point in the stratum of the base point of
`p` there is a point of the top total space in the stratum of `p`. -/
theorem exists_lift_of_strat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → (p : T.TopSp) → (b' : B) → σ b' = σ (T.baseMap p) →
    ∃ q : T.TopSp, T.baseMap q = b' ∧ T.topStrat q = T.topStrat p
  | 0, _, _, _, _, _, _, b', h => ⟨b', rfl, h⟩
  | _ + 1, _, _, _, σ, ⟨F, T⟩, p, b', h => by
    set c : F.total := T.baseMap p
    have hc : σ c.1.1 = σ b' := h.symm
    obtain ⟨y, hy, hh⟩ := F.exists_height b' (k := F.height c.1.1 c.1.2)
      (by rw [← hc]; exact F.minH_le_height c.2) (by rw [← hc]; exact F.height_le_maxH c.2)
    let c' : F.total := ⟨(b', y), hy⟩
    have htot : F.tot c' = F.tot (T.baseMap p) := Prod.ext hc.symm hh
    obtain ⟨q, hq, hq'⟩ := exists_lift_of_strat T p c' htot
    exact ⟨q, by change (T.baseMap q).1.1 = b'; rw [hq], hq'⟩

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- **A cell regular at some level has two points.** -/
theorem exists_ne_of_dimSig_eq_one : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) →
    (hT : T.HasEntrBundles) → (p : T.TopSp) → (i : Fin n) →
    (ETrsGen T hT).toSnoc.dimSig (cellAt T hT p) i = 1 →
    ∃ q, q ≠ p ∧ T.topStrat q = T.topStrat p
  | 0, _, _, _, _, _, _, _, _, i, _ => i.elim0
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, p, i, h => by
    have h' : (STower.cons (B := PartOrd.of (FPos _)) (E := PartOrd.of (FPos F.tot))
        (F.entrBundleGen hF) (ETrsGen T hT).toSnoc).dimSig (cellAt T hT p) i = 1 := h
    rw [STower.dimSig_cons] at h'
    refine Fin.cases (motive := fun i => Fin.cons (α := fun _ => Fin 2) _ _ i = 1 → _) ?_
      (fun j hj => ?_) i h'
    · intro h0
      rw [Fin.cons_zero, proj_cellAt T hT p] at h0
      change (if (F.tot (T.baseMap p)).2 % 2 = 0 then (1 : Fin 2) else 0) = 1 at h0
      set c : F.total := T.baseMap p
      have hev : F.height c.1.1 c.1.2 % 2 = 0 := by
        by_contra hne
        simp only [show ¬ (F.tot c).2 % 2 = 0 from hne, ↓reduceIte] at h0
        exact absurd h0 (by decide)
      have hcut : c.1.2 ∉ F.cutSet c.1.1 := by
        intro hm
        have : F.height c.1.1 c.1.2 % 2 = 1 := by
          simp only [MeshFamily.height, hm, ↓reduceIte]; omega
        omega
      obtain ⟨y', hy', hlt, hh⟩ := F.exists_lt_height_eq c.2 hcut
      let c' : F.total := ⟨(c.1.1, y'), hy'⟩
      have htot : F.tot c' = F.tot c := Prod.ext rfl hh
      obtain ⟨q, hq, hq'⟩ := exists_lift_of_strat T p c' htot
      refine ⟨q, fun he => ?_, hq'⟩
      have : c' = c := by rw [← hq, he]
      have := congrArg (fun r : F.total => r.1.2) this
      exact absurd this (ne_of_lt hlt)
    · rw [Fin.cons_succ] at hj
      exact exists_ne_of_dimSig_eq_one T hT p j hj

end MeshTower

namespace NMesh

variable {n : ℕ}

/-- **A cell that is a single point is singular at every level** (the converse of
`NMesh.eq_of_fpos_eq_of_dimSig`). -/
theorem dimSig_cellOf_eq_zero (M : NMesh n) (hM : M.HasEntrBundles) (p : M.TopSp)
    (hpt : ∀ q, M.topStrat q = M.topStrat p → q = p) (i : Fin n) :
    (ETrsGen M hM).toSnoc.dimSig (cellOf M hM p) i = 0 := by
  rcases OneTrussStr.fin2_eq_zero_or_one ((ETrsGen M hM).toSnoc.dimSig (cellOf M hM p) i) with
    h | h
  · exact h
  · obtain ⟨q, hq, hq'⟩ := MeshTower.exists_ne_of_dimSig_eq_one M hM p i h
    exact absurd (hpt q hq') hq


end NMesh

end FCT.Mesh

/-! ### Relabelling along injective maps -/

namespace FCT.Truss.LSTower

universe u u₁ u₂

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- **Relabelling along an injective monotone map preserves and reflects the cone criterion.** -/
theorem coneCrit_relabel_of_injective (A : LSTower B n P) {π : P →o Q}
    (hπ : Function.Injective π) (x : A.top) : (A.relabel π).ConeCrit x ↔ A.ConeCrit x :=
  coneCrit_relabel_iff x fun _ _ h => hπ h.label_eq.symm

end FCT.Truss.LSTower

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
  [Fact (IsEntrAntisymm f)]

/-- **Mesh coarsenings over the identity of the support carry the cell of a point to the cell of
the same point.** -/
theorem strCoarsening_cellOf {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (hR : M.Refines Z f) (hR' : M'.Refines Z f)
    (Φ : StageMap M M' (StratMap.id pointStrat.{0, 0}))
    (hΦ : ∀ x, M'.supHomeo hR'.supp (Φ.φ n le_rfl x) = M.supHomeo hR.supp x)
    (z : Z (Fin.last n)) :
    (strCoarsening hM hM' hR hR' Φ hΦ).toFun (cellOf M hM ((M.zHomeo hR.supp).symm z)) =
      cellOf M' hM' ((M'.zHomeo hR'.supp).symm z) := by
  change (ETrsGen.map hM hM' (homOfStage Φ)).top _ = _
  rw [map_top_cellOf hM hM' (homOfStage Φ)]
  congr 1
  apply (M'.zHomeo hR'.supp).injective
  rw [Homeomorph.apply_symm_apply]
  change M'.supHomeo hR'.supp (M'.topFlat _) = z
  rw [topFlat_topMap_homOfStage, hΦ]
  change M.zHomeo hR.supp ((M.zHomeo hR.supp).symm z) = z
  exact Homeomorph.apply_symm_apply _ _

/-- **The cone criterion at the cell of a point does not depend on the open refining mesh**
(compare MD arXiv:2208.13758, the passage to `NFTrs` in the proof of Thm. 2.3.3): both meshes
coarsen to the coarsest open refining mesh of `f` (DD arXiv:2112.14700, Thm 5.27), carrying the
cell of `z` to the cell of `z`, and coarsenings preserve and reflect the cone criterion. -/
theorem coneCrit_cellOf_iff (M₁ M₂ : NMesh n) (hO₁ : M₁.IsOpenTower) (hO₂ : M₂.IsOpenTower)
    (hR₁ : M₁.Refines Z f) (hR₂ : M₂.Refines Z f) (z : Z (Fin.last n)) :
    (M₁.strTruss (M₁.hasEntrBundlesOpen hO₁) hR₁).ConeCrit
        (cellOf M₁ _ ((M₁.zHomeo hR₁.supp).symm z)) ↔
      (M₂.strTruss (M₂.hasEntrBundlesOpen hO₂) hR₂).ConeCrit
        (cellOf M₂ _ ((M₂.zHomeo hR₂.supp).symm z)) := by
  obtain ⟨m, hm, -⟩ := exists_coarsest_openMesh f
    ⟨_, IsNormalizedOf.mem_refining hO₁.isBundleTower (fun _ ↦ hO₁) hR₁⟩
  obtain ⟨C, -, hCo, hCZ, hCm, hCf⟩ := hm.mem
  have hC : C.HasEntrBundles := C.hasEntrBundlesOpen (hCo trivial)
  have hRC : C.Refines Z f := ⟨hCZ, by rw [← hCm]; exact hCf⟩
  have key : ∀ (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f),
      (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit
          (cellOf M _ ((M.zHomeo hR.supp).symm z)) ↔
        (C.strTruss hC hRC).ConeCrit (cellOf C hC ((C.zHomeo hRC.supp).symm z)) := by
    intro M hO hR
    have hle : ∀ k x y, M.Rel k x y → C.Rel k x y :=
      rel_of_forall_stageSetoid_le hR.supp hCZ fun k ↦ by
        rw [← hCm k]
        exact hm.le _ (IsNormalizedOf.mem_refining hO.isBundleTower (fun _ ↦ hO) hR) k
    let d := strCoarsening (M.hasEntrBundlesOpen hO) hC hR hRC
      (stageMapOfLE M C (mem_iff_of_support hR.supp hCZ) hle) fun _ ↦ rfl
    exact (d.coneCrit_iff _).symm.trans (iff_of_eq (congrArg _ (strCoarsening_cellOf _ _ _ _ _ _ z)))
  rw [key M₁ hO₁ hR₁, key M₂ hO₂ hR₂]

omit [Fact (IsEntrAntisymm f)] in
/-- **Two descriptions of the support of the same mesh give the same cone criterion**: if the
supports are identified by `ι` (the identity on vectors) and the strata of `f` and `g` correspond,
the two stratified entrance path trusses differ by an injective relabelling. -/
theorem coneCrit_iff_of_refines_two (M : NMesh n) (hM : M.HasEntrBundles)
    [Fact (IsEntrAntisymm f)] {J : Type*} {g : W (Fin.last n) → J} [Fact (IsEntrAntisymm g)]
    (hR : M.Refines Z f) (hR' : M.Refines W g) (ι : Z (Fin.last n) → W (Fin.last n))
    (hι : Continuous ι) (hz : ∀ p, M.zHomeo hR'.supp p = ι (M.zHomeo hR.supp p))
    (hfg : ∀ z z', f z = f z' ↔ g (ι z) = g (ι z')) (x : (ETrsGen M hM).top) :
    (M.strTruss hM hR').ConeCrit x ↔ (M.strTruss hM hR).ConeCrit x := by
  let φ : FPos f →o FPos g := refineMap ι hι fun z z' h ↦ (hfg z z').1 h
  have hφ : Function.Injective φ := by
    intro a b h
    rw [← FPos.of_rep a, ← FPos.of_rep b] at h ⊢
    rw [refineMap_of, refineMap_of] at h
    exact Subtype.ext ((hfg _ _).2 (congrArg Subtype.val h))
  have hlab : ∀ e, (M.strTruss hM hR').label.obj e = ((M.strTruss hM hR).relabel φ).label.obj e := by
    intro e
    change M.strLabel hM hR' e = φ (M.strLabel hM hR e)
    change refineMap (M.zHomeo hR'.supp) (M.zHomeo hR'.supp).continuous hR'.strat (topIso M hM e) =
      φ (refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat (topIso M hM e))
    rw [← FPos.of_rep (topIso M hM e), refineMap_of, refineMap_of, refineMap_of, hz]
  refine Iff.trans ?_ (LSTower.coneCrit_relabel_of_injective (M.strTruss hM hR) hφ x)
  exact LSTower.coneCrit_congr_of_le (T := (M.strTruss hM hR).top)
    (S := (M.strTruss hM hR).tower) x fun y _ ↦ hlab y


/-! ### The model `𝕀ᵏ × cone(l)` (MD Lemma 2.3.1) -/

section Model

variable {m : ℕ} {J : Type*} {g : (Fin m → ℝ) → Option J}

/-- **The cone point of an open cone satisfies the cone criterion**, for any open mesh refining
the cone (MD arXiv:2208.13758, Lemma 2.3.1 (2), in the form needed for Thm. 2.3.3): the cone
point is its own stratum, so its cell is a point (singular at every level) alone in its label. -/
theorem coneCrit_cone (hg : IsConeStrat g)
    [Fact (IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1))] (N : NMesh m)
    (hO : N.IsOpenTower) (hR : N.Refines (cubes m) (fun v => g v.1)) (z : cubes m (Fin.last m))
    (hz : z.1 = 0) :
    (N.strTruss (N.hasEntrBundlesOpen hO) hR).ConeCrit
      (cellOf N _ ((N.zHomeo hR.supp).symm z)) := by
  set hM := N.hasEntrBundlesOpen hO
  set A := N.strTruss hM hR
  set p₀ := (N.zHomeo hR.supp).symm z
  have hA : A.tower.IsFibOpen := Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen N hO _)
  have key : ∀ w : N.TopSp, g (N.zHomeo hR.supp w).1 = g z.1 → w = p₀ := by
    intro w hw
    rw [hz, hg.zero, hg.eq_none_iff] at hw
    apply (N.zHomeo hR.supp).injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hw.trans hz.symm)
  have hlab : ∀ y : (ETrsGen N hM).top, A.label.obj y =
      FPos.of (fun v : cubes m (Fin.last m) => g v.1) (N.zHomeo hR.supp (topIso N hM y).rep) := by
    intro y
    change refineMap (f := fun v : cubes m (Fin.last m) => g v.1) (N.zHomeo hR.supp)
      (N.zHomeo hR.supp).continuous hR.strat (topIso N hM y) = _
    conv_lhs => rw [← FPos.of_rep (topIso N hM y)]
    exact refineMap_of _
  have hx : A.label.obj (cellOf N hM p₀) =
      FPos.of (fun v : cubes m (Fin.last m) => g v.1) z := strLabel_cellOf N hM hR z
  refine (A.coneCrit_iff_of_isOwnStratum hA (cellOf N hM p₀) fun y _ hy => ?_).2 ?_
  swap
  · have h0 := dimSig_cellOf_eq_zero N hM p₀ fun q hq => key q
      ((hR.strat q p₀ hq).trans (by rw [Homeomorph.apply_symm_apply]))
    have h0' : ∀ i, A.tower.dimSig (cellOf N hM p₀) i = 0 := h0
    have ht : totalDim (A.tower.dimSig (cellOf N hM p₀)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h0' i]; rfl
    intro i
    simp only [h0' i, ht]
    simp
  · have hy' := (hlab y).symm.trans (hy.trans hx)
    have hw := key _ (congrArg Subtype.val hy')
    change y = (topIso N hM).symm (FPos.of N.topStrat p₀)
    rw [← hw, FPos.of_rep]
    exact ((topIso N hM).symm_apply_apply (y : (ETrsGen N hM).top)).symm

end Model

/-! ### Cube factors on meshes -/

/-- **The cone criterion at a point of `𝕀 × M` is the cone criterion at its projection**
(MD arXiv:2208.13758, Lemma 2.3.1 (1), cell by cell): `ETrs (𝕀 × M)` coarsens onto
`O𝕋¹ × ETrs M`, carrying cells to cells. -/
theorem coneCrit_cubeCons_iff {Z : ∀ k : Fin (n + 1 + 1), Set (Fin k → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} [Fact (IsEntrAntisymm f)] (M : NMesh (n + 1))
    (hO : M.IsOpenTower) (hR : M.Refines Z f) (v : cubeSupp Z (Fin.last (n + 1 + 1))) :
    ((cubeCons M).strTruss ((cubeCons M).hasEntrBundlesOpen (isOpenTower_cubeCons hO))
        (refines_cubeCons hR)).ConeCrit
      (cellOf (cubeCons M) ((cubeCons M).hasEntrBundlesOpen (isOpenTower_cubeCons hO))
        (((cubeCons M).zHomeo (refines_cubeCons hR).supp).symm v)) ↔
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit
      (cellOf M (M.hasEntrBundlesOpen hO) ((M.zHomeo hR.supp).symm (cubeTail v))) := by
  set hM := M.hasEntrBundlesOpen hO
  set hM' := (cubeCons M).hasEntrBundlesOpen (isOpenTower_cubeCons hO)
  set c := strTrussCubeCons M hM hM' hR
  have e : c.toFun (cellOf (cubeCons M) hM' (((cubeCons M).zHomeo (refines_cubeCons hR).supp).symm v)) =
      cellOf M hM ((M.zHomeo hR.supp).symm (cubeTail v)) :=
    (Tower.Iso.top_toHom _ _).trans
      (etrsCubeConsIso_cellOf M hM hM' hR.supp (refines_cubeCons hR).supp v)
  refine (c.coneCrit_iff _).symm.trans ((iff_of_eq (congrArg _ e)).trans ?_)
  refine (LSTower.coneCrit_relabel_of_injective ((M.strTruss hM hR).cons (Bundle.unit _))
    (π := (cubeFPosIso (f := f)).symm.toOrderEmbedding.toOrderHom)
    (cubeFPosIso (f := f)).symm.injective _).trans ?_
  exact LSTower.coneCrit_cons (Bundle.isPointRegular_unit _) _ _

/-- **The cone criterion at a point of `𝕀ᵏ × M` is the cone criterion at its projection.** -/
theorem coneCrit_cubeMeshIter_iff {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} [Fact (IsEntrAntisymm f)] (M : NMesh (n + 1))
    (hO : M.IsOpenTower) (hR : M.Refines Z f) : (k : ℕ) →
    (w : cubeSuppIter k Z (Fin.last (n + k + 1))) →
    ((cubeMeshIter k M).strTruss
        ((cubeMeshIter k M).hasEntrBundlesOpen (isOpenTower_cubeMeshIter hO k))
        (refines_cubeMeshIter hR k)).ConeCrit
      (cellOf (cubeMeshIter k M)
        ((cubeMeshIter k M).hasEntrBundlesOpen (isOpenTower_cubeMeshIter hO k))
        (((cubeMeshIter k M).zHomeo (refines_cubeMeshIter hR k).supp).symm w)) ↔
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit
      (cellOf M (M.hasEntrBundlesOpen hO) ((M.zHomeo hR.supp).symm (cubeTailIter k w)))
  | 0, _ => Iff.rfl
  | k + 1, w =>
    (coneCrit_cubeCons_iff (cubeMeshIter k M) (isOpenTower_cubeMeshIter hO k)
      (refines_cubeMeshIter hR k) w).trans (coneCrit_cubeMeshIter_iff M hO hR k (cubeTail w))

/-! ### `𝕀ᵏ × 𝕀ᵐ⁺¹ = 𝕀ᵐ⁺ᵏ⁺¹` -/

lemma cubeSupp_cubes (N : ℕ) : cubeSupp (cubes N) = cubes (N + 1) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · ext v
    exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  · ext v
    refine (mem_cubeSupp_succ (Z := cubes N) j v).trans ?_
    show _ ↔ ∀ i : Fin (j + 1), v i ∈ Ioo (-1 : ℝ) 1
    rw [Fin.forall_fin_succ]
    rfl

lemma cubeSuppIter_cubes : (k : ℕ) → cubeSuppIter k (cubes (n + 1)) = cubes (n + k + 1)
  | 0 => rfl
  | k + 1 => by
    change cubeSupp (cubeSuppIter k (cubes (n + 1))) = _
    rw [cubeSuppIter_cubes k, cubeSupp_cubes]
    rfl

lemma val_cubeTailIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} : (k : ℕ) →
    (w : cubeSuppIter k Z (Fin.last (n + k + 1))) → (i : Fin (n + 1)) →
    (cubeTailIter k w).1 i = w.1 ⟨k + i.1, by have := i.2; simp only [Fin.val_last]; omega⟩
  | 0, w, i => congrArg w.1 (Fin.ext (Nat.zero_add i.1).symm)
  | k + 1, w, i => by
    refine (val_cubeTailIter k (cubeTail w) i).trans ?_
    show w.1 (Fin.succ _) = _
    exact congrArg w.1 (Fin.ext (by simp only [Fin.val_succ]; omega))

omit [Fact (IsEntrAntisymm f)] in
/-- **Refinement passes to an equal support with the corresponding stratification.** -/
theorem Refines.transfer {M : NMesh n} (hR : M.Refines Z f) {J : Type*}
    (g : W (Fin.last n) → J) (hZW : ∀ k v, v ∈ Z k ↔ v ∈ W k)
    (hg : ∀ w w' : W (Fin.last n), f ⟨w.1, (hZW _ _).2 w.2⟩ = f ⟨w'.1, (hZW _ _).2 w'.2⟩ →
      g w = g w') :
    M.Refines W g where
  supp k v := (hR.supp k v).trans (hZW k v)
  le := by
    rintro x y (h | h)
    · subst h; rfl
    · exact hg x y (hR.le (Or.inr h))


/-- **The cone stratum of the model `𝕀ᵏ × cone(l)` satisfies the cone criterion**, for every open
mesh refining the model, if the link is tame (the open cone on `l` has an open refining mesh, MD
Term. 2.1.2) (MD arXiv:2208.13758, Lemma 2.3.1 (1) and (2) as used in Thm. 2.3.3 (1)).  By mesh
independence the mesh may be taken to be `𝕀ᵏ × N₀` for a mesh `N₀` refining the cone, where the
cube factor drops out and the cone point is a point cell alone in its stratum. -/
theorem coneCrit_model {k m : ℕ} (h : k + m = n) {J : Type*} {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) [Fact (IsEntrAntisymm (coneLabel k m h g))]
    (hl : ∃ N₀ : NMesh m, N₀.IsOpenTower ∧
      ∃ (_ : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)),
        N₀.Refines (cubes m) (fun v => g v.1))
    (N : NMesh n) (hO : N.IsOpenTower) (hR : N.Refines (cubes n) (coneLabel k m h g))
    (p : openCube n) (hp : ∀ j : Fin n, k ≤ j.val → p.1 j = 0) :
    (N.strTruss (N.hasEntrBundlesOpen hO) hR).ConeCrit
      (cellOf N (N.hasEntrBundlesOpen hO) ((N.zHomeo hR.supp).symm p)) := by
  obtain ⟨N₀, hO₀, hanti, hR₀⟩ := hl
  have : Fact (IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)) := ⟨hanti⟩
  cases m with
  | zero =>
    refine N.coneCrit_of_eventually_eq hO _ hR (Filter.Eventually.of_forall fun w => ?_)
    change g _ = g _
    congr 1
    funext i
    exact i.elim0
  | succ m =>
    obtain rfl : m + k + 1 = n := by omega
    set g₀ : cubes (m + 1) (Fin.last (m + 1)) → Option J := fun v => g v.1
    set P := cubeMeshIter k N₀
    have hOP : P.IsOpenTower := isOpenTower_cubeMeshIter hO₀ k
    have hRP₁ := refines_cubeMeshIter hR₀ k
    have hZW : ∀ j v, v ∈ cubeSuppIter k (cubes (m + 1)) j ↔ v ∈ cubes (m + k + 1) j := by
      intro j v
      rw [cubeSuppIter_cubes]
    have hval : ∀ w : cubeSuppIter k (cubes (m + 1)) (Fin.last (m + k + 1)),
        cubeStratIter k g₀ w = coneLabel k (m + 1) h g ⟨w.1, (hZW _ _).1 w.2⟩ := by
      intro w
      rw [cubeStratIter_apply]
      change g (cubeTailIter k w).1 = g _
      congr 1
      funext i
      rw [val_cubeTailIter]
    have hRP₂ : P.Refines (cubes (m + k + 1)) (coneLabel k (m + 1) h g) :=
      hRP₁.transfer _ hZW fun w w' e => by
        rw [hval, hval] at e
        exact e
    let ι : cubeSuppIter k (cubes (m + 1)) (Fin.last (m + k + 1)) →
        cubes (m + k + 1) (Fin.last (m + k + 1)) := fun w => ⟨w.1, (hZW _ _).1 w.2⟩
    have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
    have hz : ∀ q, P.zHomeo hRP₂.supp q = ι (P.zHomeo hRP₁.supp q) := fun _ => rfl
    have hfg : ∀ w w', cubeStratIter k g₀ w = cubeStratIter k g₀ w' ↔
        coneLabel k (m + 1) h g (ι w) = coneLabel k (m + 1) h g (ι w') := by
      intro w w'
      rw [hval, hval]
    let p' : cubeSuppIter k (cubes (m + 1)) (Fin.last (m + k + 1)) := ⟨p.1, (hZW _ _).2 p.2⟩
    have hpp : (P.zHomeo hRP₂.supp).symm p = (P.zHomeo hRP₁.supp).symm p' := by
      apply (P.zHomeo hRP₂.supp).injective
      rw [Homeomorph.apply_symm_apply, hz, Homeomorph.apply_symm_apply]
      rfl
    have h₀ : (cubeTailIter k p').1 = 0 := by
      funext i
      rw [val_cubeTailIter]
      exact hp _ (by simp)
    refine (coneCrit_cellOf_iff N P hO hOP hR hRP₂ p).2 ?_
    rw [hpp]
    refine (coneCrit_iff_of_refines_two P _ hRP₁ hRP₂ ι hι hz hfg _).2 ?_
    exact (coneCrit_cubeMeshIter_iff N₀ hO₀ hR₀ k p').2
      (coneCrit_cone hg N₀ hO₀ hR₀ (cubeTailIter k p') h₀)


/-! ### Tame framed conicality -/

omit [Fact (IsEntrAntisymm f)] in
/-- **Pulling back along continuous maps keeps the entrance path order antisymmetric**: formal
entrance paths of `g ∘ u` are formal entrance paths of `g`. -/
theorem isEntrAntisymm_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {J : Type*}
    {g : Y → J} (hg : IsEntrAntisymm g) {u : X → Y} (hu : Continuous u) : IsEntrAntisymm (g ∘ u) := by
  have key : ∀ r s, ClosureMeets (g ∘ u) r s → ClosureMeets g r s := by
    rintro r s ⟨p, hp, hps⟩
    refine ⟨u p, ?_, hps⟩
    refine closure_mono ?_ (hu.continuousWithinAt.mem_closure_image hp)
    rintro _ ⟨q, hq, rfl⟩
    exact hq
  have entr : ∀ r s, Entr (g ∘ u) r s → Entr g r s :=
    fun _ _ hrs => Relation.ReflTransGen.mono (r := ClosureMeets (g ∘ u)) key _ _ hrs
  exact fun r s h₁ h₂ => hg (entr _ _ h₁) (entr _ _ h₂)

omit [Fact (IsEntrAntisymm f)] in
/-- **The model `𝕀ᵏ × cone(l)` is posetal if the link is**: it is the cone on the last `m`
coordinates pulled back along the projection. -/
theorem isEntrAntisymm_coneLabel {k m : ℕ} (h : k + m = n) {J : Type*}
    {g : (Fin m → ℝ) → Option J} (hg : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1)) :
    IsEntrAntisymm (coneLabel k m h g) := by
  let π : openCube n → cubes m (Fin.last m) :=
    fun p => ⟨fun i => p.1 ⟨k + i, by omega⟩, fun i => p.2 _⟩
  have hπ : Continuous π := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtypeVal
  exact isEntrAntisymm_comp hg hπ

/-- **Tracking cells makes a lower embedding of entrance path trusses labelled**: if a lower
embedding `ETrs N ↪ ETrs M` sends the cell of every point `v` to the cell of `u v`, it is a labelled
lower embedding of the stratified entrance path trusses, the source relabelled along the map of
strata of `u`.  So the labels in MD's "stratified subtruss" are automatic. -/
def lowerEmbOfCells {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {J : Type*}
    {g : W (Fin.last n) → J} [Fact (IsEntrAntisymm g)]
    (N : NMesh n) (hN : N.HasEntrBundles) (hRN : N.Refines W g) (M : NMesh n)
    (hM : M.HasEntrBundles) (hR : M.Refines Z f) (u : W (Fin.last n) → Z (Fin.last n))
    (hu : Continuous u) (hs : ∀ p q, g p = g q → f (u p) = f (u q))
    (φ : (ETrsGen N hN).top →o (ETrsGen M hM).top)
    (hφ : (ETrsGen N hN).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ)
    (hc : ∀ v, φ (cellOf N hN ((N.zHomeo hRN.supp).symm v)) =
      cellOf M hM ((M.zHomeo hR.supp).symm (u v))) :
    LSTower.LowerEmb ((N.strTruss hN hRN).relabel (refineMap u hu hs)) (M.strTruss hM hR) where
  toFun := φ
  isLowerEmb := hφ
  label := FCT.Truss.LSTower.StratCoarsening.functor_ext fun e => by
    have he : e = cellOf N hN ((N.zHomeo hRN.supp).symm (N.zHomeo hRN.supp (topIso N hN e).rep)) := by
      rw [Homeomorph.symm_apply_apply]
      change e = (topIso N hN).symm (FPos.of N.topStrat (topIso N hN e).rep)
      rw [FPos.of_rep]
      exact ((topIso N hN).symm_apply_apply (e : (ETrsGen N hN).top)).symm
    set v := N.zHomeo hRN.supp (topIso N hN e).rep
    change M.strLabel hM hR (φ e) = refineMap u hu hs (N.strLabel hN hRN e)
    rw [he, hc, strLabel_cellOf, strLabel_cellOf, refineMap_of]

omit [Fact (IsEntrAntisymm f)] in
/-- **Tame framed conicality at a point** (MD arXiv:2208.13758, Defn. 2.1.3 in its tame form, with
tame links, Term. 2.1.2, and tame framed stratified maps), relative to an open mesh `M` refining
`f`.  The data of `FramedConicalAt` (a cone stratification `g` of `ℝᵐ`, a framed open embedding
`U` of `𝕀ᵏ × (𝕀ᵐ, g)` that is a substratification, through `z` along `𝕀ᵏ × 0`), and moreover:
* the link is tame and posetal: the open cone `(𝕀ᵐ, g)` has an open refining mesh, and its
  entrance path order is antisymmetric;
* the neighbourhood descends to refining meshes: an open mesh `N` refines the model, and a lower
  embedding of entrance path trusses `ETrs N ↪ ETrs M` carries the cell of every point `v` to the
  cell of `U v`.

Compared with MD Defn. 2.1.3 and Defn. 1.4.15 (tame framed stratified maps):
* MD asks that `U` factor through an `n`-mesh map `N → M'` between some refining meshes, and the
  proof of Thm. 2.3.3 (1) then asserts that the induced map of stratified trusses is a stratified
  subtruss.  Here the mesh `M'` is the given `M` (`IsTameFramedConicalAt` quantifies over it), and
  the lower embedding with cell tracking is asked for directly instead of a mesh map.  Its labels
  are automatic (`lowerEmbOfCells`), and so is the antisymmetry of the model
  (`isEntrAntisymm_coneLabel`).
* MD calls a link tame if the closed cone `(𝕀̄ᵐ, cone(l))` is tame; here the open cone is asked to
  have an open refining mesh, and to be posetal (MD's stratifications are posetal throughout).
* `IsConeStrat` asks `g` to be constant on open rays, MD's `cone(l)` on `𝕀ᵐ`.
* Neither the conservativity of `U` nor its constancy on strata follows from the rest: a mesh map
  is constant on cells, not on strata of the model, and with `U` the identity of `(-1, 1)`, `g` the
  cone on two points and `f` labelling `[0, 1)` and `(-1, 0)`, every other field holds while `f` is
  not combinatorially conical at `0`.
* The tame link is implied in MD's setting by the mesh `N` (restricted to a fibre over `𝕀ᵏ`, as in
  the proof of MD Lemma 2.3.1 (1)); deriving it here would need fibre restrictions of mesh towers,
  so it is kept as a field. -/
def TameFramedConicalAt (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f) (z : M.TopSp) :
    Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (J : Type) (g : (Fin m → ℝ) → Option J) (U : FramedEmb Z),
    IsConeStrat g ∧
    (∀ p q, coneLabel k m h g p = coneLabel k m h g q → f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | coneLabel k m h g r = coneLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → coneLabel k m h g p = coneLabel k m h g q) ∧
    (∃ p : openCube n, (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧ U.φ _ p = M.zHomeo hR.supp z) ∧
    IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1) ∧
    (∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1)) ∧
    ∃ (N : NMesh n) (hNO : N.IsOpenTower) (hNR : N.Refines (cubes n) (coneLabel k m h g))
      (φ : (ETrsGen N (N.hasEntrBundlesOpen hNO)).top →o (ETrsGen M (M.hasEntrBundlesOpen hO)).top),
      (ETrsGen N (N.hasEntrBundlesOpen hNO)).toSnoc.IsLowerEmbOver
        (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ ∧
      ∀ v : openCube n, φ (cellOf N (N.hasEntrBundlesOpen hNO) ((N.zHomeo hNR.supp).symm v)) =
        cellOf M (M.hasEntrBundlesOpen hO) ((M.zHomeo hR.supp).symm (U.φ _ v))

omit [Fact (IsEntrAntisymm f)] in
/-- **Tame framed conical points are framed conical.** -/
theorem TameFramedConicalAt.framedConicalAt {M : NMesh n} {hO : M.IsOpenTower}
    {hR : M.Refines Z f} {z : M.TopSp} (h : M.TameFramedConicalAt hO hR z) :
    FramedConicalAt Z f (M.zHomeo hR.supp z) := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, ⟨p, hp0, hpz⟩, -⟩ := h
  exact ⟨k, m, hkm, J, g, U, hg, hs, hcons, p, hp0, hpz⟩

/-- **A conservative refinement of a model by a mesh is component-refining**: if `ψ` is the map of
strata of a substratification `U` of the model (conservative on formal entrance paths), then
cells of `ETrs (N, e)` joined by a zigzag of cells with the same image stratum carry the same
model stratum. -/
theorem isCompRefining_strTruss {k m : ℕ} (h : k + m = n) {J : Type} {g : (Fin m → ℝ) → Option J}
    [Fact (IsEntrAntisymm (coneLabel k m h g))] (U : FramedEmb Z)
    (hs : ∀ p q, coneLabel k m h g p = coneLabel k m h g q → f (U.φ _ p) = f (U.φ _ q))
    (hcons : ∀ p q, p ∈ closure {r | coneLabel k m h g r = coneLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → coneLabel k m h g p = coneLabel k m h g q)
    (N : NMesh n) (hO : N.IsOpenTower) (hR : N.Refines (cubes n) (coneLabel k m h g)) :
    (N.strTruss (N.hasEntrBundlesOpen hO) hR).IsCompRefining
      (refineMap (U.φ (Fin.last n)) U.isOpenEmbedding.continuous hs) := by
  set hM := N.hasEntrBundlesOpen hO
  set A := N.strTruss hM hR
  set ψ := refineMap (U.φ (Fin.last n)) U.isOpenEmbedding.continuous hs
  have hB : IsBoundaryConstructible N.topStrat :=
    N.isBoundaryConstructible_topStrat hO.isBundleTower
      (hasSingularLimits_of_isOpenTower N hO) isBoundaryConstructible_pointStrat
  have hlab : ∀ y : (ETrsGen N hM).top, A.label.obj y =
      FPos.of (coneLabel k m h g) (N.zHomeo hR.supp (topIso N hM y).rep) := by
    intro y
    change refineMap (f := coneLabel k m h g) (N.zHomeo hR.supp)
      (N.zHomeo hR.supp).continuous hR.strat (topIso N hM y) = _
    conv_lhs => rw [← FPos.of_rep (topIso N hM y)]
    exact refineMap_of _
  -- comparable cells with the same image stratum have the same model stratum
  have step : ∀ c d : (ETrsGen N hM).top, c ≤ d → ψ (A.label.obj c) = ψ (A.label.obj d) →
      A.label.obj c = A.label.obj d := by
    intro c d hcd he
    set wc := (topIso N hM c).rep
    set wd := (topIso N hM d).rep
    rw [hlab, hlab] at he ⊢
    rw [refineMap_of, refineMap_of] at he
    have hle : topIso N hM c ≤ topIso N hM d := (topIso N hM).monotone hcd
    have hwd : wd ∈ closure (N.topStrat ⁻¹' {(topIso N hM c).1}) :=
      subset_closure_of_entr hB hle (FPos.strat_rep _)
    have hcl : N.zHomeo hR.supp wd ∈ closure {r | coneLabel k m h g r =
        coneLabel k m h g (N.zHomeo hR.supp wc)} := by
      have h1 := (N.zHomeo hR.supp).continuous.continuousWithinAt.mem_closure_image (x := wd)
        (s := N.topStrat ⁻¹' {(topIso N hM c).1}) hwd
      refine closure_mono ?_ h1
      rintro _ ⟨w, hw, rfl⟩
      exact hR.strat w wc (hw.trans (FPos.strat_rep _).symm)
    have := hcons _ _ hcl (congrArg Subtype.val he).symm
    exact (Subtype.ext this).symm
  intro a b hab
  have hlabel : ∀ c, SameComp (A.relabel ψ).label.obj a c → A.label.obj c = A.label.obj a := by
    intro c hc
    induction hc with
    | refl => rfl
    | tail _ hst ih =>
      rename_i c' d _
      have e₁ : ψ (A.label.obj c') = ψ (A.label.obj d) := hst.1.trans hst.2.1.symm
      rcases hst.2.2 with hle | hle
      · exact (step _ _ hle e₁).symm.trans ih
      · exact (step _ _ hle e₁.symm).trans ih
  exact (hlabel b hab).symm

/-- **Tame framed conicality ⇒ combinatorial conicality** (MD arXiv:2208.13758, Thm. 2.3.3 (1),
for tame framed tubular neighbourhoods), at a point of an open mesh `M` refining `f`: if `f` is
tame framed conical at `z` (with respect to `M`), then `ETrs (M, f)` satisfies the cone criterion
at the cell of `z`.  The cell of `z` is the image of the cell of the cone point under the stratified
subtruss, which preserves and reflects the cone criterion (`LSTower.LowerEmb.coneCrit_iff`); the
relabelling along the map of strata is component-refining by conservativity
(`isCompRefining_strTruss`); and the model satisfies the cone criterion (`coneCrit_model`). -/
theorem coneCrit_of_tameFramedConicalAt (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp) (h : M.TameFramedConicalAt hO hR z) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M (M.hasEntrBundlesOpen hO) z) := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, ⟨p, hp0, hpz⟩, hla, ⟨N₀, hO₀, hR₀⟩, N, hNO, hNR, φ,
    hφ, hc⟩ := h
  have : Fact (IsEntrAntisymm (coneLabel k m hkm g)) := ⟨isEntrAntisymm_coneLabel hkm hla⟩
  let q := lowerEmbOfCells N (N.hasEntrBundlesOpen hNO) hNR M (M.hasEntrBundlesOpen hO) hR (U.φ _)
    U.isOpenEmbedding.continuous hs φ hφ hc
  have e : q.toFun (cellOf N (N.hasEntrBundlesOpen hNO) ((N.zHomeo hNR.supp).symm p)) =
      cellOf M (M.hasEntrBundlesOpen hO) z := by
    change φ _ = _
    rw [hc, hpz, Homeomorph.symm_apply_apply]
  refine (iff_of_eq (congrArg _ e)).1 ((q.coneCrit_iff _).2 ?_)
  refine (LSTower.coneCrit_relabel_iff _ ?_).2
    (coneCrit_model hkm hg ⟨N₀, hO₀, hla, hR₀⟩ N hNO hNR p hp0)
  exact (isCompRefining_strTruss hkm U hs hcons N hNO hNR).localBraceOver _ _ rfl

/-- **The same, as combinatorial conicality** (MD Defn. 2.2.9). -/
theorem isCombConicalAt_of_tameFramedConicalAt (M : NMesh n) (hO : M.IsOpenTower)
    (hR : M.Refines Z f) (z : M.TopSp) (h : M.TameFramedConicalAt hO hR z) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).IsCombConicalAt
      (cellOf M (M.hasEntrBundlesOpen hO) z) :=
  ((M.strTruss _ hR).isCombConicalAt_iff (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO _)) _).2
    (M.coneCrit_of_tameFramedConicalAt hO hR z h)


/-- **The model is tame framed conical along its cone stratum**, with respect to any open mesh
refining it, if the link is tame: the identity is a tame framed tubular neighbourhood. -/
theorem tameFramedConicalAt_model {k m : ℕ} (h : k + m = n) {J : Type}
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g)
    (hla : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1))
    (hl : ∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1))
    (N : NMesh n) (hO : N.IsOpenTower) (hR : N.Refines (cubes n) (coneLabel k m h g))
    (p : openCube n) (hp : ∀ j : Fin n, k ≤ j.val → p.1 j = 0) :
    N.TameFramedConicalAt hO hR ((N.zHomeo hR.supp).symm p) := by
  let U : FramedEmb (cubes n) := ⟨fun _ q => q, fun _ _ _ => rfl, IsOpenEmbedding.id⟩
  refine ⟨k, m, h, J, g, U, hg, fun _ _ e => e, fun _ _ _ e => e, ⟨p, hp, ?_⟩, hla, hl, N, hO, hR,
    OrderHom.id, STower.IsLowerEmbOver.refl _, fun _ => rfl⟩
  exact ((N.zHomeo hR.supp).apply_symm_apply p).symm

/-- **Tame framed conicality of a stratification at a point**: tame framed conicality with
respect to some open refining mesh. -/
def IsTameFramedConicalAt (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) {I : Type*}
    (f : Z (Fin.last n) → I) (z : Z (Fin.last n)) : Prop :=
  ∃ (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f),
    M.TameFramedConicalAt hO hR ((M.zHomeo hR.supp).symm z)

/-- **Tame framed conical points give the cone criterion in every open refining mesh** (by mesh
independence, `coneCrit_cellOf_iff`). -/
theorem coneCrit_of_isTameFramedConicalAt (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp) (h : IsTameFramedConicalAt Z f (M.zHomeo hR.supp z)) :
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M (M.hasEntrBundlesOpen hO) z) := by
  obtain ⟨M', hO', hR', h'⟩ := h
  have := (coneCrit_cellOf_iff M' M hO' hO hR' hR _).1
    (M'.coneCrit_of_tameFramedConicalAt hO' hR' _ h')
  rwa [Homeomorph.symm_apply_apply] at this

/-- DD-normalized fibrewise open towers are normal: coarsenings out of fibrewise open towers
preserve endpoints. -/
theorem _root_.FCT.Truss.LSTower.IsEPNormal.isNormal {B : PartOrd.{0}} {m : ℕ} {C : Type*}
    [Category C] {N : LSTower B m C} (h : N.IsEPNormal) (hO : N.tower.IsFibOpen) : N.IsNormal :=
  fun R => by
    obtain ⟨d, hd, -⟩ := h R (R.map.isEP_of_isFibOpen hO)
    exact ⟨d, hd⟩

/-- **Tame manifold diagrams have combinatorial manifold diagrams as normalized stratified
trusses** (MD arXiv:2208.13758, Thm. 2.3.3 (1), with tame framed conicality, open case): if `f`
is tame framed conical at every point, every normalized stratified truss of `f` with respect to
open meshes is a combinatorial manifold diagram (MD Defn. 2.2.10). -/
theorem IsNormalizedOf.isCombMDiag_of_isTameFramedConicalAt
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N)
    (ht : ∀ z, IsTameFramedConicalAt Z f z) : N.IsCombMDiag := by
  obtain ⟨hS, hEN, M, hM, hR, -, hMo, c, -⟩ := hN
  have hO := hMo trivial
  have hA : (M.strTruss hM hR).tower.IsFibOpen := Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO _)
  have hNO : N.tower.IsFibOpen := c.isCoarsening.isFibOpen hA
  refine ⟨hS, hNO, hEN.isNormal hNO, fun x => (N.isCombConicalAt_iff hNO x).2 ?_⟩
  obtain ⟨y, rfl⟩ := c.surjective x
  refine (c.coneCrit_iff y).2 ?_
  have hy : y = cellOf M hM (topIso M hM y).rep := by
    change y = (topIso M hM).symm (FPos.of M.topStrat (topIso M hM y).rep)
    rw [FPos.of_rep]
    exact ((topIso M hM).symm_apply_apply (y : (ETrsGen M hM).top)).symm
  rw [hy]
  exact M.coneCrit_of_isTameFramedConicalAt hO hR _ (ht _)

/-- **Combinatorial manifold diagrams as normalized stratified trusses give framed conical
stratifications** (MD arXiv:2208.13758, Thm. 2.3.3 (2), framed side, open case), from
`framedConicalAt_of_coneCrit`. -/
theorem IsNormalizedOf.framedConicalAt_of_isCombMDiag
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N)
    (hC : N.IsCombMDiag) (z : Z (Fin.last n)) : FramedConicalAt Z f z := by
  obtain ⟨-, -, M, hM, hR, -, hMo, c, -⟩ := hN
  have hO := hMo trivial
  rw [← (M.zHomeo hR.supp).apply_symm_apply z]
  refine M.framedConicalAt_of_coneCrit hO _ hR ((c.coneCrit_iff _).1 ?_)
  exact (N.isCombConicalAt_iff hC.2.1 _).1 (hC.2.2.2 _)

/-- **Tame framed conical ⇒ combinatorial manifold diagram ⇒ framed conical** (MD
arXiv:2208.13758, Thm. 2.3.3 and Rmk. 2.1.9, open case): for a normalized stratified truss `N` of
`f` with respect to open meshes, tame framed conicality everywhere implies that `N` is a
combinatorial manifold diagram, which implies framed conicality everywhere. -/
theorem IsNormalizedOf.tame_imp_comb_imp_framed
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N) :
    ((∀ z, IsTameFramedConicalAt Z f z) → N.IsCombMDiag) ∧
      (N.IsCombMDiag → ∀ z, FramedConicalAt Z f z) :=
  ⟨hN.isCombMDiag_of_isTameFramedConicalAt, hN.framedConicalAt_of_isCombMDiag⟩

end NMesh

end FCT.Mesh
