module

public import FCT.ManifoldDiagram.TameConical

/-!
# The shrunk star is a stratified subtruss; tameness is local

MD arXiv:2208.13758, proof of Thm. 2.3.3: a tame framed tubular neighbourhood descends to a mesh
map whose induced map of stratified trusses "is a stratified subtruss".  For the neighbourhood MD
uses in direction (2), the classifying submesh of the local brace `T^{≤x} ↪ T`, this is proved here
for the shrunk-star submesh of an open mesh (`NMesh.starMesh`, the local brace by
`NMesh.starMeshIso`).

* `Bundle.IsoOver.isLowerEmb_toHomOver`, `STower.IsLowerEmbOver.cons`,
  `STower.IsLowerEmbOver.of_sigma_eq`, **`Tower.Iso.isLowerEmbOver_toSnoc`**: isomorphisms of
  truss towers are lower embeddings of their snoc forms.
* **`NMesh.exists_lowerEmb_starMesh`**: the entrance path truss of the shrunk-star submesh through
  `z` is a lower subtower of `ETrs M`, carrying the cell of each point to the cell of the same point
  of `M`.  **`NMesh.starLowerEmb`**: the labelled form, a stratified subtruss
  `ETrs (starMesh, f|) ↪ ETrs (M, f)`.  `isEntrAntisymm_starStrat`: the restricted stratification is
  posetal.
* **`NMesh.tameFramedConicalAt_of_starMesh`**: tame framed conicality is local: a tame framed
  conical structure of the restricted stratification in the shrunk-star submesh at the point over
  `z` is one of `f` in `M` at `z`.

* `HasTameStarCharts n` and **`IsNormalizedOf.isCombMDiag_iff_of_hasTameStarCharts`**: the gap
  between combinatorial conicality and tame framed conicality (MD Rmk. 2.1.9, Obs. 2.3.2 in tame
  form) is a tame chart of the shrunk star: an open mesh on `𝕀ⁿ` refining a cone model
  `𝕀ᵏ × cone(l)`, with a framed open embedding into the star supports that tracks cells into a
  lower subtower.  It is closed in `TameCone` (`hasTameStarCharts`).
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

namespace FCT.Truss

universe u

namespace Bundle.IsoOver

variable {B B' E E' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {p' : Bundle B' E'} {α : B ≃o B'}

/-- **Isomorphisms of bundles are lower embeddings.** -/
theorem isLowerEmb_toHomOver (c : p.IsoOver p' α) : c.toHomOver.IsLowerEmb where
  le_of_le s t h := c.toOrderIso.le_iff_le.1 h
  isLowerSet := by
    intro _ y _ _
    exact ⟨c.toOrderIso.symm y, c.toOrderIso.apply_symm_apply y⟩
  dim_eq := c.dim_eq

end Bundle.IsoOver

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Lower embeddings extend by a lower embedding of bundles underneath.** -/
theorem IsLowerEmbOver.cons {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B' E'}
    {β : B →o B'} (hβ : ∀ x y, β x ≤ β y → x ≤ y) (hβl : IsLowerSet (Set.range β))
    (c : Bundle.HomOver p p' β) (hc : c.IsLowerEmb) :
    ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'},
      T.IsLowerEmbOver T' c.toFun f → (STower.cons p T).IsLowerEmbOver (STower.cons p' T') β f
  | 0, _, _, .base, .base, _, hf => by
    obtain ⟨rfl, -, -⟩ := hf
    exact ⟨β, ⟨rfl, hβ, hβl⟩, c, rfl, hc⟩
  | _ + 1, _, _, .snoc _ _, .snoc _ _, _, hf => by
    obtain ⟨a, ha, d, rfl, hd⟩ := hf
    exact ⟨a, IsLowerEmbOver.cons hβ hβl c hc ha, d, rfl, hd⟩

/-- **Lower embeddings transport along equalities of targets.** -/
theorem IsLowerEmbOver.of_sigma_eq {n : ℕ} {F₀ : PartOrd.{u}} {T₀ : STower B n F₀}
    {X Y : Σ F : PartOrd.{u}, STower B' n F} (h : X = Y) {β : B →o B'} {f : F₀ →o X.1}
    (hf : T₀.IsLowerEmbOver X.2 β f) :
    T₀.IsLowerEmbOver Y.2 β ((sigmaTopIso h).toHom'.comp f) := by
  subst h
  exact hf

lemma heq_sigmaTopIso {n : ℕ} {X Y : Σ F : PartOrd.{u}, STower B n F} (h : X = Y) (x : X.1) :
    HEq (sigmaTopIso h x) x := by
  subst h
  rfl

end STower

namespace Tower

/-- **Isomorphisms of truss towers are lower embeddings** of their snoc forms. -/
theorem Iso.isLowerEmbOver_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → (I : Tower.Iso t t' α) →
    t.toSnoc.IsLowerEmbOver t'.toSnoc α.toHom' I.topIso.toHom'
  | 0, _, _, _, _, α, _ => ⟨rfl, fun _ _ h => α.le_iff_le.1 h, by
      intro _ y _ _
      exact ⟨α.symm y, α.apply_symm_apply y⟩⟩
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, α, ⟨c, J⟩ =>
    STower.IsLowerEmbOver.cons (fun _ _ h => α.le_iff_le.1 h)
      (by
        intro _ y _ _
        exact ⟨α.symm y, α.apply_symm_apply y⟩)
      c.toHomOver c.isLowerEmb_toHomOver (Iso.isLowerEmbOver_toSnoc J)

end Tower

end FCT.Truss

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily

variable {n : ℕ} (M : NMesh n) (hO : M.IsOpenTower) (z : M.TopSp) [StarChoice M hO z]
  {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- **The shrunk star is a lower subtower** (MD arXiv:2208.13758, proof of Thm. 2.3.3, the
classifying submesh of `T^{≤x} ↪ T`): the entrance path truss of the shrunk-star submesh through
`z` is a lower embedding into `ETrs M`, sending the cell of each point to its brace cell. -/
theorem exists_lowerEmb_starMesh_braceCell :
    ∃ φ : (ETrsGen (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).top →o
        (ETrsGen M (M.hasEntrBundlesOpen hO)).top,
      (ETrsGen (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).toSnoc.IsLowerEmbOver
        (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ ∧
      ∀ v : M.starSupp hO z (Fin.last n),
        φ (cellOf (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))
          (((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm v)) = (M.braceCell hO z v).1 := by
  set hΦ := M.hasEntrBundlesOpen hO
  set hN := hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z)
  set x := cellAt M hΦ z
  let I₁ := M.starMeshIso hO z hN
  let I₂ := braceIsoT M hΦ z _ rfl (proj_cellAt M hΦ z).symm
  have h₁₂ := (Tower.Iso.isLowerEmbOver_toSnoc I₁).trans (Tower.Iso.isLowerEmbOver_toSnoc I₂)
  have h₃ := STower.IsLowerEmbOver.of_sigma_eq (Tower.toSnoc_braceT (ETrsGen M hΦ) x _ rfl) h₁₂
  have h₄ := h₃.trans (STower.isLowerEmbOver_localBraceOver _ x _ rfl)
  have e : ((OrderHom.iicVal ((ETrsGen M hΦ).toSnoc.proj x)).comp
      ((iicCongr (proj_cellAt M hΦ z).symm).toHom'.comp (pointStarBase _).α.toHom')) =
      OrderHom.id := OrderHom.ext _ _ (funext fun _ => fpos_pointStrat_subsingleton _ _)
  rw [e] at h₄
  refine ⟨_, h₄, fun v => ?_⟩
  refine congrArg Subtype.val (eq_of_heq ?_)
  exact (STower.heq_sigmaTopIso _ _).trans (cast_heq _ _).symm

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- The brace cell of a point of the shrunk-star supports is the cell of the same point of `M`. -/
lemma braceCell_eq_cellOf (hR : M.Refines Z f) (v : M.starSupp hO z (Fin.last n)) :
    (M.braceCell hO z v).1 = cellOf M (M.hasEntrBundlesOpen hO)
      ((M.zHomeo hR.supp).symm (inclusion (M.starSupp_subset hO z hR _) v)) := by
  apply (topIso M (M.hasEntrBundlesOpen hO)).injective
  rw [topIso_braceCell]
  unfold cellOf
  rw [OrderIso.apply_symm_apply, M.inclusion_starSupp hO z hR, Homeomorph.symm_apply_apply,
    StarBase.fpos_of]
  rfl

/-- **The shrunk star is a lower subtower, tracking cells.** -/
theorem exists_lowerEmb_starMesh (hR : M.Refines Z f) :
    ∃ φ : (ETrsGen (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).top →o
        (ETrsGen M (M.hasEntrBundlesOpen hO)).top,
      (ETrsGen (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))).toSnoc.IsLowerEmbOver
        (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ ∧
      ∀ v : M.starSupp hO z (Fin.last n),
        φ (cellOf (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))
          (((M.starMesh hO z).zHomeo (M.refines_starMesh hO z hR).supp).symm v)) =
          cellOf M (M.hasEntrBundlesOpen hO)
            ((M.zHomeo hR.supp).symm (inclusion (M.starSupp_subset hO z hR _) v)) := by
  obtain ⟨φ, hφ, hc⟩ := M.exists_lowerEmb_starMesh_braceCell hO z
  exact ⟨φ, hφ, fun v => (hc v).trans (M.braceCell_eq_cellOf hO z hR v)⟩

/-- **The restricted stratification of the shrunk star is posetal.** -/
theorem isEntrAntisymm_starStrat [h : Fact (IsEntrAntisymm f)] (hR : M.Refines Z f) :
    IsEntrAntisymm (M.starStrat hO z hR) :=
  isEntrAntisymm_comp h.out (continuous_inclusion (M.starSupp_subset hO z hR _))

/-- **The shrunk star is a stratified subtruss** (MD arXiv:2208.13758, proof of Thm. 2.3.3: "FTrs ψ
is a stratified subtruss", for the shrunk-star submesh): a labelled lower embedding
`ETrs (starMesh, f|) ↪ ETrs (M, f)`, carrying the cell of each point to the cell of the same point
of `M`. -/
theorem exists_starLowerEmb [Fact (IsEntrAntisymm f)] (hR : M.Refines Z f) :
    haveI : Fact (IsEntrAntisymm (M.starStrat hO z hR)) := ⟨M.isEntrAntisymm_starStrat hO z hR⟩
    ∃ q : LSTower.LowerEmb (((M.starMesh hO z).strTruss
        (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z)) (M.refines_starMesh hO z hR)).relabel
          (refineMap (inclusion (M.starSupp_subset hO z hR _)) (continuous_inclusion _)
            fun _ _ h => h))
        (M.strTruss (M.hasEntrBundlesOpen hO) hR),
      ∀ v : M.starSupp hO z (Fin.last n),
        q.toFun (cellOf (M.starMesh hO z) (hasEntrBundlesOpen _ (M.isOpenTower_starMesh hO z))
          (((M.starMesh hO z).zHomeo (M.refines_starMesh hO z hR).supp).symm v)) =
          cellOf M (M.hasEntrBundlesOpen hO)
            ((M.zHomeo hR.supp).symm (inclusion (M.starSupp_subset hO z hR _) v)) := by
  have : Fact (IsEntrAntisymm (M.starStrat hO z hR)) := ⟨M.isEntrAntisymm_starStrat hO z hR⟩
  obtain ⟨φ, hφ, hc⟩ := M.exists_lowerEmb_starMesh hO z hR
  exact ⟨lowerEmbOfCells _ _ (M.refines_starMesh hO z hR) M _ hR _ _ _ φ hφ hc, hc⟩

/-- **Tame framed conicality is local** (compare `NMesh.framedConicalAt_starSupp_iff`): a tame
framed conical structure of the restricted stratification of the shrunk-star submesh through `z`,
at the point over `z`, is a tame framed conical structure of `f` in `M` at `z`.  The framed
embedding is composed with the inclusion of the star supports, and the lower embedding with the
stratified subtruss of the star (`exists_lowerEmb_starMesh`). -/
theorem tameFramedConicalAt_of_starMesh (hR : M.Refines Z f)
    (h : (M.starMesh hO z).TameFramedConicalAt (M.isOpenTower_starMesh hO z)
      (M.refines_starMesh hO z hR) (M.starPoint hO z)) :
    M.TameFramedConicalAt hO hR z := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, ⟨p, hp0, hpz⟩, hla, hl, N, hNO, hNR, φ, hφ, hc⟩ := h
  obtain ⟨φS, hφS, hcS⟩ := M.exists_lowerEmb_starMesh hO z hR
  have hopen : IsOpen (M.starSupp hO z (Fin.last n)) :=
    isOpen_supp_last _ (M.isOpenTower_starMesh hO z) (M.starSupp_mem hO z)
  let U' : FramedEmb Z :=
    ⟨fun j q => inclusion (M.starSupp_subset hO z hR j) (U.φ j q),
      fun j hj q => U.framed j hj q,
      (IsOpenEmbedding.inclusion (M.starSupp_subset hO z hR _)
        (hopen.preimage continuous_subtypeVal)).comp U.isOpenEmbedding⟩
  refine ⟨k, m, hkm, J, g, U', hg, hs, hcons, ⟨p, hp0, ?_⟩, hla, hl, N, hNO, hNR, φS.comp φ,
    hφ.trans hφS, fun v => ?_⟩
  · change inclusion (M.starSupp_subset hO z hR _) (U.φ (Fin.last n) p) = _
    rw [hpz]
    exact M.inclusion_starSuppPt hO z hR
  · change φS (φ _) = _
    rw [hc, hcS]

universe u

/-- **Tame charts of shrunk stars**, the step of MD arXiv:2208.13758, Thm. 2.3.3 (2) and
Rmk. 2.1.9: in every open `n`-mesh refining a posetal `f`, at every cell satisfying the cone
criterion, the restricted stratification of the shrunk-star submesh is tame framed conical at the
point over `z`.  MD obtains it from the classifying mesh of the cone truss (Obs. 2.3.2); it amounts
to a cell-tracking framed chart of the star by an open mesh refining `𝕀ᵏ × cone(l)`.  Proved for
every `n` in `TameCone` (`hasTameStarCharts`); the cases `n = 0, 1` are also in `TameOne`. -/
def HasTameStarCharts (n : ℕ) : Prop :=
  ∀ {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type u} {f : Z (Fin.last n) → I}
    [Fact (IsEntrAntisymm f)] (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp),
    (M.strTruss (M.hasEntrBundlesOpen hO) hR).ConeCrit (cellOf M (M.hasEntrBundlesOpen hO) z) →
      (M.starMesh hO z).TameFramedConicalAt (M.isOpenTower_starMesh hO z)
        (M.refines_starMesh hO z hR) (M.starPoint hO z)

/-- **Combinatorial manifold diagrams are exactly the tame framed conical stratifications, given
tame star charts** (MD arXiv:2208.13758, Thm. 2.3.3, open case, with tame framed conicality as in
MD Defn. 2.1.5): for a normalized stratified truss `N` of `f` with respect to open meshes,
`N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z`, assuming `HasTameStarCharts n`.  The direction
`←` is unconditional (`isCombMDiag_of_isTameFramedConicalAt`); `→` uses the star chart at each
cell and the locality of tameness (`tameFramedConicalAt_of_starMesh`). -/
theorem IsNormalizedOf.isCombMDiag_iff_of_hasTameStarCharts {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I : Type u} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]
    (hT : HasTameStarCharts.{u} n)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N) :
    N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z := by
  refine ⟨fun hC w => ?_, hN.isCombMDiag_of_isTameFramedConicalAt⟩
  obtain ⟨-, -, M, hM, hR, -, hMo, c, -⟩ := hN
  have hO := hMo trivial
  refine ⟨M, hO, hR, M.tameFramedConicalAt_of_starMesh hO _ hR (hT M hO hR _ ?_)⟩
  exact (c.coneCrit_iff _).1 ((N.isCombConicalAt_iff hC.2.1 _).1 (hC.2.2.2 _))

end NMesh

end FCT.Mesh
