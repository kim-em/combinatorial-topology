module

public import FCT.ManifoldDiagram.BoxStar

/-!
# Tame charts of cone cells

MD arXiv:2208.13758, Obs. 2.3.2 (the classifying mesh of a local brace is a framed neighbourhood of
the cell) in the tame form `HasTameStarCharts` of `TameStar`, and with it Thm. 2.3.3 (open case).

* `boxHomeo`: the affine framed homeomorphism of a product box `∏ (cᵢ - εᵢ, cᵢ + εᵢ)` onto the
  open cube, `v ↦ (v - c) / ε`.
* `FramedEmb.inclusion`, `FramedEmb.mapHomeo`: framed embeddings followed by an open inclusion of
  supports, or by a framed homeomorphism.
* `isEntrAntisymm_of_iff`: the antisymmetry of the entrance path order depends only on the
  partition into strata.
* **`NMesh.exists_boxChart`**: around every point `z` of an open mesh `M` on `Z`, and for every
  `ρ > 0`, there are radii `0 < εᵢ ≤ ρ`, a framed embedding `U` of the open cube with
  `U p = c + ε • p` (`c` the flat coordinates of `z`), and an open mesh `N` on the cube with a
  lower embedding `ETrs N ↪ ETrs M` sending the cell of `p` to the cell of `U p`.  This is the box
  star of `M` at `z` (`exists_boxStar`), pushed onto the cube along `boxHomeo`.
* `HasTameLinks k m`: an open mesh refining `𝕀ᵏ × cone(g)` gives one refining `cone(g)`; for
  `k = 0` this is `hasTameLinks_zero`.
* **`NMesh.tameFramedConicalAt_of_hom_cone`**: given tame links, an open mesh with a coarsening
  of its entrance path truss onto `O𝕋ᵏ × U` (`U` a stratified open cone) reading off `f` is tame
  framed conical at every point over the apex.  The chart is a box chart of the push to
  `𝕀ᵏ × coneMesh U`, around a point over the apex, inside its star-shaped open star; the model
  stratification is the ray stratification (`rayStrat`) in the cone coordinates.
* **`NMesh.tameFramedConicalAt_of_const`**: where `f` is constant, the box chart with `k = n`.
* **`NMesh.hasTameStarCharts_of_hasTameLinks`**: `HasTameStarCharts n` given `HasTameLinks k m`
  for `0 < k`, `k + m = n`.
* **`NMesh.exists_fibre_cubes`**: the fibre restriction of an open `(n + 1)`-mesh on the cube over
  the centre of the bottom interval (the inductive pullback `MeshTower.pull` of its upper levels to
  a point) is an open `n`-mesh on the cube, refining the restricted stratification.  Hence
  **`NMesh.hasTameLinks k m`** for all `k`, by induction on `k`.
* **`NMesh.hasTameStarCharts n`** for every `n`, and **`IsNormalizedOf.isCombMDiag_iff`**: MD
  Thm. 2.3.3 (open case), `N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z` for a normalized
  stratified truss `N` of a posetal `f` with respect to open meshes.
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss Set.Notation

namespace FCT.Mesh

namespace NMesh

open MeshTower MeshFamily

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-! ### The affine chart of a box -/

section Box

variable {c ε : Fin n → ℝ}

/-- The coordinates of the box chart. -/
def boxTo (c ε : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) (v : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (v i - c (Fin.castLE hk i)) / ε (Fin.castLE hk i)

/-- The coordinates of its inverse. -/
def boxFrom (c ε : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) (t : Fin k → ℝ) : Fin k → ℝ :=
  fun i => c (Fin.castLE hk i) + ε (Fin.castLE hk i) * t i

lemma boxFrom_boxTo (hε : ∀ i, 0 < ε i) {k : ℕ} (hk : k ≤ n) (v : Fin k → ℝ) : boxFrom c ε hk (boxTo c ε hk v) = v :=
  funext fun i => by
    have := (hε (Fin.castLE hk i)).ne'
    simp only [boxFrom, boxTo]
    field_simp
    ring

lemma boxTo_boxFrom (hε : ∀ i, 0 < ε i) {k : ℕ} (hk : k ≤ n) (t : Fin k → ℝ) : boxTo c ε hk (boxFrom c ε hk t) = t :=
  funext fun i => by
    have := (hε (Fin.castLE hk i)).ne'
    simp only [boxFrom, boxTo]
    field_simp
    ring

lemma abs_lt_iff_boxTo (hε : ∀ i, 0 < ε i) {k : ℕ} (hk : k ≤ n) (v : Fin k → ℝ) (i : Fin k) :
    |v i - c (Fin.castLE hk i)| < ε (Fin.castLE hk i) ↔ boxTo c ε hk v i ∈ Ioo (-1 : ℝ) 1 := by
  have h := hε (Fin.castLE hk i)
  simp only [boxTo, mem_Ioo, abs_lt, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The affine framed homeomorphism of a product box onto the open cube**, `v ↦ (v - c) / ε`. -/
def boxHomeo (hε : ∀ i, 0 < ε i) (hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), v ∈ W k ↔
      ∀ i : Fin k, |v i - c (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)| <
        ε (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)) :
    FramedHomeo W (cubes n) where
  e k :=
    { toFun := fun v => ⟨boxTo c ε (Nat.lt_succ_iff.1 k.2) v.1, fun i =>
        (abs_lt_iff_boxTo hε _ _ i).1 ((hW k v.1).1 v.2 i)⟩
      invFun := fun t => ⟨boxFrom c ε (Nat.lt_succ_iff.1 k.2) t.1, (hW k _).2 fun i => by
        rw [abs_lt_iff_boxTo hε, boxTo_boxFrom hε]
        exact t.2 i⟩
      left_inv := fun _ => Subtype.ext (boxFrom_boxTo hε _ _)
      right_inv := fun _ => Subtype.ext (boxTo_boxFrom hε _ _)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
        (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const).div_const _) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
        (continuous_const.add (continuous_const.mul
          ((continuous_apply i).comp continuous_subtypeVal)) :
          Continuous fun a : cubes n k => c (Fin.castLE _ i) + ε (Fin.castLE _ i) * a.1 i)) _ }
  framed _ _ _ _ := rfl
  mono k hk _ _ _ h := div_lt_div_of_pos_right (sub_lt_sub_right h _) (hε _)

lemma boxHomeo_symm_apply (hε : ∀ i, 0 < ε i) (hW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), v ∈ W k ↔
      ∀ i : Fin k, |v i - c (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)| <
        ε (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)) (p : cubes n (Fin.last n)) :
    (((boxHomeo hε hW).e (Fin.last n)).symm p).1 = fun i => c i + ε i * p.1 i :=
  funext fun _ => rfl

end Box

/-! ### Framed embeddings -/

/-- **A framed embedding followed by an inclusion of supports**, open at the top. -/
def FramedEmb.inclusion (U : FramedEmb W) (h : ∀ k, W k ⊆ Z k)
    (ho : IsOpen (Z (Fin.last n) ↓∩ W (Fin.last n))) : FramedEmb Z where
  φ k q := Set.inclusion (h k) (U.φ k q)
  framed k hk q := U.framed k hk q
  isOpenEmbedding := (IsOpenEmbedding.inclusion (h _) ho).comp U.isOpenEmbedding

/-- **A framed embedding followed by a framed homeomorphism.** -/
def FramedEmb.mapHomeo (U : FramedEmb W) (E : FramedHomeo W Z) : FramedEmb Z where
  φ k q := E.e k (U.φ k q)
  framed k hk q := by
    have h := U.framed k hk q
    have hw : Fin.init (U.φ ⟨k + 1, by omega⟩ q).1 ∈ W ⟨k, by omega⟩ := by
      rw [h]; exact (U.φ _ _).2
    rw [E.framed k hk _ hw]
    exact congrArg (fun w => (E.e ⟨k, by omega⟩ w).1)
      (Subtype.ext h : (⟨_, hw⟩ : W ⟨k, by omega⟩) = _)
  isOpenEmbedding := (E.e _).isOpenEmbedding.comp U.isOpenEmbedding

/-! ### Antisymmetry depends only on the partition -/

/-- **The entrance path order is antisymmetric for one labelling iff for another with the same
strata.** -/
theorem isEntrAntisymm_of_iff {X J K : Type*} [TopologicalSpace X] {g : X → J} {h : X → K}
    (hgh : ∀ a b, g a = g b ↔ h a = h b) (hh : IsEntrAntisymm h) : IsEntrAntisymm g := by
  have hpre : ∀ a, g ⁻¹' {g a} = h ⁻¹' {h a} := fun a => by
    ext x; exact hgh x a
  have key : ∀ r s, Entr g r s → r = s ∨
      ∃ a b, g a = r ∧ g b = s ∧ Entr h (h a) (h b) := by
    intro r s hrs
    induction hrs with
    | refl => exact Or.inl rfl
    | @tail t s _ hts ih =>
      obtain ⟨q, hq⟩ := hts.nonempty_left
      obtain ⟨p, hp, hps⟩ := hts
      have hq' : g q = t := hq
      have hm : ClosureMeets h (h q) (h p) := by
        refine ⟨p, ?_, rfl⟩
        rw [← hpre q, hq']
        exact hp
      rcases ih with rfl | ⟨a, b, ha, hb, hab⟩
      · exact Or.inr ⟨q, p, hq', hps, Relation.ReflTransGen.single hm⟩
      · have hbq : h b = h q := (hgh b q).1 (hb.trans hq'.symm)
        exact Or.inr ⟨a, p, ha, hps, hab.tail (hbq ▸ hm)⟩
  intro r s h₁ h₂
  rcases key r s h₁ with e | ⟨a, b, rfl, rfl, hab⟩
  · exact e
  rcases key (g b) (g a) h₂ with e | ⟨b', a', hb', ha', hba⟩
  · exact e.symm
  have e₁ : h b' = h b := (hgh b' b).1 hb'
  have e₂ : h a' = h a := (hgh a' a).1 ha'
  rw [e₁, e₂] at hba
  exact (hgh a b).2 (hh hab hba)

/-! ### Box charts -/

/-- **Cells of a mesh are its classes of the top stage relation.** -/
lemma cellOf_eq_iff_rel (M : NMesh n) (hM : M.HasEntrBundles)
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (x y : Z (Fin.last n)) :
    cellOf M hM ((M.zHomeo hZ).symm x) = cellOf M hM ((M.zHomeo hZ).symm y) ↔
      M.stageSetoid n (Z (Fin.last n)) x y := by
  rw [stageSetoid_iff (fun v hv => (hZ _ v).2 hv)]
  have h := rel_topFlat M ((M.zHomeo hZ).symm x) ((M.zHomeo hZ).symm y)
  rw [M.topFlat_zHomeo_symm hZ x, M.topFlat_zHomeo_symm hZ y] at h
  change _ ↔ M.Rel n _ _
  rw [h]
  unfold cellOf
  rw [(topIso M hM).symm.injective.eq_iff]
  exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

/-- **Box charts** (MD arXiv:2208.13758, Obs. 2.3.2, the chart of a shrunk star): around a point
`z` of an open mesh `M` on `Z`, for every `ρ > 0`, there are radii `0 < εᵢ ≤ ρ`, a framed embedding
`U` of the open cube with `U p = c + ε • p` for `c` the flat coordinates of `z`, and an open mesh
`N` on the open cube with a lower embedding of entrance path trusses `ETrs N ↪ ETrs M` sending the
cell of each `p` to the cell of `U p`.  The mesh `N` is the box star of `M` at `z`
(`exists_boxStar`) pushed along `boxHomeo`. -/
theorem exists_boxChart (M : NMesh n) (hO : M.IsOpenTower)
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) (z : M.TopSp)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ε : Fin n → ℝ) (U : FramedEmb Z), (∀ i, 0 < ε i ∧ ε i ≤ ρ) ∧
      (∀ p, (U.φ (Fin.last n) p).1 = fun i => (M.zHomeo hZ z).1 i + ε i * p.1 i) ∧
      ∃ (N : NMesh n) (hNO : N.IsOpenTower)
        (hNZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ cubes n k)
        (φ : (ETrsGen N (N.hasEntrBundlesOpen hNO)).top →o
          (ETrsGen M (M.hasEntrBundlesOpen hO)).top),
        (ETrsGen N (N.hasEntrBundlesOpen hNO)).toSnoc.IsLowerEmbOver
          (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ ∧
        ∀ p, φ (cellOf N _ ((N.zHomeo hNZ).symm p)) =
          cellOf M _ ((M.zHomeo hZ).symm (U.φ _ p)) := by
  obtain ⟨ε, C, hε, hbox⟩ := M.exists_boxStar hO z hρ
  let _ : StarChoice M hO z := C
  have hR := M.refines_cellStrat hZ
  set B := M.starMesh hO z
  have hBO : B.IsOpenTower := M.isOpenTower_starMesh hO z
  have hεp : ∀ i, 0 < ε i := fun i => (hε i).1
  set E := boxHomeo hεp hbox
  obtain ⟨N, -, hNO, hNZ, hNs⟩ := exists_pushTower hBO.isBundleTower (M.starSupp_mem hO z) E
    (fibBdd_cubes n)
  have hNO := hNO hBO
  obtain ⟨φ₁, hφ₁, hc₁⟩ := exists_lowerEmb_of_stageSetoid hBO hNO (M.starSupp_mem hO z) hNZ E hNs
  obtain ⟨φ₂, hφ₂, hc₂⟩ := M.exists_lowerEmb_starMesh hO z hR
  have hopen : IsOpen (Z (Fin.last n) ↓∩ M.starSupp hO z (Fin.last n)) :=
    (isOpen_supp_last _ hBO (M.starSupp_mem hO z)).preimage continuous_subtypeVal
  set U : FramedEmb Z := (FramedEmb.ofFramedHomeo (E.symm (M.projClosed_starSupp hO z))).inclusion
    (M.starSupp_subset hO z hR) hopen
  refine ⟨ε, U, hε, fun p => ?_, N, hNO, hNZ, φ₂.comp φ₁, hφ₁.trans hφ₂, fun p => ?_⟩
  · change (((boxHomeo hεp hbox).e (Fin.last n)).symm p).1 = _
    rw [boxHomeo_symm_apply]
    rfl
  · change φ₂ (φ₁ _) = _
    rw [hc₁, hc₂]
    rfl

/-! ### Tame links -/

/-- **Tame links from tame products**: whenever an open mesh refines `𝕀ᵏ × cone(g)` on the open
`(k + m)`-cube, some open mesh refines `cone(g)` on the open `m`-cube.  This is how MD obtains the
tameness of the link of a tame framed conical point (restricting the mesh to a fibre over `𝕀ᵏ`, as
in the proof of MD arXiv:2208.13758, Lemma 2.3.1 (1)).  For `k = 0` it is immediate
(`hasTameLinks_zero`); in general it is `hasTameLinks`. -/
def HasTameLinks (k m : ℕ) : Prop :=
  ∀ (n : ℕ) (h : k + m = n) (J : Type) (g : (Fin m → ℝ) → Option J), IsConeStrat g →
    (∃ N : NMesh n, N.IsOpenTower ∧ N.Refines (cubes n) (coneLabel k m h g)) →
    ∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1)

/-- **Tame links without a cube factor**: the refining mesh of the model is one of the link. -/
theorem hasTameLinks_zero (m : ℕ) : HasTameLinks 0 m := by
  rintro n h J g - ⟨N, hO, hR⟩
  obtain rfl : m = n := by omega
  refine ⟨N, hO, hR.supp, fun x y hxy => ?_⟩
  have e : ∀ p : openCube m, coneLabel 0 m h g p = g p.1 := fun p =>
    congrArg g (funext fun i => congrArg p.1 (Fin.ext (Nat.zero_add _)))
  have := hR.le hxy
  change coneLabel 0 m h g x = coneLabel 0 m h g y at this
  change g x.1 = g y.1
  rwa [e, e] at this

/-! ### Tame charts at the apex of `𝕀ᵏ × cone` -/

lemma cubeTailIter_apply {m : ℕ} {Y : ∀ j : Fin (m + 2), Set (Fin j → ℝ)} :
    (k : ℕ) → (w : cubeSuppIter k Y (Fin.last (m + k + 1))) → (i : Fin (m + 1)) →
    (cubeTailIter k w).1 i = w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩
  | 0, w, i => by
    change w.1 i = _
    exact congrArg w.1 (Fin.ext (by simp))
  | k + 1, w, i => by
    rw [show cubeTailIter (k + 1) w = cubeTailIter k (cubeTail w) from rfl,
      cubeTailIter_apply k (cubeTail w) i]
    change Fin.tail w.1 _ = _
    simp only [Fin.tail]
    exact congrArg w.1 (Fin.ext (by simp only [Fin.val_succ]; omega))

section ConeChart

variable {m : ℕ} {B : PartOrd.{0}} {β : PartOrd.of (FPos pointStrat.{0, 0}) ≃o B} {C : Type*}
  [CategoryTheory.Category C] {U : LSTower B (m + 1) C}

/-- **Tame framed conicality at the apex of a coarsening onto `O𝕋ᵏ × cone`** (MD
arXiv:2208.13758, Obs. 2.3.2 in tame form and Rmk. 2.1.9, the cone case).  Let `U` be a stratified
open cone with top cell `u`, and `d` an endpoint-preserving coarsening of the entrance path truss
of an open mesh `N` refining a posetal `f` onto `O𝕋ᵏ × U`, through whose labels the strata of `f`
are read off.  Then, given tame links (`HasTameLinks k (m + 1)`), `f` is tame framed conical at
every point `z₀` whose cell goes to the label of `u`.

The chart: `N` is framed homeomorphic to `𝕀ᵏ × coneMesh U` (`exists_framedHomeo_of_hom_cone`).  The
image of `z₀` lies over the apex `c` of `coneMesh U`, whose open star is star-shaped
(`exists_starRegion_coneMesh`).  A box chart of the pushed mesh at that point, small enough to
lie over the star region (`exists_boxChart`), is radial in the cone coordinates: the stratum of a
point is the stratum along its ray (`rayStrat_eq_iff`). -/
theorem tameFramedConicalAt_of_hom_cone (u : U.top) (hu0 : ∀ i, U.tower.dimSig u i = 0)
    (huo : U.IsOwnStratum u) (k : ℕ) (hlink : HasTameLinks k (m + 1)) (N : NMesh (m + k + 1))
    (hO : N.IsOpenTower) {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    {I : Type*} {f : Z (Fin.last (m + k + 1)) → I} (hf : IsEntrAntisymm f) (hR : N.Refines Z f)
    (d : (ETrsGen N (N.hasEntrBundlesOpen hO)).Hom ((coneTower β U).unitsCons k) OrderHom.id)
    (hdc : d.IsCoarsening) (hde : d.IsEndPres)
    (hg : ∀ v v', f v = f v' ↔
      coneLabIter k (d.top (cellOf N _ ((N.zHomeo hR.supp).symm v))) =
        coneLabIter k (d.top (cellOf N _ ((N.zHomeo hR.supp).symm v'))))
    (z₀ : N.TopSp) (hz₀ : coneLabIter k (d.top (cellOf N _ z₀)) = U.label.obj u) :
    N.TameFramedConicalAt hO hR z₀ := by
  classical
  obtain ⟨hT, E, hlab⟩ := exists_framedHomeo_of_hom_cone k N hO hR.supp d hdc hde
  have hO₀ := isOpenTower_CMshGenAux (coneTower β U) hT ptI ptR ptR_ptI ptPCell
  have hOk := isOpenTower_cubeMeshIter hO₀ k
  have hRk := refines_cubeMeshIter (refines_coneMesh β U) k
  -- push `N` onto `𝕀ᵏ × coneSupp`
  obtain ⟨N', -, hN'O, hN'W, hN's⟩ := exists_pushTower hO.isBundleTower hR.supp E
    (fibBdd_of_mem hOk.isBundleTower hRk.supp)
  have hN'O := hN'O hO
  obtain ⟨φ₁, hφ₁, hc₁⟩ := exists_lowerEmb_of_stageSetoid hO hN'O hR.supp hN'W E hN's
  -- the apex and its star region
  obtain ⟨c, V, hVo, hcV, hcl, hcown, hray⟩ := exists_starRegion_coneMesh hT u hu0 huo
  obtain ⟨z₁, -, hz₁, -⟩ := exists_apex_coneMesh u hu0 huo (β := β)
  set w₀ := E.e _ (N.zHomeo hR.supp z₀)
  have hw₀l : coneStrat β U (cubeTailIter k w₀) = U.label.obj u := by
    rw [← cubeStratIter_apply (coneStrat β U) k w₀, hlab, Homeomorph.symm_apply_apply]
    exact hz₀
  have hw₀c : cubeTailIter k w₀ = c := by
    have h₁ := hz₁ _ (by rw [Homeomorph.apply_symm_apply]; exact hw₀l)
    have h₂ := hz₁ _ (by rw [Homeomorph.apply_symm_apply]; exact hcl)
    exact ((coneMesh β U).zHomeo (coneSupp_iff β U)).symm.injective (h₁.trans h₂.symm)
  have hw₀i : ∀ i : Fin (m + 1), w₀.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩ = c.1 i := fun i => by
    rw [← cubeTailIter_apply, hw₀c]
  -- a box around `w₀` over the star region
  have hSo : IsOpen (coneSupp β U (Fin.last (m + 1))) :=
    isOpen_supp_last _ hO₀ (coneSupp_iff β U)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hVo.inter hSo) c.1 ⟨hcV, c.2⟩
  obtain ⟨ε, U₀, hε, hU₀, N₂, hN₂O, hN₂Z, φ₂, hφ₂, hc₂⟩ :=
    exists_boxChart N' hN'O hN'W ((N'.zHomeo hN'W).symm w₀) hρ
  rw [Homeomorph.apply_symm_apply] at hU₀
  have hZp := projClosed_of_mem hR.supp
  set Uc : FramedEmb Z := U₀.mapHomeo (E.symm hZp)
  have hUc : ∀ p, E.e (Fin.last _) (Uc.φ _ p) = U₀.φ _ p := fun p =>
    Homeomorph.apply_symm_apply (E.e (Fin.last _)) _
  -- the radial model
  have hkn : k + (m + 1) = m + k + 1 := by omega
  let ε' : Fin (m + 1) → ℝ := fun i => ε ⟨k + i, by omega⟩
  let yq : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun q i => c.1 i + ε' i * q i
  let G : (Fin (m + 1) → ℝ) → Option C := fun q =>
    if h : yq q ∈ coneSupp β U (Fin.last (m + 1)) then some (coneStrat β U ⟨yq q, h⟩) else none
  let V₀ : Set (Fin (m + 1) → ℝ) := {q | yq q ∈ V ∧ yq q ∈ coneSupp β U (Fin.last (m + 1))}
  let g := rayStrat 0 1 G
  have hG : ∀ q (h : yq q ∈ coneSupp β U (Fin.last (m + 1))), G q = some (coneStrat β U ⟨yq q, h⟩) :=
    fun q h => by simp only [G, h, ↓reduceDIte]
  have hyq0 : yq 0 = c.1 := funext fun i => by simp [yq]
  have hmem : ∀ p : Fin (m + 1) → ℝ, ‖p‖ < 1 → (0 : Fin (m + 1) → ℝ) + (1 : ℝ) • p ∈ V₀ := by
    intro p hp
    rw [zero_add, one_smul]
    refine hball (Metric.mem_ball.2 ((dist_pi_lt_iff hρ).2 fun i => ?_))
    rw [Real.dist_eq]
    have hpi : |p i| < 1 := lt_of_le_of_lt (by simpa using norm_le_pi_norm p i) hp
    have hεi := hε ⟨k + i, by omega⟩
    change |c.1 i + ε' i * p i - c.1 i| < ρ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hεi.1]
    nlinarith [abs_nonneg (p i)]
  have hray₀ : ∀ v ∈ V₀, ∀ l : ℝ, 0 < l → l ≤ 1 →
      (0 : Fin (m + 1) → ℝ) + l • (v - 0) ∈ V₀ ∧ G (0 + l • (v - 0)) = G v := by
    intro v hv l hl0 hl1
    rw [sub_zero, zero_add]
    obtain ⟨v', hv', hv'V, hv'l⟩ := hray ⟨yq v, hv.2⟩ hv.1 l hl0 hl1
    have e : yq (l • v) = v'.1 := by
      rw [hv']
      funext i
      simp only [yq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hv'm : yq (l • v) ∈ coneSupp β U (Fin.last (m + 1)) := e ▸ v'.2
    refine ⟨⟨e ▸ hv'V, hv'm⟩, ?_⟩
    rw [hG _ hv'm, hG _ hv.2, ← hv'l]
    exact congrArg (fun w => some (coneStrat β U w)) (Subtype.ext e)
  have hown : ∀ v ∈ V₀, G v = G 0 → v = 0 := by
    intro v hv hv0
    have hc0 : yq 0 ∈ coneSupp β U (Fin.last (m + 1)) := hyq0 ▸ c.2
    rw [hG _ hv.2, hG _ hc0, Option.some_inj] at hv0
    have e0 : (⟨yq 0, hc0⟩ : coneSupp β U (Fin.last (m + 1))) = c := Subtype.ext hyq0
    rw [e0, hcl] at hv0
    have e := congrArg Subtype.val (hcown ⟨yq v, hv.2⟩ hv.1 hv0)
    funext i
    have hi := congrFun e i
    simp only [yq, add_eq_left, mul_eq_zero] at hi
    exact hi.resolve_left (hε ⟨k + i, by omega⟩).1.ne'
  have hgeq : ∀ p q : Fin (m + 1) → ℝ, ‖p‖ < 1 → ‖q‖ < 1 → (g p = g q ↔ G p = G q) :=
    fun p q hp hq => by
      have := rayStrat_eq_iff one_pos hmem hray₀ hown hp hq
      simpa only [zero_add, one_smul] using this
  -- the model labels are read off through `d`
  let tl : openCube (m + k + 1) → Fin (m + 1) → ℝ := fun p i => p.1 ⟨k + i, by omega⟩
  have htl : ∀ p, ‖tl p‖ < 1 := fun p => mem_openCube_iff_norm.1 fun i => p.2 _
  have hyt : ∀ p, yq (tl p) = (cubeTailIter k (U₀.φ _ p)).1 := fun p => by
    funext i
    rw [cubeTailIter_apply, hU₀]
    beta_reduce
    rw [hw₀i]
  have hGt : ∀ p, G (tl p) =
      some (coneLabIter k (d.top (cellOf N _ ((N.zHomeo hR.supp).symm (Uc.φ _ p))))) := fun p => by
    have hm : yq (tl p) ∈ coneSupp β U (Fin.last (m + 1)) := (hyt p).symm ▸ (cubeTailIter k _).2
    rw [hG _ hm, ← hlab, hUc, cubeStratIter_apply]
    exact congrArg (fun w => some (coneStrat β U w)) (Subtype.ext (hyt p))
  have hcl' : ∀ p : openCube (m + k + 1), coneLabel k (m + 1) hkn g p = g (tl p) := fun _ => rfl
  have key : ∀ p q : openCube (m + k + 1), coneLabel k (m + 1) hkn g p = coneLabel k (m + 1) hkn g q ↔
      coneLabIter k (d.top (cellOf N _ ((N.zHomeo hR.supp).symm (Uc.φ _ p)))) =
        coneLabIter k (d.top (cellOf N _ ((N.zHomeo hR.supp).symm (Uc.φ _ q)))) := fun p q => by
    rw [hcl', hcl', hgeq _ _ (htl p) (htl q), hGt, hGt, Option.some_inj]
  have keyf : ∀ p q : openCube (m + k + 1), coneLabel k (m + 1) hkn g p =
      coneLabel k (m + 1) hkn g q ↔ f (Uc.φ _ p) = f (Uc.φ _ q) := fun p q =>
    (key p q).trans (hg _ _).symm
  -- the refining mesh of the model, and the lower embedding
  have hφc : ∀ p, (φ₁.comp φ₂) (cellOf N₂ _ ((N₂.zHomeo hN₂Z).symm p)) =
      cellOf N _ ((N.zHomeo hR.supp).symm (Uc.φ _ p)) := fun p => by
    change φ₁ (φ₂ _) = _
    rw [hc₂, hc₁]
    rfl
  have hN₂R : N₂.Refines (cubes (m + k + 1)) (coneLabel k (m + 1) hkn g) := by
    refine ⟨hN₂Z, fun x y hxy => ?_⟩
    have h₁ := (cellOf_eq_iff_rel N₂ (N₂.hasEntrBundlesOpen hN₂O) hN₂Z x y).2 hxy
    have h₂ := congrArg (φ₁.comp φ₂) h₁
    rw [hφc, hφc] at h₂
    exact (key x y).2 (congrArg (fun e => coneLabIter k (d.top e)) h₂)
  -- the antisymmetry of the link
  let sec : cubes (m + 1) (Fin.last (m + 1)) → openCube (m + k + 1) := fun q =>
    ⟨fun j => if hj : k ≤ j.1 then q.1 ⟨j.1 - k, by simp only [Fin.val_last]; omega⟩ else 0, fun j => by
      by_cases hj : k ≤ j.1
      · simp only [hj, ↓reduceDIte]; exact q.2 _
      · simp only [hj, ↓reduceDIte]; norm_num⟩
  have hsec : Continuous sec := Continuous.subtype_mk (continuous_pi fun j => by
    by_cases hj : k ≤ j.1
    · simp only [hj, ↓reduceDIte]; exact (continuous_apply _).comp continuous_subtypeVal
    · simp only [hj, ↓reduceDIte]; exact continuous_const) _
  have htsec : ∀ q, tl (sec q) = q.1 := fun q => funext fun i => by
    simp only [tl, sec, show k ≤ k + i.1 by omega, ↓reduceDIte]
    exact congrArg q.1 (Fin.ext (by simp))
  have hanti : IsEntrAntisymm (fun v : cubes (m + 1) (Fin.last (m + 1)) => g v.1) := by
    refine isEntrAntisymm_of_iff (h := f ∘ Uc.φ _ ∘ sec) (fun a b => ?_)
      (isEntrAntisymm_comp hf (Uc.isOpenEmbedding.continuous.comp hsec))
    have := keyf (sec a) (sec b)
    rwa [hcl', hcl', htsec, htsec] at this
  -- the point
  have hU₀0 : U₀.φ _ ⟨0, fun _ => by norm_num⟩ = w₀ := Subtype.ext (by rw [hU₀]; simp)
  refine ⟨k, m + 1, hkn, Set (Fin (m + 1) → ℝ), g, Uc, isConeStrat_rayStrat 0 1 G,
    fun p q h => (keyf p q).1 h, fun p q _ h => (keyf p q).2 h,
    ⟨⟨0, fun _ => by norm_num⟩, fun _ _ => rfl, ?_⟩, hanti,
    hlink _ hkn _ g (isConeStrat_rayStrat 0 1 G) ⟨N₂, hN₂O, hN₂R⟩,
    N₂, hN₂O, hN₂R, φ₁.comp φ₂, hφ₂.trans hφ₁, hφc⟩
  change (E.e _).symm (U₀.φ _ _) = _
  rw [hU₀0, Homeomorph.symm_apply_apply]

end ConeChart

/-- **Tame framed conicality where the stratification is constant** (the point-cone case,
`k = n`): if `f` is constant, every point of an open mesh refining `f` is tame framed conical,
with the cube chart of a box (`exists_boxChart`) and the empty link. -/
theorem tameFramedConicalAt_of_const (N : NMesh n) (hO : N.IsOpenTower) {I : Type*}
    {f : Z (Fin.last n) → I} (hR : N.Refines Z f) (hc : ∀ v v', f v = f v') (z₀ : N.TopSp) :
    N.TameFramedConicalAt hO hR z₀ := by
  obtain ⟨ε, U, -, hU, N₂, hN₂O, hN₂Z, φ, hφ, hφc⟩ := exists_boxChart N hO hR.supp z₀ one_pos
  have hgc : IsConeStrat (fun _ : Fin 0 → ℝ => (none : Option Empty)) :=
    ⟨rfl, fun v hv => absurd (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩
  refine ⟨n, 0, rfl, Empty, fun _ => none, U, hgc, fun p q _ => hc _ _, fun _ _ _ _ => rfl,
    ⟨⟨0, fun _ => by norm_num⟩, fun j hj => absurd j.2 (by omega), Subtype.ext ?_⟩, ?_, ?_, N₂,
    hN₂O, ⟨hN₂Z, fun _ _ _ => rfl⟩, φ, hφ, hφc⟩
  · rw [hU]
    simp
  · refine isEntrAntisymm_of_rank (fun _ => 0) fun r s ⟨p, hp, hps⟩ => Or.inl ?_
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
    exact (hx.symm.trans hps : _)
  · refine ⟨PUnit.unit, trivial, ⟨fun k v => ?_, fun _ _ _ => rfl⟩⟩
    fin_cases k
    exact ⟨fun _ i => i.elim0, fun _ => MeshTower.mem_zero _ _⟩

universe u

/-- **Tame star charts, given tame links** (MD arXiv:2208.13758, Obs. 2.3.2 in tame form, and
Rmk. 2.1.9): at every cell of an open `n`-mesh refining a posetal `f` that satisfies the cone
criterion, the shrunk-star submesh is tame framed conical at its centre, provided links of tame
products `𝕀ᵏ × cone` are tame for `0 < k` (`HasTameLinks`, which holds for `k = 0` by
`hasTameLinks_zero`).

The normal form of the local brace is the unit tower on a point cone, where the restricted
stratification is constant (`tameFramedConicalAt_of_const`), or `O𝕋ᵏ × U` for a stratified open
cone `U`, where the coarsening of the star onto it (`exists_coneHom_of_coarsening`) gives the
chart (`tameFramedConicalAt_of_hom_cone`). -/
theorem hasTameStarCharts_of_hasTameLinks (hl : ∀ k m, 0 < k → k + m = n → HasTameLinks k m) :
    HasTameStarCharts.{u} n := by
  intro Z I f _ M hO hR z h
  set hΦ := M.hasEntrBundlesOpen hO
  set A := M.strTruss hΦ hR
  set x := cellAt M hΦ z
  set L := A.localBraceOver x _ rfl
  set R := L.nf
  have hA : A.tower.IsFibOpen := Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hO hΦ)
  have hL : L.tower.IsFibOpen := A.tower.isFibOpen_localBraceOver hA x _ rfl
  have hRO : R.tgt.tower.IsFibOpen := R.map.isCoarsening.isFibOpen hL
  have htop : IsTop (R.map.toFun (A.apex x)) := R.map.isTop_map (t := A.apex x) fun e => e.2
  have hcube := (R.tgt.isCubeCone_iff (LSTower.isNormal_tgt_of_isTop (LSTower.isTop_nf _)) hRO
    htop).2 ⟨h.1, h.2⟩
  rcases hcube with ⟨K, -, c, -⟩ | ⟨m, k, hmk, U, ⟨-, u, hu, hu0, huo⟩, c, -⟩
  · -- the point cone: the restricted stratification is constant
    have hconst : ∀ e : L.top, L.label.obj e = L.label.obj (A.apex x) := by
      intro e
      rw [← LSTower.label_obj_eq (R.map.comp c) e, ← LSTower.label_obj_eq (R.map.comp c) (A.apex x)]
      congr 1
      exact Subtype.ext (MeshFamily.fpos_pointStrat_subsingleton _ _)
    refine tameFramedConicalAt_of_const _ _ _ (fun v v' => ?_) _
    rw [starStrat_eq_label, starStrat_eq_label]
    exact congrArg Subtype.val ((hconst _).trans (hconst _).symm)
  · subst hmk
    obtain ⟨γ, D, hDc, hDe, hg, hv⟩ := M.exists_coneHom_of_coarsening hO z hR hu (R.map.comp c)
    have hlk : HasTameLinks k (m + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hasTameLinks_zero _
      · exact hl k (m + 1) hk (by omega)
    refine tameFramedConicalAt_of_hom_cone (β := γ) u hu0 huo k hlk _ _
      (M.isEntrAntisymm_starStrat hO z hR) _ D hDc hDe hg _ ?_
    have e : ((M.starMesh hO z).zHomeo (M.starSupp_mem hO z)).symm (M.starSuppPt hO z) =
        M.starPoint hO z := Homeomorph.symm_apply_apply _ _
    rw [← e]
    exact hv

/-! ### Fibre restrictions and tame links -/

/-- **The fibre of an open mesh on the cube over the centre of the first coordinate** (MD
arXiv:2208.13758, Lemma 2.3.1 (1), proof: restricting a refining mesh to a fibre).  If an open
`(n + 1)`-mesh `N` on the open cube refines `f`, then the inductive pullback of the upper `n`
levels of `N` to the point `0` of the bottom interval is an open `n`-mesh on the open cube
refining `w ↦ f (0, w)`. -/
theorem exists_fibre_cubes (N : NMesh (n + 1)) (hO : N.IsOpenTower) {J : Type*}
    {f : openCube (n + 1) → J} (hR : N.Refines (cubes (n + 1)) f) :
    ∃ N' : NMesh n, N'.IsOpenTower ∧
      N'.Refines (cubes n) (fun w => f ⟨Fin.cons 0 w.1, cons_mem_openCube (by norm_num) w.2⟩) := by
  obtain ⟨F, T⟩ := N
  have hm : ∀ (j : Fin (n + 1)) (w : Fin j → ℝ),
      (∃ h : ((), (0 : ℝ)) ∈ F.total, T.Mem j (⟨((), 0), h⟩, w)) ↔ w ∈ cubes n j := by
    intro j w
    have e := hR.supp j.succ (Fin.cons 0 w)
    simp only [Fin.val_succ] at e
    change (∃ h : ((), (Fin.cons 0 w : Fin (j + 1) → ℝ) 0) ∈ F.total,
      T.Mem j (⟨((), (Fin.cons 0 w : Fin (j + 1) → ℝ) 0), h⟩,
        (Fin.tail (Fin.cons 0 w : Fin (j + 1) → ℝ) : Fin j → ℝ))) ↔ _ at e
    simp only [Fin.cons_zero, Fin.tail_cons] at e
    refine e.trans ⟨fun h i => by simpa using h i.succ, fun h => ?_⟩
    exact cons_mem_openCube (by norm_num) h
  obtain ⟨h0, -⟩ := (hm 0 Fin.elim0).2 (fun i => i.elim0)
  let G : PUnit.{1} → F.total := fun _ => ⟨((), 0), h0⟩
  have hG : Continuous G := continuous_const
  have hσ : ∀ b', F.tot (G b') = (fun _ : PUnit.{1} => F.tot (G PUnit.unit)) (pointStrat b') :=
    fun _ => rfl
  have hL := (hasSingularLimits_of_isOpenTower (n := n + 1) ⟨F, T⟩ hO).2
  refine ⟨T.pull hG (g := fun _ => F.tot (G PUnit.unit)) hσ,
    isOpenTower_pull T hO.2 hL hG (g := fun _ => F.tot (G PUnit.unit)) hσ,
    ⟨fun j w => ?_, fun x y hxy => ?_⟩⟩
  · rw [mem_pull, ← hm]
    exact ⟨fun h => ⟨h0, h⟩, fun ⟨_, h⟩ => h⟩
  · rcases hxy with rfl | h
    · rfl
    refine hR.le (Or.inr ?_)
    change ∃ (hx : ((), (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) 0) ∈ F.total)
      (hy : ((), (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) 0) ∈ F.total),
      T.Rel n (⟨((), (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) 0), hx⟩,
          (Fin.tail (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) : Fin n → ℝ))
        (⟨((), (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) 0), hy⟩,
          (Fin.tail (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) : Fin n → ℝ))
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact ⟨h0, h0, rel_pull T hG (g := fun _ => F.tot (G PUnit.unit)) hσ n _ _ h⟩

/-- **Links of tame products are tame** (MD arXiv:2208.13758, Lemma 2.3.1 (1), proof): an open
mesh refining `𝕀ᵏ × cone(g)` restricts, fibre by fibre over `0 ∈ 𝕀ᵏ` (`exists_fibre_cubes`), to
an open mesh refining `cone(g)`. -/
theorem hasTameLinks : (k m : ℕ) → HasTameLinks k m
  | 0, m => hasTameLinks_zero m
  | k + 1, m => by
    rintro n h J g hg ⟨N, hO, hR⟩
    obtain rfl : n = k + m + 1 := by omega
    obtain ⟨N', hN'O, hN'R⟩ := exists_fibre_cubes N hO hR
    refine hasTameLinks k m (k + m) rfl J g hg ⟨N', hN'O, hN'R.supp, fun x y hxy => ?_⟩
    have e : ∀ w : openCube (k + m), coneLabel (k + 1) m h g
        ⟨Fin.cons 0 w.1, cons_mem_openCube (by norm_num) w.2⟩ = coneLabel k m rfl g w := fun w =>
      congrArg g (funext fun i => by
        change (Fin.cons 0 w.1 : Fin (k + m + 1) → ℝ) ⟨k + 1 + i, _⟩ = _
        rw [show (⟨k + 1 + i, by omega⟩ : Fin (k + m + 1)) = Fin.succ ⟨k + i, by omega⟩ from
          Fin.ext (by simp only [Fin.val_succ]; omega), Fin.cons_succ])
    have := hN'R.le hxy
    change coneLabel (k + 1) m h g _ = coneLabel (k + 1) m h g _ at this
    change coneLabel k m rfl g x = coneLabel k m rfl g y
    rwa [e, e] at this

/-- **Tame star charts in every dimension** (MD arXiv:2208.13758, Obs. 2.3.2 in tame form, and
Rmk. 2.1.9). -/
theorem hasTameStarCharts (n : ℕ) : HasTameStarCharts.{u} n :=
  hasTameStarCharts_of_hasTameLinks fun k m _ _ => hasTameLinks k m

/-- **Combinatorial manifold diagrams are exactly the tame framed conical stratifications**
(MD arXiv:2208.13758, Thm. 2.3.3, open case, with tame framed conicality as in MD Defn. 2.1.5):
for a normalized stratified truss `N` of a posetal `f` with respect to open meshes,
`N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z`. -/
theorem IsNormalizedOf.isCombMDiag_iff {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I : Type u} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N) :
    N.IsCombMDiag ↔ ∀ z, IsTameFramedConicalAt Z f z :=
  hN.isCombMDiag_iff_of_hasTameStarCharts (hasTameStarCharts n)

end NMesh

end FCT.Mesh
