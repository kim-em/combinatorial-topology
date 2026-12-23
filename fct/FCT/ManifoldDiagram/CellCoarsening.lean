module

public import FCT.ManifoldDiagram.CubeCone

/-!
# Realizing coarsenings of entrance path trusses by framed homeomorphisms

Tools for MD arXiv:2208.13758, Thm. 2.3.3 at cells of positive dimension.

* **`NMesh.framedConicalAt_of_const`**: a stratification which is constant on an open,
  projection-closed support is framed conical everywhere, with a full cube factor and no cone
  factor (the point-cone case of the theorem).
* **`NMesh.exists_framedHomeo_of_homs`**: two meshes whose entrance path trusses have
  endpoint-preserving coarsenings `d₁`, `d₂` to the same truss tower `T` have framed homeomorphic
  supports, and the framed homeomorphism `E` matches cells through the coarsenings:
  `d₂ (cell (E z)) = d₁ (cell z)`.  This is the cell-level form of
  `NMesh.exists_framedHomeo_of_coarsenings` (DD arXiv:2112.14700, Constr 4.125 and Prop 4.83): both
  coarsenings are realized by mesh coarsenings onto the classifying mesh of `T`.
* **`MeshTower.eq_of_fpos_eq_of_sing`**: a cell that is singular at every level of a mesh tower
  (an odd height at every level) meets each fibre of the base in at most one point; for
  `n`-meshes, **`NMesh.eq_of_fpos_eq_of_dimSig`**: a cell whose signature in the entrance path
  truss is singular at every level is a single point.
* `Tower.Hom.cast`, `Tower.Hom.IsCoarsening.comp`, `Tower.Hom.IsEndPres.comp`,
  `Tower.Hom.top_comp`: bookkeeping for maps of truss towers.
-/

@[expose] public section

noncomputable section

open Set Topology

/-! ### Maps of truss towers -/

namespace FCT.Truss

universe u

namespace Tower

/-- Transport a map of towers along an equality of base maps. -/
def Hom.cast {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'} {a a' : B →o B'}
    (c : T.Hom T' a) (h : a = a') : T.Hom T' a' := h ▸ c

lemma Hom.isCoarsening_cast {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'}
    {a a' : B →o B'} {c : T.Hom T' a} (h : a = a') (hc : c.IsCoarsening) :
    (c.cast h).IsCoarsening := by
  subst h; exact hc

lemma Hom.isEndPres_cast {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'}
    {a a' : B →o B'} {c : T.Hom T' a} (h : a = a') (hc : c.IsEndPres) :
    (c.cast h).IsEndPres := by
  subst h; exact hc

lemma Hom.top_cast {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'}
    {a a' : B →o B'} (c : T.Hom T' a) (h : a = a') (e : T.top) : (c.cast h).top e = c.top e := by
  subst h; rfl

theorem Hom.IsCoarsening.comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} →
    {h : T.Hom T' α} → {k : T'.Hom T'' β} → h.IsCoarsening → k.IsCoarsening →
    (h.comp k).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hc, hh⟩, ⟨hd, hk⟩ =>
    ⟨hc.comp hd, Hom.IsCoarsening.comp hh hk⟩

theorem Hom.IsEndPres.comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} →
    {h : T.Hom T' α} → {k : T'.Hom T'' β} → h.IsCoarsening → h.IsEndPres → k.IsEndPres →
    (h.comp k).IsEndPres
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hcc, hhc⟩, ⟨hc, hh⟩,
    ⟨hd, hk⟩ => ⟨Bundle.HomOver.IsEndPres.comp hcc hc hd, Hom.IsEndPres.comp hhc hh hk⟩

end Tower

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-! ### Constant stratifications -/

/-- **A stratification constant on an open projection-closed support is framed conical**, with the
full cube factor `k = n` and the empty cone (the point-cone case of MD arXiv:2208.13758,
Thm. 2.3.3). -/
theorem framedConicalAt_of_const (hZ : FramedHomeo.ProjClosed Z) (hZo : IsOpen (Z (Fin.last n)))
    {I : Type*} {f : Z (Fin.last n) → I} (hf : ∀ w w', f w = f w') (z : Z (Fin.last n)) :
    FramedConicalAt Z f z := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hZo z.1 z.2
  set c : Fin n → ℝ := z.1 with hc
  set ε := r / 2 with hεdef
  have hε : 0 < ε := half_pos hr
  have hmem : ∀ p : Fin n → ℝ, ‖p‖ < 1 → c + ε • p ∈ Z (Fin.last n) := fun p hp => hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖p‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp.le hε.le
      _ < r := by rw [mul_one, hεdef]; linarith)
  let ext : (k : ℕ) → (Fin k → ℝ) → Fin n → ℝ := fun k p i => if h : i.val < k then p ⟨i, h⟩ else 0
  have hext : ∀ (k : ℕ) (p : Fin k → ℝ), p ∈ openCube k → ‖ext k p‖ < 1 := by
    intro k p hp
    refine mem_openCube_iff_norm.1 fun i => ?_
    simp only [ext]
    split_ifs
    · exact hp _
    · exact ⟨by norm_num, by norm_num⟩
  let φ : ∀ k : Fin (n + 1), openCube k → Z k := fun k p =>
    ⟨fun i => c (Fin.castLE (Nat.lt_succ_iff.1 k.isLt) i) + ε * p.1 i, by
      have h := projClosed_restrict hZ _ (hmem _ (hext k p.1 p.2)) (n - k) k
        (Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.isLt))
      convert h using 1
      funext i
      simp only [ext, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_castLE, i.isLt,
        ↓reduceDIte]⟩
  have hφl : ∀ p : openCube n, (φ (Fin.last n) p).1 = c + ε • p.1 := fun p => rfl
  let A : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero ε hε.ne').trans (Homeomorph.addLeft c)
  have hA : ∀ v, A v = c + ε • v := fun _ => rfl
  let U : FramedEmb Z :=
    { φ := φ
      framed := fun _ _ _ => rfl
      isOpenEmbedding := by
        refine IsOpenEmbedding.of_comp _ hZo.isOpenEmbedding_subtypeVal ?_
        have e : Subtype.val ∘ φ (Fin.last n) = A ∘ (Subtype.val : openCube n → Fin n → ℝ) :=
          funext fun p => (hφl p).trans (hA p.1).symm
        rw [e]
        exact A.isOpenEmbedding.comp (isOpen_openCube n).isOpenEmbedding_subtypeVal }
  let g : (Fin 0 → ℝ) → Option PUnit := fun _ => none
  have hg : IsConeStrat g := ⟨rfl, fun v hv => absurd (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩
  have h0 : (0 : Fin n → ℝ) ∈ openCube n := fun _ => ⟨by norm_num, by norm_num⟩
  refine ⟨n, 0, Nat.add_zero n, PUnit, g, U, hg, fun _ _ _ => hf _ _, fun _ _ _ _ => rfl,
    ⟨0, h0⟩, fun j hj => absurd j.isLt (by omega), Subtype.ext ?_⟩
  rw [hφl]
  simp only [smul_zero, add_zero, hc]

/-! ### Two meshes coarsening to the same truss tower -/

/-- **Two meshes whose entrance path trusses coarsen to the same truss tower have framed
homeomorphic supports, matching cells through the coarsenings** (DD arXiv:2112.14700, Constr 4.125
and Prop 4.83, the cell-level form of `exists_framedHomeo_of_coarsenings`).  Let `d₁`, `d₂` be
endpoint-preserving coarsenings of `ETrs M₁` and `ETrs M₂` onto a truss tower `T` with monotone
regular ends.  Then a framed homeomorphism `E : Z ≅ W` of the supports satisfies
`d₂ (cell (E z)) = d₁ (cell z)`.  Both coarsenings are realized by mesh coarsenings onto the
classifying mesh of `T`, after identifying each `Mᵢ` with the classifying mesh of its entrance
path truss. -/
theorem exists_framedHomeo_of_homs {M₁ : NMesh n} (hB₁ : M₁.IsBundleTower)
    (hL₁ : M₁.HasSingularLimits) (hΦ₁ : M₁.HasEntrBundles)
    (hZ₁ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₁.Mem k ((), v) ↔ v ∈ Z k)
    (hE₁ : (ETrsGen M₁ hΦ₁).RegEndsMono) {M₂ : NMesh n} (hB₂ : M₂.IsBundleTower)
    (hL₂ : M₂.HasSingularLimits) (hΦ₂ : M₂.HasEntrBundles)
    (hZ₂ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₂.Mem k ((), v) ↔ v ∈ W k)
    (hE₂ : (ETrsGen M₂ hΦ₂).RegEndsMono) {T : Truss.Tower n (PartOrd.of (FPos pointStrat.{0, 0}))}
    (hT : T.RegEndsMono) (d₁ : (ETrsGen M₁ hΦ₁).Hom T OrderHom.id) (hd₁c : d₁.IsCoarsening)
    (hd₁e : d₁.IsEndPres) (d₂ : (ETrsGen M₂ hΦ₂).Hom T OrderHom.id) (hd₂c : d₂.IsCoarsening)
    (hd₂e : d₂.IsEndPres) :
    ∃ E : FramedHomeo Z W, ∀ z, d₂.top (cellOf M₂ hΦ₂ ((M₂.zHomeo hZ₂).symm (E.e _ z))) =
      d₁.top (cellOf M₁ hΦ₁ ((M₁.zHomeo hZ₁).symm z)) := by
  have e₀ : ∀ {α β : FPos pointStrat.{0, 0} ≃o PartOrd.of (FPos pointStrat.{0, 0})}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  set V := CMshGenAux T ptI ptR ptR_ptI ptPCell
  have hΦV : V.HasEntrBundles := hasEntrBundles_CMshGenAux T ptI ptR ptR_ptI ptPCell
  have hΦV₁ := hasEntrBundles_CMshGenAux (ETrsGen M₁ hΦ₁) ptI ptR ptR_ptI ptPCell
  have hΦV₂ := hasEntrBundles_CMshGenAux (ETrsGen M₂ hΦ₂) ptI ptR ptR_ptI ptPCell
  obtain ⟨k₁, k₁', hk₁, hk₁', nk₁, -⟩ := exists_iso_CMshGenAux M₁ hB₁ hL₁ hΦ₁ (ETrsGen M₁ hΦ₁)
    hE₁ ptI ptR ptR_ptI (fun _ ↦ isLowerSet_range_ptI) ptPCell (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl _).cast e₀) hΦV₁
  obtain ⟨k₂, k₂', hk₂, hk₂', nk₂, -⟩ := exists_iso_CMshGenAux M₂ hB₂ hL₂ hΦ₂ (ETrsGen M₂ hΦ₂)
    hE₂ ptI ptR ptR_ptI (fun _ ↦ isLowerSet_range_ptI) ptPCell (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl _).cast e₀) hΦV₂
  let r₁ := CrsMshGenAux d₁ hd₁c hd₁e hT ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
  let r₂ := CrsMshGenAux d₂ hd₂c hd₂e hT ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
  have nr₁ := isNatSq_etrsCrsMshGenAux d₁ hd₁c hd₁e hT ptR_ptI ptR_ptI (β := OrderHom.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
    hΦV₁ hΦV
  have nr₂ := isNatSq_etrsCrsMshGenAux d₂ hd₂c hd₂e hT ptR_ptI ptR_ptI (β := OrderHom.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
    hΦV₂ hΦV
  have hh₁ : (k₁.comp r₁).IsCoarsening := Hom.isCoarsening_comp _ _
    (Hom.isCoarsening_of_eqv k₁ k₁' hk₁ hk₁') (isCoarsening_CrsMshGenAux _ _ _ _ _ _ _ _ _ _ _)
  have hh₂ : (k₂.comp r₂).IsCoarsening := Hom.isCoarsening_comp _ _
    (Hom.isCoarsening_of_eqv k₂ k₂' hk₂ hk₂') (isCoarsening_CrsMshGenAux _ _ _ _ _ _ _ _ _ _ _)
  have hV : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), V.Mem k ((), v) ↔ v ∈ {v | V.Mem k ((), v)} :=
    fun _ _ => Iff.rfl
  set E₁ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₁).toFramed hZ₁ hV
  set E₂ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₂).toFramed hZ₂ hV
  refine ⟨FramedHomeo.trans (projClosed_of_mem hZ₁) E₁ (E₂.symm (projClosed_of_mem hZ₂)),
    fun z ↦ ?_⟩
  set w := (E₂.e (Fin.last n)).symm (E₁.e (Fin.last n) z)
  change d₂.top (cellOf M₂ hΦ₂ ((M₂.zHomeo hZ₂).symm w)) = _
  set p₁ := (M₁.zHomeo hZ₁).symm z
  set p₂ := (M₂.zHomeo hZ₂).symm w
  have hz := toFramed_stageMapOfHom_top _ hh₁ hZ₁ hV p₁
  have hw := toFramed_stageMapOfHom_top _ hh₂ hZ₂ hV p₂
  have hpp : (k₁.comp r₁).topMap.toFun p₁ = (k₂.comp r₂).topMap.toFun p₂ := by
    have h1 : E₁.e _ (M₁.zHomeo hZ₁ p₁) = E₂.e _ (M₂.zHomeo hZ₂ p₂) := by
      simp only [p₁, p₂, w, Homeomorph.apply_symm_apply]
    exact (NMesh.zHomeo _ hV).injective (hz.symm.trans (h1.trans hw))
  set G := etrsCMshGenAuxIso T ptI ptR ptR_ptI ptPCell
  have key : ∀ {M : NMesh n} (hΦ : M.HasEntrBundles) (hΦ' : (CMshGenAux (ETrsGen M hΦ) ptI ptR
      ptR_ptI ptPCell).HasEntrBundles) (k : M.Hom _ (StratHomeo.refl pointStrat).toStratMap)
      (r : (CMshGenAux (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell).Hom V
        (CrsMap.refl pointStrat.{0, 0}).toStratMap)
      (d : (ETrsGen M hΦ).Hom T OrderHom.id),
      Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' k) ((Tower.Iso.refl _).cast (α' :=
        (StratHomeo.refl pointStrat).fposIso.trans (baseIso ptR_ptI ptPCell)) e₀)
        (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell) (Tower.Hom.id _) →
      Tower.Hom.IsNatSq (ETrsGen.map hΦ' hΦV r)
        (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell) G d →
      ∀ p, G.topIso (cellOf V hΦV ((k.comp r).topMap.toFun p)) = d.top (cellOf M hΦ p) := by
    intro M hΦ hΦ' k r d nk nr p
    rw [← map_top_cellOf hΦ hΦV]
    have e1 : (ETrsGen.map hΦ hΦV (k.comp r)).top (cellOf M hΦ p) =
        (ETrsGen.map hΦ' hΦV r).top ((ETrsGen.map hΦ hΦ' k).top (cellOf M hΦ p)) :=
      (congrArg (fun h ↦ Tower.Hom.top h (cellOf M hΦ p))
        (ETrsGen.map_comp hΦ hΦ' hΦV k r)).trans (Tower.Hom.top_comp_apply _ _ _)
    rw [e1, Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nr,
      Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nk,
      Tower.Hom.top_id_apply,
      Tower.Iso.topIso_cast, Tower.Iso.topIso_refl]
  rw [← key hΦ₁ hΦV₁ k₁ r₁ d₁ nk₁ nr₁, ← key hΦ₂ hΦV₂ k₂ r₂ d₂ nk₂ nr₂, hpp]

end NMesh

end FCT.Mesh

/-! ### Cells singular at every level are points -/

namespace FCT.Mesh

open FCT.Truss

namespace MeshTower

universe u v

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]

/-- The cell of a point of the top total space, in the entrance path truss. -/
def cellAt {n : ℕ} (T : MeshTower n σ) (hT : T.HasEntrBundles) (p : T.TopSp) :
    (ETrsGen T hT).top :=
  (topIso T hT).symm (FPos.of T.topStrat p)

/-- **The projection of the cell of `p` to the base is the stratum of the base point of `p`.** -/
theorem proj_cellAt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) →
    (p : T.TopSp) → (ETrsGen T hT).toSnoc.proj (cellAt T hT p) = FPos.of σ (T.baseMap p)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, p => by
    change (STower.cons (B := PartOrd.of (FPos _)) (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hF) (ETrsGen T hT).toSnoc).proj (cellAt T hT p) = _
    rw [STower.proj_cons, OrderHom.comp_coe, Function.comp_apply, proj_cellAt T hT p]
    rfl

/-- **A cell singular at every level meets each fibre over the base in at most one point**: two
points of the top total space with the same stratum and the same base point are equal, if the
signature of their cell in the entrance path truss is singular at every level. -/
theorem eq_of_fpos_eq_of_sing : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) →
    (p q : T.TopSp) → T.topStrat p = T.topStrat q → T.baseMap p = T.baseMap q →
    (∀ i, (ETrsGen T hT).toSnoc.dimSig (cellAt T hT p) i = 0) → p = q
  | 0, _, _, _, _, _, _, _, _, _, _, hb, _ => hb
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, p, q, hs, hb, hd => by
    have hd' : ∀ i, (STower.cons (B := PartOrd.of (FPos _)) (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hF) (ETrsGen T hT).toSnoc).dimSig
        (cellAt T hT p) i = 0 := hd
    have hcell : cellAt T hT p = cellAt T hT q := by
      unfold cellAt
      exact congrArg _ (Subtype.ext hs)
    have hfp : FPos.of F.tot (T.baseMap p) = FPos.of F.tot (T.baseMap q) := by
      rw [← proj_cellAt T hT p, ← proj_cellAt T hT q, hcell]
    have htot : F.tot (T.baseMap p) = F.tot (T.baseMap q) := congrArg Subtype.val hfp
    -- the bottom level is singular
    have h0 := hd' 0
    rw [STower.dimSig_cons, Fin.cons_zero, proj_cellAt T hT p] at h0
    change (if (F.tot (T.baseMap p)).2 % 2 = 0 then (1 : Fin 2) else 0) = 0 at h0
    have hodd : (F.tot (T.baseMap p)).2 % 2 = 1 := by
      by_contra h
      simp only [show (F.tot (T.baseMap p)).2 % 2 = 0 by omega, ↓reduceIte] at h0
      exact absurd h0 (by decide)
    obtain ⟨i, hi⟩ : ∃ i, (F.tot (T.baseMap p)).2 = 2 * i + 1 := ⟨_, (Nat.div_add_mod _ 2).symm.trans
      (by rw [hodd])⟩
    have hp' := (MeshFamily.tot_eq_sing_iff (F := F)).1
      (show F.tot (T.baseMap p) = ((F.tot (T.baseMap p)).1, 2 * i + 1) from Prod.ext rfl hi)
    have hq' := (MeshFamily.tot_eq_sing_iff (F := F)).1
      (show F.tot (T.baseMap q) = ((F.tot (T.baseMap p)).1, 2 * i + 1) by
        rw [← htot]; exact Prod.ext rfl hi)
    have hbase : T.baseMap p = T.baseMap q := by
      have h1 : (T.baseMap p).1.1 = (T.baseMap q).1.1 := hb
      refine Subtype.ext (Prod.ext h1 ?_)
      rw [hp'.2.2, hq'.2.2, h1]
    exact eq_of_fpos_eq_of_sing T hT p q hs hbase fun j => by
      have := hd' j.succ
      rwa [STower.dimSig_cons, Fin.cons_succ] at this

end MeshTower

namespace NMesh

variable {n : ℕ}

lemma cellOf_eq_cellAt (M : NMesh n) (hM : M.HasEntrBundles) (p : M.TopSp) :
    cellOf M hM p = MeshTower.cellAt M hM p := rfl

/-- **A cell of an `n`-mesh that is singular at every level is a single point.** -/
theorem eq_of_fpos_eq_of_dimSig (M : NMesh n) (hM : M.HasEntrBundles) {p q : M.TopSp}
    (h : FPos.of M.topStrat p = FPos.of M.topStrat q)
    (hs : ∀ i, (ETrsGen M hM).toSnoc.dimSig (cellOf M hM p) i = 0) : p = q :=
  MeshTower.eq_of_fpos_eq_of_sing M hM p q (congrArg Subtype.val h) rfl hs

end NMesh

end FCT.Mesh
