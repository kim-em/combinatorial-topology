module

public import FCT.ManifoldDiagram.ClosedStar
public import FCT.ManifoldDiagram.StarTower

/-!
# The shrunk-star tower of a closed mesh (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2, Thm. 2.3.8)

The closed analogue of the shrunk-star tower of `FCT/ManifoldDiagram/StarTower.lean`.  At every
level of a closed mesh tower the open star of the cell of the projection of a top point `z` is
shrunk (`MeshFamily.cshrink`, keeping the closed ends of the band and shrinking the open ones),
and pulled back along the inclusion of the levels below.  The result is a mesh bundle tower whose
ends are closed or open uniformly at each level, with entrance path truss the local brace of the
cell of `z`.

* `MeshFamily.cstarLevel`: one level, the shrunk open star pulled back along a star base;
  **`isBundle_cstarLevel`**, **`regEndsMono_cstarLevel`**, **`cstarLevelIsoOver`** (its entrance
  path bundle is `(entrBundleGen F).restrict x'` over `α`), **`isOpenEmbedding_cstarLevelIncl`**
  (the inclusion of its total space into that of `F` is open: the closed ends are the ends of `F`)
  and **`cstarLevelBase`**.
* `MeshTower.CShrinkChoice`, `cdefaultChoice`, **`MeshTower.cstarTower`**,
  **`isBundleTower_cstarTower`**, **`cstarTowerIso`**: `ETrsGen (cstarTower …) ≅ braceAt T z`;
  `cstarTopBase`, `cstarPt`, `mem_cstarTower`, `topFlat_cstarTop`,
  `braceTopIso_cstarTowerIso`.

The shrunk-star submesh of a closed `n`-mesh and its star mesh property are in
`FCT/ManifoldDiagram/ClosedStarMesh.lean`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter
open scoped Set.Notation

universe u v

namespace FCT.Mesh

/-! ### One level of the closed shrunk-star tower -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v}
  {σ : B → S} [Fact (IsEntrAntisymm σ)] {F : MeshFamily σ}
  (hF : F.IsClosedBundle) (hE : F.IsEntrBundle)
  (hfinσ : (range σ).Finite) (x' : FPos F.tot)
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} [Fact (IsEntrAntisymm σ')]
  (Q : StarBase σ (F.fproj x') σ') (b₀ : B') (p₀ : F.total) (hp₀ : FPos.of F.tot p₀ ≤ x')
  (hb₀ : Q.ι b₀ = p₀.1.1)
include hF hE

include hp₀ in
lemma mem_starSet_fproj_c : p₀.1.1 ∈ starSet (F.fproj x') :=
  ((fpos_le_iff_mband hF.2 hE x' p₀).1 hp₀).1

include hp₀ in
lemma mem_mband_of_le :
    p₀.1.2 ∈ (mband (cstarBand hF.2 hE x') (cstarBand_proper hF.2 hE x')).supp p₀.1.1 :=
  ((fpos_le_iff_mband hF.2 hE x' p₀).1 hp₀).2

include hb₀ in
lemma toStar_eq_of_eq_c : Q.toStar b₀ = ⟨p₀.1.1, mem_starSet_fproj_c hF hE x' p₀ hp₀⟩ :=
  Subtype.ext hb₀

/-- **Shrinking data around a point** `p₀` of the open star of `x'` (closed families): shrinking
data whose shrunk star contains `p₀`. -/
def CShrinkAt : Type u :=
  {E : CShrinkData (cstarBand hF.2 hE x') (starSet (F.fproj x')) //
    p₀.1.2 ∈ (cshrink E).supp ⟨p₀.1.1, mem_starSet_fproj_c hF hE x' p₀ hp₀⟩}

include hfinσ in
/-- **Shrinking data around a point exist** (metrizable base). -/
lemma nonempty_cshrinkAt [TopologicalSpace.MetrizableSpace B] :
    Nonempty (CShrinkAt hF hE x' p₀ hp₀) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (starSet (F.fproj x'))
  obtain ⟨E, h⟩ := exists_cshrinkData hF.2 hE x' hF.1 hF.hasSingularLimits
    (F.finite_range_tot hfinσ) hfinσ ⟨p₀.1.1, mem_starSet_fproj_c hF hE x' p₀ hp₀⟩
    (mem_mband_of_le hF hE x' p₀ hp₀)
  exact ⟨⟨E, h⟩⟩

include hb₀ in
lemma cshrinkAt_spec (E : CShrinkAt hF hE x' p₀ hp₀) :
    p₀.1.2 ∈ (cshrink E.1).supp (Q.toStar b₀) := by
  rw [toStar_eq_of_eq_c hF hE x' Q b₀ p₀ hp₀ hb₀]
  exact E.2

variable (E : CShrinkData (cstarBand hF.2 hE x') (starSet (F.fproj x')))

/-- **One level of the closed shrunk-star tower**: the shrunk open star of `x'`, with shrinking
data `E`, pulled back along the star base `ι`. -/
def cstarLevel : MeshFamily σ' :=
  (cshrink E).pullback Q.continuous_toStar Q.strat_toStar

lemma isBundle_cshrink' :
    (cshrink E).IsBundle ∧ (cshrink E).HasSingularLimits :=
  ⟨isBundle_cshrink hF.2 hE x' hF.1 hF.hasSingularLimits E,
    hasSingularLimits_cshrink hF.2 hE x' hF.1 hF.hasSingularLimits E⟩

theorem isBundle_cstarLevel : (cstarLevel hF hE x' Q E).IsBundle ∧
    (cstarLevel hF hE x' Q E).HasSingularLimits := by
  have h := isBundle_cshrink' hF hE x' E
  exact IsBundle.pullback _ Q.continuous_toStar Q.strat_toStar h.1 h.2

theorem isEntrBundle_cstarLevel : (cstarLevel hF hE x' Q E).IsEntrBundle :=
  isEntrBundle_of_isBundle (isBundle_cstarLevel hF hE x' Q E).1
    (isBundle_cstarLevel hF hE x' Q E).2

/-- **The ends of a level are closed everywhere or nowhere**: the band over a point of the base
star is closed below iff `x'` is the lowest sheet of its fibre, and closed above iff it is the
highest sheet. -/
lemma cstarLevel_closed_iff (b' : B') :
    ((cstarLevel hF hE x' Q E).loClosed (σ' b') ↔ x'.1.2 = 1) ∧
      ((cstarLevel hF hE x' Q E).hiClosed (σ' b') ↔ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1) := by
  have h := Q.strat b'
  have hb := Q.mem_starSet b'
  refine ⟨?_, ?_⟩
  · change (cstarBand hF.2 hE x').LoClosed (Q.ψ (σ' b')) ↔ _
    rw [← h]
    exact cstarBand_loClosed_iff hF.2 hE x' hF.1 hb
  · change (cstarBand hF.2 hE x').HiClosed (Q.ψ (σ' b')) ↔ _
    rw [← h]
    exact cstarBand_hiClosed_iff hF.2 hE x' hF.1 hb

/-- **A level has monotone open ends**, since its end types are constant. -/
theorem regEndsMono_cstarLevel : (cstarLevel hF hE x' Q E).RegEndsMono := by
  intro r s _
  obtain ⟨b, hb⟩ := r.2
  obtain ⟨b', hb'⟩ := s.2
  have hb : σ' b = r.1 := hb
  have hb' : σ' b' = s.1 := hb'
  have h₁ := cstarLevel_closed_iff hF hE x' Q E b
  have h₂ := cstarLevel_closed_iff hF hE x' Q E b'
  rw [hb] at h₁
  rw [hb'] at h₂
  exact ⟨fun h h' => h (h₁.1.2 (h₂.1.1 h')), fun h h' => h (h₁.2.2 (h₂.2.1 h'))⟩

/-- **One level of the local brace** (closed families): the entrance path bundle of a level is the
restriction of the entrance path bundle of `F` to `Set.Iic x'`, over `α`. -/
def cstarLevelIsoOver :
    ((cstarLevel hF hE x' Q E).entrBundleGen
      (isEntrBundle_cstarLevel hF hE x' Q E)).IsoOver
      ((F.entrBundleGen hE).restrict x') Q.α :=
  have hS := isBundle_cshrink' hF hE x' E
  have hSE : (cshrink E).IsEntrBundle := isEntrBundle_of_isBundle hS.1 hS.2
  let c₁ := (cshrink E).pullIsoOverGen hSE Q.continuous_toStar Q.strat_toStar
    (isEntrBundle_cstarLevel hF hE x' Q E)
    (B₂ := PartOrd.of (FPos (restrStrat σ (starSet (F.fproj x'))))) OrderHom.id
    (Q.starIso hfinσ) (Q.starIso_eq_fmap hfinσ)
  let c₂ := ((cshrink E).entrBundleGen hSE).pullIsoOver OrderHom.id (OrderIso.refl _) fun _ => rfl
  let c₃ := (entrIso_cshrink hF.2 hE E hF.1 hF.hasSingularLimits hfinσ).isoOver
  (c₁.trans (c₂.trans c₃)).cast (by
    ext t
    change ((starFPosIso hfinσ (F.fproj x')) ((starFPosIso hfinσ (F.fproj x')).symm (Q.α t))).1 =
      (Q.α t).1
    rw [OrderIso.apply_symm_apply])

/-- The inclusion of a level of the closed shrunk-star tower into the total space of `F`. -/
def cstarLevelIncl (p : (cstarLevel hF hE x' Q E).total) : F.total :=
  cshrinkIncl E (pullbackMap p)

lemma cstarLevelIncl_val (p : (cstarLevel hF hE x' Q E).total) :
    (cstarLevelIncl hF hE x' Q E p).1 = (Q.ι p.1.1, p.1.2) := rfl

/-- **The fibres of a level are those of the shrunk star.** -/
lemma mem_cstarLevel_total {b : B'} {y : ℝ} :
    (b, y) ∈ (cstarLevel hF hE x' Q E).total ↔ y ∈ (cshrink E).supp (Q.toStar b) :=
  mem_supp_pullback

/-- **The inclusion of a level is an open embedding.**  Where the band is closed its bounds are
the ends of `F`, so the only conditions cutting out the level in the total space of `F` are the
strict inequalities of the open ends, and the open embedding `ι` on the base. -/
theorem isOpenEmbedding_cstarLevelIncl :
    IsOpenEmbedding (cstarLevelIncl hF hE x' Q E) := by
  have hι := Q.isOpenEmbedding
  have hemb : IsEmbedding (cstarLevelIncl hF hE x' Q E) := by
    refine IsEmbedding.of_comp (g := ((↑) : F.total → B × ℝ)) ?_ continuous_subtypeVal ?_
    · exact (((Q.continuous.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtypeVal).subtype_mk _
    · change IsEmbedding (fun p : (cstarLevel hF hE x' Q E).total => (Q.ι p.1.1, p.1.2))
      exact (hι.isEmbedding.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  -- the open conditions on `B' × ℝ`
  let G : Set (B' × ℝ) := {q | ¬ x'.1.2 = 1 → E.lo (Q.toStar q.1) < q.2} ∩
    {q | ¬ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 → q.2 < E.hi (Q.toStar q.1)}
  have hG : IsOpen G := by
    have hlo : Continuous fun q : B' × ℝ => E.lo (Q.toStar q.1) :=
      E.lo.continuous.comp (Q.continuous_toStar.comp continuous_fst)
    have hhi : Continuous fun q : B' × ℝ => E.hi (Q.toStar q.1) :=
      E.hi.continuous.comp (Q.continuous_toStar.comp continuous_fst)
    refine IsOpen.inter ?_ ?_
    · by_cases h : x'.1.2 = 1
      · simp only [h, not_true_eq_false, false_imp_iff, ofPred_true, isOpen_univ]
      · simp only [h, not_false_eq_true, true_imp_iff]
        exact isOpen_lt hlo continuous_snd
    · by_cases h : x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
      · simp only [h, not_true_eq_false, false_imp_iff, ofPred_true, isOpen_univ]
      · simp only [h, not_false_eq_true, true_imp_iff]
        exact isOpen_lt continuous_snd hhi
  let O : Set (B × ℝ) := Prod.map Q.ι id '' G
  have hO : IsOpen O := (hι.prodMap IsOpenEmbedding.id).isOpenMap _ hG
  -- membership in a level
  have hmem : ∀ (b' : B') (y : ℝ), (Q.ι b', y) ∈ F.total → (b', y) ∈ G →
      (b', y) ∈ (cstarLevel hF hE x' Q E).total := by
    intro b' y hy hyG
    rw [mem_cstarLevel_total]
    have hc := cstarLevel_closed_iff hF hE x' Q E b'
    have hl : (cstarBand hF.2 hE x').LoClosed (σ (Q.ι b')) ↔ x'.1.2 = 1 := by rw [Q.strat]; exact hc.1
    have hh : (cstarBand hF.2 hE x').HiClosed (σ (Q.ι b')) ↔ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 := by
      rw [Q.strat]; exact hc.2
    refine ⟨?_, ?_⟩
    · by_cases h : x'.1.2 = 1
      · have hcl := hl.2 h
        rcases E.lo_spec (Q.toStar b') with ⟨-, he⟩ | ⟨hn, -⟩
        · have e : E.lo (Q.toStar b') = F.lo (Q.ι b') :=
            he.trans (bandLo_eq_lo_of_loClosed (cstarBand hF.2 hE x') hcl)
          change E.lo (Q.toStar b') < y ∨ ((cstarBand hF.2 hE x').LoClosed (σ (Q.ι b')) ∧ y = E.lo (Q.toStar b'))
          rw [e]
          rcases hy.1 with h' | ⟨-, h'⟩
          · exact .inl h'
          · exact .inr ⟨hcl, h'⟩
        · exact absurd hcl hn
      · exact .inl (hyG.1 h)
    · by_cases h : x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
      · have hcl := hh.2 h
        rcases E.hi_spec (Q.toStar b') with ⟨-, he⟩ | ⟨hn, -⟩
        · have e : E.hi (Q.toStar b') = F.hi (Q.ι b') :=
            he.trans (bandHi_eq_hi_of_hiClosed (cstarBand hF.2 hE x') hcl)
          change y < E.hi (Q.toStar b') ∨ ((cstarBand hF.2 hE x').HiClosed (σ (Q.ι b')) ∧ y = E.hi (Q.toStar b'))
          rw [e]
          rcases hy.2 with h' | ⟨-, h'⟩
          · exact .inl h'
          · exact .inr ⟨hcl, h'⟩
        · exact absurd hcl hn
      · exact .inl (hyG.2 h)
  have hrange : range (cstarLevelIncl hF hE x' Q E) = Subtype.val ⁻¹' O := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨p.1, ⟨?_, ?_⟩, rfl⟩
      · intro h
        have hp := (mem_cstarLevel_total hF hE x' Q E).1 p.2
        have hc := cstarLevel_closed_iff hF hE x' Q E p.1.1
        exact hp.1.resolve_right fun h' => h (hc.1.1 (by
          have h'' : (cstarBand hF.2 hE x').LoClosed (σ (Q.ι p.1.1)) := h'.1
          change (cstarBand hF.2 hE x').LoClosed (Q.ψ (σ' p.1.1))
          rwa [← Q.strat]))
      · intro h
        have hp := (mem_cstarLevel_total hF hE x' Q E).1 p.2
        have hc := cstarLevel_closed_iff hF hE x' Q E p.1.1
        exact hp.2.resolve_right fun h' => h (hc.2.1 (by
          have h'' : (cstarBand hF.2 hE x').HiClosed (σ (Q.ι p.1.1)) := h'.1
          change (cstarBand hF.2 hE x').HiClosed (Q.ψ (σ' p.1.1))
          rwa [← Q.strat]))
    · rintro ⟨⟨b', y⟩, hyG, hq⟩
      have hq' : q.1 = (Q.ι b', y) := hq.symm
      have hy : (Q.ι b', y) ∈ F.total := hq' ▸ q.2
      exact ⟨⟨(b', y), hmem b' y hy hyG⟩, Subtype.ext hq'.symm⟩
  exact ⟨hemb, hrange ▸ hO.preimage continuous_subtypeVal⟩

/-- The label map of the inclusion of a level: heights shift by `2 a`. -/
def cstarLevelLab (t : S' × ℕ) : S × ℕ :=
  (Q.ψ t.1, t.2 + 2 * (cstarBand hF.2 hE x').a (Q.ψ t.1))

lemma strat_cstarLevelIncl (p : (cstarLevel hF hE x' Q E).total) :
    F.tot (cstarLevelIncl hF hE x' Q E p) =
      cstarLevelLab hF hE x' Q ((cstarLevel hF hE x' Q E).tot p) := by
  have h := tot_pullbackMap (F := cshrink E) (hG := Q.continuous_toStar) (hσ := Q.strat_toStar) p
  rw [cstarLevelIncl, tot_cshrinkIncl, h]
  rfl

/-- **The inclusion of a level is a star base over `x'`.** -/
def cstarLevelBase : StarBase F.tot x' (cstarLevel hF hE x' Q E).tot where
  ι := cstarLevelIncl hF hE x' Q E
  isOpenEmbedding := isOpenEmbedding_cstarLevelIncl hF hE x' Q E
  ψ := cstarLevelLab hF hE x' Q
  strat := strat_cstarLevelIncl hF hE x' Q E
  α := (cstarLevelIsoOver hF hE hfinσ x' Q E).toOrderIso
  α_val t := by
    simp only [cstarLevelIsoOver]
    rfl

@[simp] lemma cstarLevelBase_α :
    (cstarLevelBase hF hE hfinσ x' Q E).α =
      (cstarLevelIsoOver hF hE hfinσ x' Q E).toOrderIso := rfl

variable (hE₀ : p₀.1.2 ∈ (cshrink E).supp (Q.toStar b₀))

/-- The point `p₀` in the level. -/
def cstarLevelPt : (cstarLevel hF hE x' Q E).total :=
  ⟨(b₀, p₀.1.2), (mem_cstarLevel_total hF hE x' Q E).2 hE₀⟩

include hb₀ in
lemma cstarLevelIncl_pt :
    cstarLevelIncl hF hE x' Q E (cstarLevelPt hF hE x' Q b₀ p₀ E hE₀) = p₀ :=
  Subtype.ext (Prod.ext hb₀ rfl)

end MeshFamily

/-! ### The closed shrunk-star tower -/

namespace MeshTower

open MeshFamily

/-- **Choices of shrinking data along a tower**, around the projections of a top point `z`: at
every level, shrinking data of the open star of the cell of the projection of `z` (`CShrinkAt`). -/
def CShrinkChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.IsClosedTower → T.HasEntrBundles →
    T.TopSp → Type u
  | 0, _, _, _, _, _, _, _, _, _ => PUnit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, z =>
    CShrinkAt hF hE (FPos.of F.tot (T.baseMap z)) (T.baseMap z) le_rfl × CShrinkChoice T hTC hTE z

/-- **The default choice of shrinking data** (by `nonempty_cshrinkAt`, on metrizable bases). -/
def cdefaultChoice : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (range σ).Finite → (z : T.TopSp) →
    CShrinkChoice T hTC hT z
  | 0, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z =>
    (Classical.choice (nonempty_cshrinkAt hF hE hfin _ _ le_rfl),
      cdefaultChoice T hTC hTE (F.finite_range_tot hfin) z)

/-- **The closed shrunk-star tower through a top point `z`**: at every level the shrunk open star of
the cell of the projection of `z`, around that projection, pulled back along the inclusion of the
levels below (`cstarLevel`).  It lives over the source of a star base `Q` of the cell of the base
point of `z`. -/
def cstarTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (range σ).Finite → (z : T.TopSp) →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    Q.ι b₀ = T.baseMap z → CShrinkChoice T hTC hT z → MeshTower n σ'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    ⟨cstarLevel hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1,
      cstarTower T hTC hTE (F.finite_range_tot hfin) z
        (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
        (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
        (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2⟩

/-- **The closed shrunk-star tower is a bundle tower with singular limits, entrance path truss
bundles and monotone open ends.** -/
theorem isBundleTower_cstarTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    (cstarTower T hTC hT hfin z Q b₀ h₀ C).IsBundleTower ∧
      (cstarTower T hTC hT hfin z Q b₀ h₀ C).HasSingularLimits ∧
      (cstarTower T hTC hT hfin z Q b₀ h₀ C).HasEntrBundles ∧
      (cstarTower T hTC hT hfin z Q b₀ h₀ C).RegEndsMono
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial, trivial, trivial⟩
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    have h := isBundle_cstarLevel hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
    have ih := isBundleTower_cstarTower T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2
    ⟨⟨h.1, ih.1⟩, ⟨h.2, ih.2.1⟩, ⟨isEntrBundle_of_isBundle h.1 h.2, ih.2.2.1⟩,
      ⟨fun _ => regEndsMono_cstarLevel hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1, ih.2.2.2⟩⟩

/-- **`ETrsGen` of the closed shrunk-star tower is the local brace** (MD arXiv:2208.13758, Lemma 2.3.1,
Obs. 2.3.2): the entrance path truss tower of the shrunk-star tower through `z` is isomorphic to
the local brace of `ETrsGen T` at the cell of `z`, over the isomorphism `α` of the star base. -/
def cstarTowerIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) → (hN : (cstarTower T hTC hT hfin z Q b₀ h₀ C).HasEntrBundles) →
    Truss.Tower.Iso (ETrsGen (cstarTower T hTC hT hfin z Q b₀ h₀ C) hN) (braceAt T hT z) Q.α
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, hN =>
    ⟨cstarLevelIsoOver hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1,
      cstarTowerIso T hTC hTE (F.finite_range_tot hfin) z
        (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
        (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
        (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 hN.2⟩

/-- **The top star base** of the shrunk-star tower: the inclusion of its top total space into the
top total space of `T`, an open embedding over a label map, inducing `FPos ≃o Iic (cell of z)`. -/
def cstarTopBase : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    StarBase T.topStrat (FPos.of T.topStrat z) (cstarTower T hTC hT hfin z Q b₀ h₀ C).topStrat
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Q, _, _, _ => Q
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    cstarTopBase T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- The point of the shrunk-star tower over `z`. -/
def cstarPt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) → (cstarTower T hTC hT hfin z Q b₀ h₀ C).TopSp
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b₀, _, _ => b₀
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    cstarPt T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- **The shrunk-star tower passes through `z`**: the top inclusion carries its point to `z`. -/
theorem cstarTopBase_cstarPt : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    (cstarTopBase T hTC hT hfin z Q b₀ h₀ C).ι (cstarPt T hTC hT hfin z Q b₀ h₀ C) = z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₀, _ => h₀
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C =>
    cstarTopBase_cstarPt T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2

/-- **The stages of the shrunk-star tower lie in those of `T`**, along `ι` on the base and the
identity on the fibre coordinates. -/
theorem mem_cstarTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    ∀ (k : ℕ) (b : B') (v : Fin k → ℝ), (cstarTower T hTC hT hfin z Q b₀ h₀ C).Mem k (b, v) →
      T.Mem k (Q.ι b, v)
  | _, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _, _, _, 0, _, _, _ => T.mem_zero _
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _, h => h.elim
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, k + 1, b, v, ⟨hv, h⟩ =>
    ⟨(cstarLevelIncl hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
      ⟨(b, v 0), hv⟩).2, mem_cstarTower T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 k _ _ h⟩

/-- **Strata of the stages of the shrunk-star tower lie in strata of `T`.** -/
theorem rel_cstarTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    ∀ (k : ℕ) (b b' : B') (v v' : Fin k → ℝ),
      (cstarTower T hTC hT hfin z Q b₀ h₀ C).Rel k (b, v) (b', v') → T.Rel k (Q.ι b, v) (Q.ι b', v')
  | _, _, _, _, _, σ, _, T, _, _, _, _, _, _, _, _, _, Q, _, _, _, 0, b, b', _, _, h => by
    rw [rel_zero] at h ⊢
    change σ (Q.ι b) = σ (Q.ι b')
    rw [Q.strat, Q.strat, h]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _, _, _, h => h.elim
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, k + 1, b, b', v, v', ⟨hv, hv', h⟩ =>
    ⟨(cstarLevelIncl hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
      ⟨(b, v 0), hv⟩).2,
      (cstarLevelIncl hF hE (FPos.of F.tot (T.baseMap z)) Q C.1.1
        ⟨(b', v' 0), hv'⟩).2, rel_cstarTower T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 k _ _ _ _ h⟩

/-- **The top inclusion is the identity in flattened coordinates** (and `ι` on the base). -/
theorem topFlat_cstarTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) →
    ∀ w, (T.topFlat ((cstarTopBase T hTC hT hfin z Q b₀ h₀ C).ι w)).1 =
      (Q.ι ((cstarTower T hTC hT hfin z Q b₀ h₀ C).topFlat w).1.1,
        ((cstarTower T hTC hT hfin z Q b₀ h₀ C).topFlat w).1.2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => rfl
  | n + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C => fun w => by
    have ih := topFlat_cstarTop T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2 w
    change (consHomeo F T n (T.topFlat ((cstarTopBase T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2).ι w))).1 = (Q.ι (consHomeo _ _ _ (topFlat _ w)).1.1,
      (consHomeo _ _ _ (topFlat _ w)).1.2)
    rw [consHomeo_val, consHomeo_val, ih]
    rfl

/-- **The top isomorphism of `ETrsGen (cstarTower …) ≅ braceAt T z` is the top star base.** -/
theorem braceTopIso_cstarTowerIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    [TopologicalSpace.MetrizableSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hTC : T.IsClosedTower) → (hT : T.HasEntrBundles) → (hfin : (range σ).Finite) →
    (z : T.TopSp) → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    [Fact (IsEntrAntisymm σ')] → (Q : StarBase σ (FPos.of σ (T.baseMap z)) σ') → (b₀ : B') →
    (h₀ : Q.ι b₀ = T.baseMap z) → (C : CShrinkChoice T hTC hT z) → (hN : (cstarTower T hTC hT hfin z Q b₀ h₀ C).HasEntrBundles) →
    ∀ e, braceTopIso T hT z ((cstarTowerIso T hTC hT hfin z Q b₀ h₀ C hN).topIso e) =
      (cstarTopBase T hTC hT hfin z Q b₀ h₀ C).α (topIso _ hN e)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hTC⟩, ⟨hE, hTE⟩, hfin, z, _, _, _, _, _,
      Q, b₀, h₀, C, hN => fun e =>
    braceTopIso_cstarTowerIso T hTC hTE (F.finite_range_tot hfin) z
      (cstarLevelBase hF hE hfin (FPos.of F.tot (T.baseMap z)) Q C.1.1)
      (cstarLevelPt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1))
      (cstarLevelIncl_pt hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) h₀ C.1.1 (cshrinkAt_spec hF hE (FPos.of F.tot (T.baseMap z)) Q b₀ (T.baseMap z) le_rfl h₀ C.1)) C.2
      hN.2 e

end MeshTower

end FCT.Mesh
