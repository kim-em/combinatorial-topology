module

public import FCT.ManifoldDiagram.FramedLocal
public import FCT.ManifoldDiagram.CubeProduct
public import FCT.Realization.PullbackGen
public import FCT.Realization.BundleIsoMixed
public import FCT.Realization.EquivalenceOpen
public import FCT.Realization.ConservativityOpenTower

/-!
# The product mesh `𝕀 × M` (MD arXiv:2208.13758, Lemma 2.3.1(1))

MD Lemma 2.3.1(1) says that the normalized truss of `𝕀ᵏ × f` is `O𝕋ᵏ × NFTrs f`.  The
combinatorial side (the `k`-fold shift of a normal form is a normal form) is
FCT/ManifoldDiagram/CubeProduct.lean.  This file builds the mesh side, one cube factor at a time.

* `MeshFamily.unitFam σ`: the family of open intervals `(-1, 1)` without cuts.  It is an open
  1-mesh bundle (`isOpenBundle_unitFam`).
* Inductive pullbacks of towers (`MeshTower.pull`, DD arXiv:2112.14700 Constr 4.65):
  `mem_pull` (stage membership), `rel_pull` (strata map to strata), `isOpenTower_pull`, and
  the projection of top total spaces `pullTop` with `topStrat_pullTop` and `topFlat_pullTop`.
* `Bundle.pullIsoOver`, `Tower.pullIso`: pulling back along an isomorphism of bases changes a
  tower only up to isomorphism.  **`MeshTower.pullTop_topIso_etrsPullIsoGenAux`**: the
  isomorphism `ETrs (T.pull G) ≅ G^* ETrs T` acts on top cells by the induced map of labels.
* `NMesh.cubeCons M`: the product `𝕀 × M`, with the unit family underneath and `M` pulled back
  along the projection to the point.  `NMesh.cubeSupp Z` and `NMesh.cubeStrat f`: the stages
  `𝕀 × Z` and the stratification `f ∘ pr₂`.  **`NMesh.cubeFPosIso`**: the entrance path poset
  of `f ∘ pr₂` is that of `f`.
* **`NMesh.etrsCubeConsIso`**: `ETrs (𝕀 × M) ≅ ETrs M` with the unit bundle underneath.
* **`NMesh.IsNormalizedOf.cubeCons`**: if `N` is a normalized stratified truss of `f` refined by
  an open mesh, then `N` with the unit bundle underneath (`O𝕋¹ × N`, MD Defn. 2.2.7,
  Term. 2.2.8), relabelled along `cubeFPosIso`, is a normalized stratified truss of `𝕀 × f`.
  Iterating gives `O𝕋ᵏ × N`, the `k`-fold shift (`LSTower.shift_succ`).
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Truss

universe u u' v

namespace FCT.Mesh

/-! ### The unit family -/

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*}

/-- **The unit family**: the open interval `(-1, 1)` without cuts over every point. -/
def unitFam (σ : B → S) : MeshFamily σ where
  lo _ := -1
  hi _ := 1
  loClosed _ := False
  hiClosed _ := False
  ncut _ := 0
  cut _ _ _ := 0
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt _ _ _ _ hj := absurd hj (Nat.not_lt_zero _)
  cut_mem _ _ hi := absurd hi (Nat.not_lt_zero _)
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ h := absurd h (Nat.not_lt_zero _)

variable {σ : B → S}

lemma mem_supp_unitFam {b : B} {y : ℝ} : y ∈ (unitFam σ).supp b ↔ y ∈ Ioo (-1 : ℝ) 1 := by
  simp [supp, unitFam]

lemma height_unitFam (b : B) (y : ℝ) : (unitFam σ).height b y = 0 := by
  have h : (unitFam σ).cutSet b = ∅ := by simp [cutSet, unitFam]
  have h' : (unitFam σ).below b y = 0 := by
    simp only [below, unitFam, Finset.range_zero]
    rfl
  simp [height, h, h']

lemma tot_unitFam (p : (unitFam σ).total) : (unitFam σ).tot p = (σ p.1.1, 0) := by
  simp [tot, height_unitFam]

/-- **The unit family is an open 1-mesh bundle.** -/
theorem isOpenBundle_unitFam : (unitFam σ).IsOpenBundle :=
  ⟨⟨continuous_const, continuous_const, fun _ _ _ _ _ hs => by
    obtain ⟨i, hi, -⟩ := hs
    exact absurd hi (Nat.not_lt_zero _)⟩, fun _ => ⟨id, id⟩⟩

end MeshFamily

/-! ### Inductive pullbacks of towers -/

namespace MeshTower

/-- **Stage membership in an inductive pullback**: `(b', v)` lies in the `k`-th stage of the
pullback iff `(G b', v)` lies in the `k`-th stage of the tower. -/
theorem mem_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (k : ℕ) → (x : B' × (Fin k → ℝ)) →
    ((T.pull hG hσ).Mem k x ↔ T.Mem k (G x.1, x.2))
  | _, _, _, _, _, _, _, _, _, T, _, _, _, _, 0, x => by
    simp only [mem_zero]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _ => Iff.rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, G, hG, g, hσ, k + 1, x => by
    change (∃ h : (x.1, x.2 0) ∈ (F.pullback hG hσ).total,
        (T.pull (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
          (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))).Mem k
          (⟨(x.1, x.2 0), h⟩, Fin.tail x.2)) ↔
      ∃ h : (G x.1, x.2 0) ∈ F.total, T.Mem k (⟨(G x.1, x.2 0), h⟩, Fin.tail x.2)
    constructor
    · rintro ⟨h, hm⟩
      exact ⟨(MeshFamily.mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).1
        (show x.2 0 ∈ (F.pullback hG hσ).supp x.1 from h), (mem_pull T _ _ k _).1 hm⟩
    · rintro ⟨h, hm⟩
      exact ⟨(MeshFamily.mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).2
        (show x.2 0 ∈ F.supp (G x.1) from h), (mem_pull T _ _ k _).2 hm⟩

/-- **Strata of an inductive pullback map to strata.** -/
theorem rel_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (k : ℕ) → (x y : B' × (Fin k → ℝ)) →
    (T.pull hG hσ).Rel k x y → T.Rel k (G x.1, x.2) (G y.1, y.2)
  | _, _, _, _, σ, _, _, _, _, T, G, hG, g, hσ, 0, x, y => fun h => by
    rw [rel_zero] at h ⊢
    change σ (G x.1) = σ (G y.1)
    rw [hσ, hσ, h]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _ => fun h => h.elim
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, G, hG, g, hσ, k + 1, x, y => fun ⟨hx, hy, h⟩ =>
    ⟨(MeshFamily.mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).1
        (show x.2 0 ∈ (F.pullback hG hσ).supp x.1 from hx),
      (MeshFamily.mem_supp_pullback (F := F) (hG := hG) (hσ := hσ)).1
        (show y.2 0 ∈ (F.pullback hG hσ).supp y.1 from hy),
      rel_pull T (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
        (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ)) k _ _ h⟩

/-- **Inductive pullbacks of open towers with singular limits are open.** -/
theorem isOpenTower_pull : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → T.IsOpenTower → T.HasSingularLimits → {G : B' → B} →
    (hG : Continuous G) → {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) →
    (T.pull hG hσ).IsOpenTower
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, ⟨hL, hLT⟩, G, hG, g, hσ =>
    ⟨⟨(MeshFamily.IsBundle.pullback F hG hσ hF.1 hL).1, fun b' => by
      have := hF.2 (G b')
      rw [hσ] at this
      exact this⟩,
      isOpenTower_pull T hT hLT (g := fun t : _ × ℕ ↦ (g t.1, t.2))
        MeshFamily.continuous_pullbackMap (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))⟩

/-- The projection of top total spaces of an inductive pullback. -/
def pullTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (T.pull hG hσ).TopSp → T.TopSp
  | 0, _, _, _, _, _, _, _, _, _, G, _, _, _ => G
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, _, hG, g, hσ =>
    pullTop T (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))

/-- The map of top labels of an inductive pullback. -/
def pullLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (T.pull hG hσ).TopLab → T.TopLab
  | 0, _, _, _, _, _, _, _, _, _, _, _, g, _ => g
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, _, hG, g, hσ =>
    pullLab T (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ))

/-- **The projection of top total spaces carries strata along the map of labels.** -/
theorem topStrat_pullTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (p : (T.pull hG hσ).TopSp) →
    T.topStrat (pullTop T hG hσ p) = pullLab T hG hσ ((T.pull hG hσ).topStrat p)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hσ, p => hσ p
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, _, hG, g, hσ, p =>
    topStrat_pullTop T (g := fun t : _ × ℕ ↦ (g t.1, t.2)) MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ)) p

/-- **Flattening commutes with the projection of an inductive pullback.** -/
theorem topFlat_pullTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u'} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → {G : B' → B} → (hG : Continuous G) → {g : S' → S} →
    (hσ : ∀ b', σ (G b') = g (σ' b')) → (p : (T.pull hG hσ).TopSp) →
    (T.topFlat (pullTop T hG hσ p)).1 =
      (G ((T.pull hG hσ).topFlat p).1.1, ((T.pull hG hσ).topFlat p).1.2)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Prod.ext rfl (Subsingleton.elim _ _)
  | n + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, G, hG, g, hσ, p => by
    have ih := topFlat_pullTop T (g := fun t : _ × ℕ ↦ (g t.1, t.2))
      MeshFamily.continuous_pullbackMap (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ)) p
    change (consHomeo F T n (T.topFlat (pullTop T _ _ p))).1 =
      (G (consHomeo (F.pullback hG hσ) _ n (topFlat _ p)).1.1,
        (consHomeo (F.pullback hG hσ) _ n (topFlat _ p)).1.2)
    rw [consHomeo_val, consHomeo_val, ih]
    rfl

end MeshTower

end FCT.Mesh

/-! ### Pulling back along isomorphisms of bases -/

namespace FCT.Truss

namespace Bundle

variable {B E B' : Type u} [PartialOrder B] [PartialOrder E] [PartialOrder B']

/-- **Pulling back along an isomorphism of bases**: the pullback of `p` along a map agreeing with
an isomorphism `β` is isomorphic to `p` over `β`. -/
def pullIsoOver (p : Bundle B E) (γ : B' →o B) (β : B' ≃o B) (h : ∀ x, γ x = β x) :
    (p.pullback γ).IsoOver p β where
  toOrderIso :=
    { toFun := fun z => z.1.2
      invFun := fun e => ⟨(β.symm (p.proj e), e), by rw [h, OrderIso.apply_symm_apply]⟩
      left_inv := fun z => Subtype.ext (Prod.ext (by
        apply β.injective
        rw [OrderIso.apply_symm_apply, ← h, z.2]) rfl)
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro z w
        change z.1.2 ≤ w.1.2 ↔ z.1.1 ≤ w.1.1 ∧ z.1.2 ≤ w.1.2
        refine ⟨fun hzw => ⟨?_, hzw⟩, fun hzw => hzw.2⟩
        rw [← β.le_iff_le, ← h, ← h, z.2, w.2]
        exact p.proj.monotone hzw }
  proj_apply z := by
    change p.proj z.1.2 = β z.1.1
    rw [← h, z.2]
  frame_iff {x} s t := by
    have hs : p.proj s.1.1.2 = γ x := s.1.2.symm.trans (congrArg γ s.2)
    have ht : p.proj t.1.1.2 = γ x := t.1.2.symm.trans (congrArg γ t.2)
    change (p.fibre (β x)).FLE ⟨s.1.1.2, _⟩ ⟨t.1.1.2, _⟩ ↔
      (p.fibre (γ x)).FLE ⟨s.1.1.2, hs⟩ ⟨t.1.1.2, ht⟩
    rw [fibre_fle_congr p (h x).symm _ _ (by rw [hs, h]) (by rw [ht, h])]
  dim_eq z := (dim_pullback p γ z).symm

end Bundle

namespace Tower

/-- **Pulling back a tower along an isomorphism of bases.** -/
def pullIso : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Tower n B) → (γ : B' →o B) →
    (β : B' ≃o B) → (∀ x, γ x = β x) → Tower.Iso (t.pull γ) t β
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, t⟩, γ, β, h =>
    ⟨p.pullIsoOver γ β h, pullIso (B' := PartOrd.of (Bundle.PullTotal p γ)) t (p.pullSnd γ)
      (p.pullIsoOver γ β h).toOrderIso fun _ => rfl⟩

theorem pullIso_topIso : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Tower n B) → (γ : B' →o B) →
    (β : B' ≃o B) → (h : ∀ x, γ x = β x) → ∀ e, (pullIso t γ β h).topIso e = pullTop γ t e
  | 0, _, _, _, _, _, h => fun e => (h e).symm
  | _ + 1, _, _, ⟨_, p, t⟩, γ, β, h => fun e =>
    pullIso_topIso (B' := PartOrd.of (Bundle.PullTotal p γ)) t (p.pullSnd γ)
      (p.pullIsoOver γ β h).toOrderIso (fun _ => rfl) e

theorem Iso.topIso_trans : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {t : Tower n B} →
    {t' : Tower n B'} → {t'' : Tower n B''} → {α : B ≃o B'} → {β : B' ≃o B''} →
    (I : Tower.Iso t t' α) → (J : Tower.Iso t' t'' β) →
    ∀ e, (I.trans J).topIso e = J.topIso (I.topIso e)
  | 0, _, _, _, _, _, _, _, _, _, _ => fun _ => rfl
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, I⟩, ⟨_, J⟩ => fun e =>
    Iso.topIso_trans I J e

end Tower

end FCT.Truss

namespace FCT.Mesh

/-! ### The top map of `ETrs` of a pullback -/

namespace MeshTower

/-- **`ETrs (T.pull G) ≅ G^* ETrs T` acts on top cells by the map of labels.** -/
theorem pullTop_topIso_etrsPullIsoGenAux : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    (T : MeshTower n σ) → (hΦ : T.HasEntrBundles) → {G : B' → B} → (hG : Continuous G) →
    {g : S' → S} → (hσ : ∀ b', σ (G b') = g (σ' b')) → (hΦ' : (T.pull hG hσ).HasEntrBundles) →
    {B₂ : PartOrd.{v}} → (γ : B₂ →o FPos σ) → (β : FPos σ' ≃o B₂) →
    (hγ : ∀ x, γ (β x) = MeshFamily.fmap hG hσ x) →
    ∀ e, (topIso T hΦ (Tower.pullTop γ (ETrsGen T hΦ)
      ((etrsPullIsoGenAux T hΦ hG hσ hΦ' γ β hγ).topIso e))).1 =
        pullLab T hG hσ (topIso (T.pull hG hσ) hΦ' e).1
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, γ, β, hγ => fun e => by
    exact congrArg Subtype.val (hγ e)
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, hG, g, hσ, ⟨hF', hT'⟩, _, γ, β,
      hγ => fun e =>
    pullTop_topIso_etrsPullIsoGenAux T hT (g := fun t : _ × ℕ ↦ (g t.1, t.2))
      MeshFamily.continuous_pullbackMap
      (MeshFamily.tot_pullbackMap (F := F) (hG := hG) (hσ := hσ)) hT'
      (B₂ := PartOrd.of (Bundle.PullTotal (F.entrBundleGen hF) γ))
      ((F.entrBundleGen hF).pullSnd γ) (F.pullIsoOverGen hF hG hσ hF' γ β hγ).toOrderIso
      (fun _ ↦ Subtype.ext rfl) e

end MeshTower

/-! ### Open towers and fibrewise open snoc towers -/

end FCT.Mesh

namespace FCT.Truss

lemma STower.IsFibOpen.cons {B E : PartOrd.{u}} {p : Bundle B E} (hp : ∀ x, (p.fibre x).IsOpen) :
    {n : ℕ} → {F : PartOrd.{u}} → {T : STower E n F} → T.IsFibOpen → (STower.cons p T).IsFibOpen
  | _, _, .base, _ => ⟨trivial, hp⟩
  | _, _, .snoc _ _, hT => ⟨IsFibOpen.cons hp hT.1, hT.2⟩

/-- **Open towers are fibrewise open snoc towers.** -/
theorem Tower.isFibOpen_toSnoc : {n : ℕ} → {B : PartOrd.{0}} → (t : Tower n B) → t.IsOpen →
    t.toSnoc.IsFibOpen
  | 0, _, _, _ => trivial
  | _ + 1, _, ⟨_, _, t⟩, ⟨hp, ht⟩ => STower.IsFibOpen.cons hp (Tower.isFibOpen_toSnoc t ht)

end FCT.Truss

namespace FCT.Mesh

open MeshTower

namespace NMesh

variable {n : ℕ}

/-! ### The product `𝕀 × M` -/

/-- The projection of the unit family to the point. -/
def cubeProj : (MeshFamily.unitFam pointStrat.{0, 0}).total → PUnit.{1} := fun _ => PUnit.unit

lemma continuous_cubeProj : Continuous cubeProj := continuous_const

/-- The map of strata of the projection of the unit family to the point. -/
def cubeG : PUnit.{1} × ℕ → PUnit.{1} := fun _ => PUnit.unit

lemma cubeProj_strat (b : (MeshFamily.unitFam pointStrat.{0, 0}).total) :
    pointStrat.{0, 0} (cubeProj b) = cubeG ((MeshFamily.unitFam pointStrat.{0, 0}).tot b) := rfl

/-- **The product `𝕀 × M`** of the open interval with an `n`-mesh: the unit family underneath, and
`M` pulled back along the projection to the point. -/
def cubeCons (M : NMesh n) : NMesh (n + 1) :=
  ⟨MeshFamily.unitFam pointStrat.{0, 0}, M.pull (g := cubeG) continuous_cubeProj cubeProj_strat⟩

theorem isOpenTower_cubeCons {M : NMesh n} (hM : M.IsOpenTower) : (cubeCons M).IsOpenTower :=
  ⟨MeshFamily.isOpenBundle_unitFam,
    isOpenTower_pull M hM (hasSingularLimits_of_isOpenTower M hM) _ _⟩

theorem mem_cubeCons_succ (M : NMesh n) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    (cubeCons M).Mem (k + 1) (PUnit.unit, v) ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ M.Mem k (PUnit.unit, Fin.tail v) := by
  change (∃ h : (PUnit.unit, v 0) ∈ (MeshFamily.unitFam pointStrat.{0, 0}).total,
      (M.pull (g := cubeG) continuous_cubeProj cubeProj_strat).Mem k (⟨(PUnit.unit, v 0), h⟩, Fin.tail v)) ↔ _
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨MeshFamily.mem_supp_unitFam.1 h, (mem_pull M _ _ k _).1 hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨MeshFamily.mem_supp_unitFam.2 h, (mem_pull M _ _ k _).2 hm⟩

/-! ### The stages `𝕀 × Z` and the stratification `f ∘ pr₂` -/

/-- **The stages of `𝕀 × Z`.** -/
def cubeSupp (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : ∀ k : Fin (n + 2), Set (Fin k → ℝ) :=
  Fin.cases (motive := fun k : Fin (n + 2) => Set (Fin k → ℝ)) univ
    fun j => ({v : Fin (j + 1) → ℝ | v 0 ∈ Ioo (-1 : ℝ) 1 ∧ Fin.tail v ∈ Z j} :
      Set (Fin (j + 1) → ℝ))

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

lemma mem_cubeSupp_succ (j : Fin (n + 1)) (v : Fin (j + 1) → ℝ) :
    v ∈ cubeSupp Z j.succ ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ Fin.tail v ∈ Z j := Iff.rfl

lemma mem_cubeSupp_last (v : Fin (n + 1) → ℝ) :
    v ∈ cubeSupp Z (Fin.last (n + 1)) ↔ v 0 ∈ Ioo (-1 : ℝ) 1 ∧ Fin.tail v ∈ Z (Fin.last n) :=
  Iff.rfl

/-- The second projection `𝕀 × Z → Z` at the top. -/
def cubeTail (v : cubeSupp Z (Fin.last (n + 1))) : Z (Fin.last n) :=
  ⟨Fin.tail v.1, ((mem_cubeSupp_last v.1).1 v.2).2⟩

/-- The section `Z → 𝕀 × Z`, `z ↦ (0, z)`, at the top. -/
def cubeSec (z : Z (Fin.last n)) : cubeSupp Z (Fin.last (n + 1)) :=
  ⟨Fin.cons 0 z.1, (mem_cubeSupp_last _).2 ⟨by norm_num, by rw [Fin.tail_cons]; exact z.2⟩⟩

lemma cubeTail_cubeSec (z : Z (Fin.last n)) : cubeTail (cubeSec z) = z :=
  Subtype.ext (Fin.tail_cons (α := fun _ : Fin (n + 1) => ℝ) (0 : ℝ) z.1)

lemma continuous_cubeTail : Continuous (cubeTail (Z := Z)) :=
  (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal).subtype_mk _

lemma continuous_cubeSec : Continuous (cubeSec (Z := Z)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_const
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_subtypeVal

variable {I : Type*}

/-- **The stratification `f ∘ pr₂` of `𝕀 × Z`.** -/
def cubeStrat (f : Z (Fin.last n) → I) (v : cubeSupp Z (Fin.last (n + 1))) : I := f (cubeTail v)

variable {f : Z (Fin.last n) → I}

lemma entr_cubeStrat_iff {r s : I} : Entr (cubeStrat f) r s ↔ Entr f r s :=
  ⟨fun h => Entr.map (ψ := id) (τ' := f) continuous_cubeTail (fun _ => rfl) h,
    fun h => Entr.map (ψ := id) (τ' := cubeStrat f) continuous_cubeSec
      (fun z => by simp only [cubeStrat, cubeTail_cubeSec, id]) h⟩

lemma isEntrAntisymm_cubeStrat (hf : IsEntrAntisymm f) : IsEntrAntisymm (cubeStrat f) :=
  fun _ _ h h' => hf (entr_cubeStrat_iff.1 h) (entr_cubeStrat_iff.1 h')

instance [h : Fact (IsEntrAntisymm f)] : Fact (IsEntrAntisymm (cubeStrat f)) :=
  ⟨isEntrAntisymm_cubeStrat h.out⟩

variable [Fact (IsEntrAntisymm f)]

/-- **The entrance path poset of `f ∘ pr₂` is that of `f`.** -/
def cubeFPosIso : FPos (cubeStrat f) ≃o FPos f where
  toFun t := ⟨t.1, by
    obtain ⟨v, hv⟩ := t.2
    exact ⟨cubeTail v, hv⟩⟩
  invFun t := ⟨t.1, by
    obtain ⟨z, hz⟩ := t.2
    exact ⟨cubeSec z, by
      change f (cubeTail (cubeSec z)) = t.1
      rw [cubeTail_cubeSec]; exact hz⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := @fun _ _ => entr_cubeStrat_iff.symm

@[simp] lemma cubeFPosIso_val (t : FPos (cubeStrat f)) : (cubeFPosIso t).1 = t.1 := rfl

@[simp] lemma cubeFPosIso_symm_val (t : FPos f) : (cubeFPosIso.symm t).1 = t.1 := rfl

/-! ### Refinement -/

omit [Fact (IsEntrAntisymm f)] in
/-- **`𝕀 × M` refines `𝕀 × f`** if `M` refines `f`. -/
theorem refines_cubeCons {M : NMesh n} (hR : M.Refines Z f) :
    (cubeCons M).Refines (cubeSupp Z) (cubeStrat f) where
  supp k := by
    cases k using Fin.cases with
    | zero => intro v; exact ⟨fun _ => mem_univ _, fun _ => (cubeCons M).mem_zero _⟩
    | succ j =>
      intro v
      exact (mem_cubeCons_succ M j v).trans (and_congr Iff.rfl (hR.supp j _))
  le x y hxy := by
    rcases hxy with rfl | ⟨hx, hy, h⟩
    · rfl
    have h' := rel_pull M (g := cubeG) continuous_cubeProj cubeProj_strat n _ _ h
    exact hR.le (x := cubeTail x) (y := cubeTail y) (Or.inr h')

/-! ### The entrance path truss of `𝕀 × M` -/

lemma fpos_unitFam_val (e : FPos (MeshFamily.unitFam pointStrat.{0, 0}).tot) :
    e.1 = (PUnit.unit, 0) := by
  rw [← FPos.strat_rep e, MeshFamily.tot_unitFam]

lemma fpos_unitFam_subsingleton (x y : FPos (MeshFamily.unitFam pointStrat.{0, 0}).tot) :
    x = y :=
  Subtype.ext ((fpos_unitFam_val x).trans (fpos_unitFam_val y).symm)

/-- The point of the unit family over the point at height `0`. -/
def unitPt : (MeshFamily.unitFam pointStrat.{0, 0}).total :=
  ⟨(PUnit.unit, 0), MeshFamily.mem_supp_unitFam.2 ⟨by norm_num, by norm_num⟩⟩

/-- The entrance path poset of the unit family over the point is a point. -/
def unitFPosIso : FPos (MeshFamily.unitFam pointStrat.{0, 0}).tot ≃o FPos pointStrat.{0, 0} where
  toFun _ := FPos.of pointStrat.{0, 0} PUnit.unit
  invFun _ := FPos.of _ unitPt
  left_inv _ := fpos_unitFam_subsingleton _ _
  right_inv _ := MeshFamily.fpos_pointStrat_subsingleton _ _
  map_rel_iff' {a b} := by
    obtain rfl : a = b := fpos_unitFam_subsingleton _ _
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- **The entrance path bundle of the unit family is the unit bundle.** -/
def unitIsoOver (h : (MeshFamily.unitFam pointStrat.{0, 0}).IsEntrBundle) :
    ((MeshFamily.unitFam pointStrat.{0, 0}).entrBundleGen h).IsoOver
      (Bundle.unit (PartOrd.of (FPos pointStrat.{0, 0}))) (OrderIso.refl _) where
  toOrderIso := unitFPosIso
  proj_apply _ := MeshFamily.fpos_pointStrat_subsingleton _ _
  frame_iff s t := by
    obtain rfl : s = t := Subtype.ext (fpos_unitFam_subsingleton _ _)
    exact ⟨fun _ => OneTrussStr.fLE_refl _ _, fun _ => Bundle.unitFibre_fLE _ _ _ _⟩
  dim_eq e := by
    change (1 : Fin 2) = if e.1.2 % 2 = 0 then 1 else 0
    rw [fpos_unitFam_val e]
    rfl

/-- **`ETrs (𝕀 × M) ≅ ETrs M` with the unit bundle underneath** (MD Lemma 2.3.1(1), mesh side;
DD arXiv:2112.14700 Rmk 4.79 for the pullback). -/
def etrsCubeConsIso (M : NMesh n) (hM : M.HasEntrBundles) (hM' : (cubeCons M).HasEntrBundles) :
    Tower.Iso (ETrsGen (cubeCons M) hM')
      (⟨PartOrd.of (FPos pointStrat.{0, 0}), Bundle.unit _, ETrsGen M hM⟩ :
        Truss.Tower (n + 1) (PartOrd.of (FPos pointStrat.{0, 0})))
      (OrderIso.refl _) :=
  ⟨unitIsoOver hM'.1,
    (((etrsPullIsoGenAux M hM continuous_cubeProj cubeProj_strat hM'.2
      (B₂ := PartOrd.of (FPos pointStrat.{0, 0})) OrderHom.id unitFPosIso
      fun _ => MeshFamily.fpos_pointStrat_subsingleton _ _).trans
      (Tower.pullIso (ETrsGen M hM) OrderHom.id (OrderIso.refl _) fun _ => rfl)).cast
      (DFunLike.ext _ _ fun _ => rfl))⟩

/-- **`ETrs (𝕀 × M) ≅ ETrs M` acts on top cells by the projection of labels.** -/
theorem etrsCubeConsIso_topIso (M : NMesh n) (hM : M.HasEntrBundles)
    (hM' : (cubeCons M).HasEntrBundles) (e : (ETrsGen (cubeCons M) hM').top) :
    (topIso M hM ((etrsCubeConsIso M hM hM').topIso e)).1 =
      pullLab M continuous_cubeProj cubeProj_strat (topIso (cubeCons M) hM' e).1 := by
  change (topIso M hM ((((etrsPullIsoGenAux M hM continuous_cubeProj cubeProj_strat hM'.2
      (B₂ := PartOrd.of (FPos pointStrat.{0, 0})) OrderHom.id unitFPosIso
      fun _ => MeshFamily.fpos_pointStrat_subsingleton _ _).trans
      (Tower.pullIso (ETrsGen M hM) OrderHom.id (OrderIso.refl _) fun _ => rfl)).cast
      (DFunLike.ext _ _ fun _ => rfl)).topIso e)).1 = _
  erw [Tower.Iso.topIso_cast, Tower.Iso.topIso_trans, Tower.pullIso_topIso]
  exact pullTop_topIso_etrsPullIsoGenAux M hM _ _ hM'.2 _ _ _ e

/-! ### The stratified entrance path truss of `𝕀 × M` -/

/-- **The stratified entrance path truss of `𝕀 × M` is `O𝕋¹ × ETrs (M, f)`**, relabelled along
`cubeFPosIso` (MD Lemma 2.3.1(1), mesh side): a label-preserving coarsening, the identification
of `etrsCubeConsIso`. -/
def strTrussCubeCons (M : NMesh n) (hM : M.HasEntrBundles) (hM' : (cubeCons M).HasEntrBundles)
    (hR : M.Refines Z f) :
    LSTower.Coarsening ((cubeCons M).strTruss hM' (refines_cubeCons hR))
      (((M.strTruss hM hR).cons (Bundle.unit _)).mapLabel cubeFPosIso.symm.monotone.functor) where
  toFun := (etrsCubeConsIso M hM hM').toHom.top
  isCoarsening := (Tower.Hom.isEPCoarsening_toSnoc (etrsCubeConsIso M hM hM').toHom
    (Tower.Iso.isCoarsening_toHom _) (Tower.Iso.isEndPres_toHom _)).isCoarsening
  label := CategoryTheory.Functor.ext (fun e => by
    apply Subtype.ext
    change (M.strLabel hM hR ((etrsCubeConsIso M hM hM').toHom.top e)).1 =
      ((cubeCons M).strLabel hM' (refines_cubeCons hR) e).1
    rw [show (etrsCubeConsIso M hM hM').toHom.top e = (etrsCubeConsIso M hM hM').topIso e from
      Tower.Iso.top_toHom _ e]
    set t := topIso (cubeCons M) hM' e with ht
    let p : (M.pull (g := cubeG) continuous_cubeProj cubeProj_strat).TopSp := t.rep
    have hp : (M.pull (g := cubeG) continuous_cubeProj cubeProj_strat).topStrat p = t.1 :=
      FPos.strat_rep t
    have h₁ : ((cubeCons M).strLabel hM' (refines_cubeCons hR) e).1 =
        cubeStrat f ((cubeCons M).zHomeo (refines_cubeCons hR).supp p) :=
      refineMap_val (hc := ((cubeCons M).zHomeo (refines_cubeCons hR).supp).continuous)
        (hr := (refines_cubeCons hR).strat) t hp
    have hx : M.topStrat (pullTop M continuous_cubeProj cubeProj_strat p) =
        (topIso M hM ((etrsCubeConsIso M hM hM').topIso e)).1 := by
      rw [topStrat_pullTop, hp, ht]
      exact (etrsCubeConsIso_topIso M hM hM' e).symm
    have h₂ : (M.strLabel hM hR ((etrsCubeConsIso M hM hM').topIso e)).1 =
        f (M.zHomeo hR.supp (pullTop M continuous_cubeProj cubeProj_strat p)) :=
      refineMap_val (hc := (M.zHomeo hR.supp).continuous) (hr := hR.strat) _ hx
    rw [h₁, h₂]
    refine congrArg f (Subtype.ext ?_)
    have hf := topFlat_pullTop M continuous_cubeProj cubeProj_strat p
    change (M.topFlat (pullTop M continuous_cubeProj cubeProj_strat p)).1.2 =
      Fin.tail ((consHomeo _ _ n ((M.pull (g := cubeG) continuous_cubeProj
        cubeProj_strat).topFlat p)).1.2)
    rw [hf, consHomeo_val]
    exact (Fin.tail_cons (α := fun _ : Fin (n + 1) => ℝ) _ _).symm)
    fun _ _ _ => Subsingleton.elim _ _

/-- **Normalized trusses of `𝕀 × f`** (MD arXiv:2208.13758, Lemma 2.3.1(1)): if `N` is a normalized
stratified truss of `f`, refined by an open mesh, then `O𝕋¹ × N` (the unit bundle underneath),
relabelled along `cubeFPosIso`, is a normalized stratified truss of `f ∘ pr₂` on `𝕀 × Z`, refined by
the open mesh `𝕀 × M`.  Iterating gives the `k`-fold shift `O𝕋ᵏ × N` (`LSTower.shift_succ`). -/
theorem IsNormalizedOf.cubeCons {Z : ∀ k : Fin (n + 2), Set (Fin k → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} [Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (n + 1) (FPos f)}
    (hN : IsNormalizedOf True Z f N) :
    IsNormalizedOf True (cubeSupp Z) (cubeStrat f)
      ((N.cons (Bundle.unit _)).mapLabel cubeFPosIso.symm.monotone.functor) := by
  obtain ⟨hS, hEP, M, hM, hR, -, hMo, c, -⟩ := hN
  have hMo' := hMo trivial
  have hO : (NMesh.cubeCons M).IsOpenTower := isOpenTower_cubeCons hMo'
  have hM' : (NMesh.cubeCons M).HasEntrBundles :=
    hasEntrBundles_of_isOpenTower hO (hasSingularLimits_of_isOpenTower _ hO)
  have hMF : (M.strTruss hM hR).tower.IsFibOpen :=
    Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen M hMo' hM)
  have hNF : N.tower.IsFibOpen := c.isCoarsening.isFibOpen hMF
  have hNn : N.IsNormal :=
    LSTower.isNormal_iff_forall_isIso.2 fun R => hEP R (R.map.isEP_of_isFibOpen hNF)
  have hNn' : (N.cons (Bundle.unit _)).IsNormal :=
    (LSTower.isNormal_cons_iff (Bundle.isPointRegular_unit _)).2 hNn
  refine ⟨LSTower.isStrat_mapLabel _ hS, LSTower.isEPNormal_mapLabel _
    fun R _ => LSTower.isNormal_iff_forall_isIso.1 hNn' R, NMesh.cubeCons M, hM',
    refines_cubeCons hR, isBundleTower_of_isOpenTower hO, fun _ => hO,
    (strTrussCubeCons M hM hM' hR).comp
      ((c.cons (Bundle.unit _)).mapLabel cubeFPosIso.symm.monotone.functor), ?_⟩
  exact LSTower.Coarsening.isEP_of_isFibOpen _
    (Tower.isFibOpen_toSnoc _ (isOpen_ETrsGen _ hO hM'))

/-! ### The product `𝕀ᵏ × M` -/

/-- The stages of `𝕀ᵏ × Z`. -/
def cubeSuppIter : (k : ℕ) → (∀ j : Fin (n + 2), Set (Fin j → ℝ)) →
    ∀ j : Fin (n + k + 2), Set (Fin j → ℝ)
  | 0, Z => Z
  | k + 1, Z => cubeSupp (cubeSuppIter k Z)

/-- The stratification `f ∘ pr₂` of `𝕀ᵏ × Z`. -/
def cubeStratIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} :
    (k : ℕ) → (Z (Fin.last (n + 1)) → I) → cubeSuppIter k Z (Fin.last (n + k + 1)) → I
  | 0, f => f
  | k + 1, f => cubeStrat (cubeStratIter k f)

theorem isEntrAntisymm_cubeStratIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} (hf : IsEntrAntisymm f) :
    (k : ℕ) → IsEntrAntisymm (cubeStratIter k f)
  | 0 => hf
  | k + 1 => isEntrAntisymm_cubeStrat (isEntrAntisymm_cubeStratIter hf k)

instance {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} {f : Z (Fin.last (n + 1)) → I}
    [h : Fact (IsEntrAntisymm f)] (k : ℕ) : Fact (IsEntrAntisymm (cubeStratIter k f)) :=
  ⟨isEntrAntisymm_cubeStratIter h.out k⟩

/-- **The entrance path poset of `f ∘ pr₂` on `𝕀ᵏ × Z` is that of `f`.** -/
def cubeFPosIsoIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} {f : Z (Fin.last (n + 1)) → I}
    [hf : Fact (IsEntrAntisymm f)] : (k : ℕ) → FPos (cubeStratIter k f) ≃o FPos f
  | 0 => OrderIso.refl _
  | k + 1 =>
    haveI : Fact (IsEntrAntisymm (cubeStratIter k f)) := ⟨isEntrAntisymm_cubeStratIter hf.out k⟩
    cubeFPosIso.trans (cubeFPosIsoIter k)

/-- **Normalized trusses of `𝕀ᵏ × f`** (MD arXiv:2208.13758, Lemma 2.3.1(1)): if `N` is a normalized
stratified truss of `f`, refined by an open mesh, then the `k`-fold shift `O𝕋ᵏ × N`, relabelled
along `cubeFPosIsoIter k`, is a normalized stratified truss of `f ∘ pr₂` on `𝕀ᵏ × Z`. -/
theorem IsNormalizedOf.cubeIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} [hf : Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (n + 1) (FPos f)}
    (hN : IsNormalizedOf True Z f N) : (k : ℕ) →
    IsNormalizedOf True (cubeSuppIter k Z) (cubeStratIter k f)
      ((N.shift k).mapLabel (cubeFPosIsoIter k).symm.monotone.functor)
  | 0 => hN
  | k + 1 =>
    haveI : Fact (IsEntrAntisymm (cubeStratIter k f)) := ⟨isEntrAntisymm_cubeStratIter hf.out k⟩
    (hN.cubeIter k).cubeCons

end NMesh

end FCT.Mesh
