module

public import FCT.ManifoldDiagram.CornerMesh

/-!
# The cone model of a corner chart (MD arXiv:2208.13758, Thm. 2.3.8)

`NMesh.compactFramedConicalAt_of_coarsening_cornerShift` (CornerMesh) takes a base model: a mesh
`M` whose labelled entrance path truss is isomorphic to `U`, compact framed conical at a point
alone with its label.  Here the base model is the classifying mesh `coneMesh U` of a stratified
open cone `U` (ConeShift), which discharges that hypothesis.

* `PartOrd.orderHomOfEq`: the cast along an equality of posets.
* **`Tower.isOpen_of_isFibOpen_toSnoc`**, **`STower.isOpen_toTower`**, `Tower.isOpen_reBase`:
  openness of towers read top-down or bottom-up agrees.
* **`LSTower.exists_isIso_toLS_toTower`**: reading a labelled snoc tower top-down and back
  bottom-up gives an isomorphic labelled snoc tower.
* `NMesh.coneLabelF U`: the labels of `U` on the entrance path truss of `coneMesh U`, as a functor;
  **`NMesh.exists_isIso_coneLabelF`**: the labelled entrance path truss of `coneMesh U` is
  isomorphic to `U`; `coneStrat_eq_coneLabelF`.
* **`NMesh.compactFramedConicalAt_coneMesh`**: `coneMesh U` is compact framed conical at its apex.
* **`NMesh.compactFramedConicalAt_of_coarsening_cornerShift_cone`**: an endpoint-preserving
  coarsening of the labelled entrance path truss of a mesh `N` onto `𝕋^σ × U`, `U` a fibrewise
  open tower with a top cell singular at every level and alone with its label, makes the
  stratification read off the labels compact framed conical at every point over that label.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped Set.Notation

namespace FCT.Truss

universe u u₁ v₁

/-- **The cast along an equality of posets**, as a monotone map. -/
def PartOrd.orderHomOfEq {X Y : PartOrd.{u}} (h : X = Y) : X →o Y :=
  ⟨cast (congrArg (fun X : PartOrd.{u} => (X : Type u)) h), by subst h; exact fun _ _ h => h⟩

lemma PartOrd.orderHomOfEq_apply {X Y : PartOrd.{u}} (h : X = Y) (x : X) :
    PartOrd.orderHomOfEq h x = cast (congrArg (fun X : PartOrd.{u} => (X : Type u)) h) x := rfl

/-! ### Openness top-down and bottom-up -/

/-- **A tower is open if its snoc form is fibrewise open.** -/
theorem Tower.isOpen_of_isFibOpen_toSnoc : {n : ℕ} → {B : PartOrd.{0}} → (t : Tower n B) →
    t.toSnoc.IsFibOpen → t.IsOpen
  | 0, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, h => by
    have h' := (STower.isFibOpen_cons p t.toSnoc).1 h
    exact ⟨h'.1, Tower.isOpen_of_isFibOpen_toSnoc t h'.2⟩

/-- Fibrewise openness along an equality of snoc towers with their tops. -/
lemma STower.isFibOpen_of_sigma {B : PartOrd.{u}} {n : ℕ} {F₁ F₂ : PartOrd.{u}}
    {T₁ : STower B n F₁} {T₂ : STower B n F₂}
    (h : (⟨F₁, T₁⟩ : Σ F, STower B n F) = ⟨F₂, T₂⟩) (h₂ : T₂.IsFibOpen) : T₁.IsFibOpen := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h'
  exact h₂

/-- **A fibrewise open snoc tower read top-down is open.** -/
theorem STower.isOpen_toTower {B F : PartOrd.{0}} {n : ℕ} (T : STower B n F) (hT : T.IsFibOpen) :
    T.toTower.IsOpen :=
  Tower.isOpen_of_isFibOpen_toSnoc _ (STower.isFibOpen_of_sigma (Tower.toTower_toSnoc T) hT)

/-- **Rebasing keeps openness.** -/
theorem Tower.isOpen_reBase {n : ℕ} {B B' : PartOrd.{0}} (t : Tower (n + 1) B) (α : B' ≃o B)
    (ht : t.IsOpen) : (t.reBase α).IsOpen := by
  obtain ⟨E, p, t⟩ := t
  exact ⟨fun x => (OneTrussStr.isOpen_ofOrderIso _).2 (ht.1 (α x)), ht.2⟩

/-! ### Reading a labelled snoc tower top-down and back -/

/-- Labelled snoc towers equal up to the top, with the labels cast, are isomorphic. -/
lemma LSTower.exists_isIso_of_sigma {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]
    {F₁ F₂ : PartOrd.{u}} {T₁ : STower B n F₁} {T₂ : STower B n F₂}
    (h : (⟨F₁, T₁⟩ : Σ F, STower B n F) = ⟨F₂, T₂⟩) (hF : F₁ = F₂) (L : F₂ ⥤ C) :
    ∃ g : LSTower.Coarsening (⟨F₁, T₁, (PartOrd.orderHomOfEq hF).monotone.functor ⋙ L⟩ :
      LSTower B n C) ⟨F₂, T₂, L⟩, g.IsIso := by
  subst hF
  cases eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact LSTower.exists_isIso_of_nonempty ⟨⟨OrderHom.id, STower.IsCoarsening.id _, rfl⟩⟩
    ⟨⟨OrderHom.id, STower.IsCoarsening.id _, rfl⟩⟩

/-- **A labelled snoc tower read top-down and back bottom-up is isomorphic to itself.** -/
theorem LSTower.exists_isIso_toLS_toTower {B : PartOrd.{u}} {n : ℕ} {C : Type u₁}
    [Category.{v₁} C] (A : LSTower B n C) :
    ∃ g : LSTower.Coarsening (A.tower.toTower.toLS
      ((PartOrd.orderHomOfEq (STower.top_toTower A.tower)).monotone.functor ⋙ A.label)) A,
      g.IsIso :=
  LSTower.exists_isIso_of_sigma (Tower.toTower_toSnoc A.tower) _ A.label

/-! ### The projection of a corner product onto its cone factor -/

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- The constant half-open bundle is surjective. -/
lemma halfProj_surjective (d : Fin 2) : Function.Surjective (halfProj d B) := fun b =>
  ⟨⟨(b, ⟨⟨0⟩⟩), rfl⟩, rfl⟩

/-- **The projection `𝕋^c × A → A`** of top total posets. -/
def cornerConsProj {m : ℕ} : (c : Corner) → (A : LSTower B m C) → (cornerCons c A).top →o A.top
  | .mid, _ => OrderHom.id
  | .lo, A => STower.pullMap A.tower (halfProj 0 B)
  | .hi, A => STower.pullMap A.tower (halfProj 1 B)

lemma cornerCons_label_obj {m : ℕ} (c : Corner) (A : LSTower B m C) (e : (cornerCons c A).top) :
    (cornerCons c A).label.obj e = A.label.obj (cornerConsProj c A e) := by
  cases c <;> rfl

lemma cornerConsProj_surjective {m : ℕ} (c : Corner) (A : LSTower B m C) :
    Function.Surjective (cornerConsProj c A) := by
  cases c with
  | mid => exact Function.surjective_id
  | lo => exact STower.pullMap_surjective A.tower _ (halfProj_surjective 0)
  | hi => exact STower.pullMap_surjective A.tower _ (halfProj_surjective 1)

/-- **The projection `𝕋^σ × U → U`** of top total posets. -/
def cornerShiftProj {m : ℕ} (U : LSTower B (m + 1) C) :
    (k : ℕ) → (σ : Fin k → Corner) → (U.cornerShift k σ).top →o U.top
  | 0, _ => OrderHom.id
  | k + 1, σ => (cornerShiftProj U k (Fin.tail σ)).comp
      (cornerConsProj (σ 0) (U.cornerShift k (Fin.tail σ)))

/-- The labels of `𝕋^σ × U` are those of `U` read through the projection. -/
lemma cornerShift_label_obj {m : ℕ} (U : LSTower B (m + 1) C) :
    (k : ℕ) → (σ : Fin k → Corner) → ∀ e, (U.cornerShift k σ).label.obj e =
      U.label.obj (cornerShiftProj U k σ e)
  | 0, _, _ => rfl
  | k + 1, σ, e =>
    (cornerCons_label_obj (σ 0) _ e).trans (cornerShift_label_obj U k (Fin.tail σ) _)

lemma cornerShiftProj_surjective {m : ℕ} (U : LSTower B (m + 1) C) :
    (k : ℕ) → (σ : Fin k → Corner) → Function.Surjective (cornerShiftProj U k σ)
  | 0, _ => Function.surjective_id
  | k + 1, σ => (cornerShiftProj_surjective U k (Fin.tail σ)).comp
      (cornerConsProj_surjective (σ 0) _)

/-- **The top cells of `𝕋^σ × U` carry the label of the top cell of `U`.** -/
theorem cornerShift_label_obj_of_isTop {m : ℕ} (U : LSTower B (m + 1) C) {u : U.top}
    (hu : IsTop u) (k : ℕ) (σ : Fin k → Corner) {t : (U.cornerShift k σ).top} (ht : IsTop t) :
    (U.cornerShift k σ).label.obj t = U.label.obj u := by
  rw [cornerShift_label_obj]
  congr 1
  refine le_antisymm (hu _) ?_
  obtain ⟨x, rfl⟩ := cornerShiftProj_surjective U k σ u
  exact (cornerShiftProj U k σ).monotone (ht x)

/-- **The projection `𝕋^σ → B`** of a corner truss to the base. -/
def cornerUnitProj (K : B ⥤ C) : (k : ℕ) → (σ : Fin k → Corner) → (cornerUnit K k σ).top →o B
  | 0, _ => OrderHom.id
  | k + 1, σ => (cornerUnitProj K k (Fin.tail σ)).comp
      (cornerConsProj (σ 0) (cornerUnit K k (Fin.tail σ)))

/-- **The labels of a corner truss are read off the base.** -/
lemma cornerUnit_label_obj (K : B ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) → ∀ e, (cornerUnit K k σ).label.obj e =
      K.obj (cornerUnitProj K k σ e)
  | 0, _, _ => rfl
  | k + 1, σ, e =>
    (cornerCons_label_obj (σ 0) _ e).trans (cornerUnit_label_obj K k (Fin.tail σ) _)

end LSTower

end FCT.Truss

namespace FCT.Mesh

namespace NMesh

open MeshTower Truss

variable {m : ℕ} {C : Type*} [Category C]

/-! ### Passing to open sub-stages -/

/-- **Compact framed conicality passes from open sub-stages to the stages**: if the stages `Z'`
lie in `Z` and the top stage of `Z'` is open in that of `Z`, a point at which a stratification
with the same strata as `f` is compact framed conical in `Z'` is compact framed conical for `f`. -/
theorem CompactFramedConicalAt.of_subset {n : ℕ} {Z Z' : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hsub : ∀ k, Z' k ⊆ Z k) (hO : IsOpen (Z (Fin.last n) ↓∩ Z' (Fin.last n)))
    {I I' : Type*} {f : Z (Fin.last n) → I} {f' : Z' (Fin.last n) → I'}
    (hf : ∀ w w', f' w = f' w' ↔ f (inclusion (hsub _) w) = f (inclusion (hsub _) w'))
    {z : Z' (Fin.last n)} (h : CompactFramedConicalAt Z' f' z) :
    CompactFramedConicalAt Z f (inclusion (hsub _) z) := by
  obtain ⟨k, m, hkm, σ, J, g, U, hσ, hg, hs, hcons, p, hp0, hpz⟩ := h
  exact ⟨k, m, hkm, σ, J, g, ⟨fun i q => inclusion (hsub i) (U.φ i q),
    fun i hi q => U.framed i hi q, (IsOpenEmbedding.inclusion (hsub _) hO).comp U.isOpenEmbedding⟩,
    hσ, hg, fun p q hpq => (hf _ _).1 (hs p q hpq), fun p q hp he => hcons p q hp ((hf _ _).2 he),
    p, hp0, by rw [← hpz]⟩

/-! ### The labelled entrance path truss of the cone model -/

section ConeLabel

variable (U : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (m + 1) C)

/-- The base isomorphism used for the cone model: the identity of the point. -/
abbrev ptRefl : PartOrd.of (FPos pointStrat.{0, 0}) ≃o PartOrd.of (FPos pointStrat.{0, 0}) :=
  OrderIso.refl _

/-- `ETrs (coneMesh U) ≅ U`, as towers over the point. -/
def coneTowerIso : Tower.Iso (ETrsGen (coneMesh ptRefl U) (hasEntrBundles_coneMesh ptRefl U))
    U.tower.toTower (OrderIso.refl _) :=
  ((coneIso ptRefl U).trans (Tower.reBaseIso U.tower.toTower ptRefl)).cast
    (OrderIso.refl_trans _)

/-- The labels of `U` on the top of `U` read top-down. -/
abbrev toTowerLabel : U.tower.toTower.top ⥤ C :=
  (PartOrd.orderHomOfEq (STower.top_toTower U.tower)).monotone.functor ⋙ U.label

/-- **The labels of `U` on the entrance path truss of `coneMesh U`.** -/
def coneLabelF : (ETrsGen (coneMesh ptRefl U) (hasEntrBundles_coneMesh ptRefl U)).top ⥤ C :=
  (coneTowerIso U).topIso.monotone.functor ⋙ toTowerLabel U

/-- **The labelled entrance path truss of `coneMesh U` is isomorphic to `U`.** -/
theorem exists_isIso_coneLabelF :
    ∃ g : LSTower.Coarsening (Tower.toLS (ETrsGen (coneMesh ptRefl U)
      (hasEntrBundles_coneMesh ptRefl U)) (coneLabelF U)) U, g.IsIso := by
  obtain ⟨g₁, d₁, -, -⟩ := Tower.Iso.exists_isIso_toLS (coneTowerIso U) (toTowerLabel U)
  obtain ⟨g₂, d₂, -, -⟩ := LSTower.exists_isIso_toLS_toTower U
  exact LSTower.exists_isIso_of_nonempty ⟨g₁.comp g₂⟩ ⟨d₂.comp d₁⟩

lemma coneLab_eq (e : (coneTower ptRefl U).top) :
    coneLab ptRefl U e = (toTowerLabel U).obj ((Tower.reBaseIso U.tower.toTower ptRefl).topIso e) :=
  congrArg U.label.obj (eq_of_heq ((cast_heq _ _).trans
    ((Tower.heq_topIso_reBaseIso _ _ e).symm.trans (cast_heq _ _).symm)))

/-- **The stratification of `coneMesh U` is read off `coneLabelF U`.** -/
theorem coneStrat_eq_coneLabelF (v : coneSupp ptRefl U (Fin.last (m + 1))) :
    coneStrat ptRefl U v = (coneLabelF U).obj (cellOf (coneMesh ptRefl U)
      (hasEntrBundles_coneMesh ptRefl U) (((coneMesh ptRefl U).zHomeo
        (coneSupp_iff ptRefl U)).symm v)) := by
  unfold coneStrat
  rw [coneLab_eq]
  change _ = (toTowerLabel U).obj (((coneIso ptRefl U).trans
    (Tower.reBaseIso U.tower.toTower ptRefl)).cast (OrderIso.refl_trans _) |>.topIso _)
  rw [Tower.Iso.topIso_cast, Tower.Iso.topIso_trans]

end ConeLabel

/-! ### The cone model is compact framed conical at its apex -/

variable {U : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) (m + 1) C}

/-- **The cone model is compact framed conical at its apex**, the only point with the label of
the top cell. -/
theorem compactFramedConicalAt_coneMesh (hU : U.tower.IsFibOpen) (u : U.top)
    (hu0 : ∀ i, U.tower.dimSig u i = 0) (huo : U.IsOwnStratum u) :
    ∃ y : coneSupp ptRefl U (Fin.last (m + 1)),
      CompactFramedConicalAt (coneSupp ptRefl U) (coneStrat ptRefl U) y ∧
      coneStrat ptRefl U y = U.label.obj u ∧
      ∀ y', coneStrat ptRefl U y' = U.label.obj u → y' = y := by
  have hT : (coneTower ptRefl U).IsOpen :=
    Tower.isOpen_reBase _ _ (STower.isOpen_toTower _ hU)
  obtain ⟨z₀, hz₀l, hcellEq, -⟩ := exists_apex_coneMesh u hu0 huo (β := ptRefl)
  set zH := (coneMesh ptRefl U).zHomeo (coneSupp_iff ptRefl U)
  refine ⟨zH z₀, (framedConicalAt_coneMesh_cubeIter hT u hu0 huo 0 (zH z₀)
    hz₀l).compactFramedConicalAt, hz₀l, fun y' hy' => ?_⟩
  rw [← zH.apply_symm_apply y'] at hy' ⊢
  rw [hcellEq _ hy']

/-! ### Corner charts over the cone model -/

/-- **Compact framed conicality from a coarsening onto `𝕋^σ × U`** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", the chart step with the
cone model).  Let `U` be a fibrewise open labelled tower over the point with a top cell `u`,
singular at every level and alone with its label (a stratified open cone), and let `c` be an
endpoint-preserving coarsening of the entrance path truss of an `(m + k + 1)`-mesh bundle tower
`N` with monotone open ends, labelled by `L'`, onto `𝕋^σ × U`.  If the strata of `g` on the
supports of `N` are read off `L'`, then `g` is compact framed conical at every point whose cell
carries the label of `u`.

The base model is `coneMesh U` (`exists_isIso_coneLabelF`, `compactFramedConicalAt_coneMesh`) in
`compactFramedConicalAt_of_coarsening_cornerShift`.  Neither `N` nor `U` needs to be closed. -/
theorem compactFramedConicalAt_of_coarsening_cornerShift_cone (hU : U.tower.IsFibOpen)
    (u : U.top) (hu0 : ∀ i, U.tower.dimSig u i = 0) (huo : U.IsOwnStratum u)
    (k : ℕ) (σ : Fin k → Corner)
    {N : NMesh (m + k + 1)} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (m + k + 1 + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') (U.cornerShift k σ)) (hc : c.IsEP)
    {I : Type*} (g : Z (Fin.last (m + k + 1)) → I)
    (hg : ∀ v v', g v = g v' ↔ L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v')))
    (v : Z (Fin.last (m + k + 1)))
    (hv : L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) = U.label.obj u) :
    CompactFramedConicalAt Z g v := by
  have hT : (coneTower ptRefl U).IsOpen :=
    Tower.isOpen_reBase _ _ (STower.isOpen_toTower _ hU)
  set M := coneMesh ptRefl U
  have hO : M.IsOpenTower := isOpenTower_CMshGenAux (coneTower ptRefl U) hT ptI ptR ptR_ptI ptPCell
  obtain ⟨y, hy, hyl, hyo⟩ := compactFramedConicalAt_coneMesh hU u hu0 huo
  have hlab := coneStrat_eq_coneLabelF U
  refine compactFramedConicalAt_of_coarsening_cornerShift (isBundleTower_of_isOpenTower hO)
    (hasSingularLimits_of_isOpenTower M hO) hO.regEndsMono (coneSupp_iff ptRefl U)
    (coneLabelF U) (exists_isIso_coneLabelF U) k σ hBN hEN hΦN hZ L' c hc g hg (coneStrat ptRefl U)
    (fun y y' => by rw [hlab, hlab]) y hy (fun y' hy' => hyo y' ?_) v ?_
  · rw [hlab, hy', ← hlab, hyl]
  · rw [hv, ← hlab, hyl]

end NMesh

end FCT.Mesh

/-! ### The corner cube model -/

namespace FCT.Mesh

namespace NMesh

open MeshTower Truss

variable {C : Type*} [Category C]

/-- The point mesh. -/
def ptMesh : NMesh 0 := PUnit.unit

/-- **The corner cube mesh `𝕀^σ`**, the corner `σ 0` on the first coordinate. -/
def cornerCubeMesh : (k : ℕ) → (Fin k → Corner) → NMesh k
  | 0, _ => ptMesh
  | k + 1, σ => cornerCons (σ 0) (cornerCubeMesh k (Fin.tail σ))

theorem isBundleTower_cornerCubeMesh : (k : ℕ) → (σ : Fin k → Corner) →
    (cornerCubeMesh k σ).IsBundleTower ∧ (cornerCubeMesh k σ).HasSingularLimits
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, σ =>
    isBundleTower_famCons (isBundleTower_cornerCubeMesh k (Fin.tail σ)).1
      (isBundleTower_cornerCubeMesh k (Fin.tail σ)).2

theorem regEndsMono_cornerCubeMesh : (k : ℕ) → (σ : Fin k → Corner) →
    (cornerCubeMesh k σ).RegEndsMono
  | 0, _ => trivial
  | k + 1, σ => regEndsMono_famCons (regEndsMono_cornerCubeMesh k (Fin.tail σ))

theorem hasEntrBundles_cornerCubeMesh (k : ℕ) (σ : Fin k → Corner) :
    (cornerCubeMesh k σ).HasEntrBundles :=
  hasEntrBundles_of_isBundleTower _ (isBundleTower_cornerCubeMesh k σ).1
    (isBundleTower_cornerCubeMesh k σ).2

/-- The labels of the point read on `ETrs 𝕀^σ` through the cell maps. -/
def cornerCubeLab (K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ C) :
    (k : ℕ) → (σ : Fin k → Corner) →
    (ETrsGen (cornerCubeMesh k σ) (hasEntrBundles_cornerCubeMesh k σ)).top ⥤ C
  | 0, _ => K
  | k + 1, σ => (famCellMap _ _ (hasEntrBundles_cornerCubeMesh k (Fin.tail σ))
      (hasEntrBundles_cornerCubeMesh (k + 1) σ)).monotone.functor ⋙ cornerCubeLab K k (Fin.tail σ)

/-- **`ETrs 𝕀^σ ≅ 𝕋^σ`** (MD Term. 2.2.14): the entrance path truss of the corner cube mesh is the
corner truss, as labelled snoc towers, for any labelling of the point. -/
theorem exists_isIso_etrsCornerCubeMesh
    (K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ C) : (k : ℕ) → (σ : Fin k → Corner) →
    ∃ g : LSTower.Coarsening ((ETrsGen (cornerCubeMesh k σ)
        (hasEntrBundles_cornerCubeMesh k σ)).toLS (cornerCubeLab K k σ))
      (LSTower.cornerUnit K k σ), g.IsIso
  | 0, _ => ⟨LSTower.Coarsening.id _, LSTower.Coarsening.id _, LSTower.Coarsening.eq_id _,
      LSTower.Coarsening.eq_id _⟩
  | k + 1, σ => by
    obtain ⟨g₁, hg₁⟩ := exists_isIso_etrsCornerCons (σ 0) (cornerCubeMesh k (Fin.tail σ))
      (hasEntrBundles_cornerCubeMesh k (Fin.tail σ))
      (hasEntrBundles_cornerCubeMesh (k + 1) σ) (cornerCubeLab K k (Fin.tail σ))
    obtain ⟨g, hg⟩ := exists_isIso_etrsCornerCubeMesh K k (Fin.tail σ)
    obtain ⟨g₂, hg₂⟩ := LSTower.exists_isIso_cornerCons_of_isIso (σ 0) hg
    exact ⟨g₁.comp g₂, hg₁.comp hg₂⟩

/-- **The stages of `𝕀^σ`.** -/
def cornerCubeSupp : (k : ℕ) → (Fin k → Corner) → ∀ j : Fin (k + 1), Set (Fin j → ℝ)
  | 0, _ => fun _ => univ
  | k + 1, σ => cornerSuppCons (σ 0) (cornerCubeSupp k (Fin.tail σ))

/-- **The supports of the corner cube mesh are the stages of `𝕀^σ`.** -/
theorem mem_cornerCubeMesh_iff : (k : ℕ) → (σ : Fin k → Corner) →
    ∀ (j : Fin (k + 1)) (v : Fin j → ℝ),
      (cornerCubeMesh k σ).Mem j ((), v) ↔ v ∈ cornerCubeSupp k σ j
  | 0, _ => fun j v => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    exact ⟨fun _ => mem_univ _, fun _ => ptMesh.mem_zero _⟩
  | k + 1, σ => mem_cornerCons_iff (σ 0) (mem_cornerCubeMesh_iff k (Fin.tail σ))

/-- **A constant stratification of `𝕀^σ` is compact framed conical everywhere.** -/
theorem compactFramedConicalAt_cornerCubeSupp {I : Type*} (x : I) :
    (k : ℕ) → (σ : Fin k → Corner) → ∀ w : cornerCubeSupp k σ (Fin.last k),
      CompactFramedConicalAt (cornerCubeSupp k σ) (fun _ => x) w
  | 0, _, w => (framedConicalAt_of_const (fun _ h => absurd h (Nat.not_lt_zero _)) isOpen_univ
      (fun _ _ => rfl) w).compactFramedConicalAt
  | k + 1, σ, w => by
    have ih := compactFramedConicalAt_cornerCubeSupp x k (Fin.tail σ) (cornerTail w)
    have hs : w.1 (0 : Fin (k + 1)) ∈ (σ 0).interval :=
      ((mem_cornerSuppCons_last (σ 0) w.1).1 w.2).1
    have e : w = ⟨Fin.cons (w.1 (0 : Fin (k + 1))) (cornerTail w).1,
        (mem_cornerSuppCons_last (σ 0) _).2 ⟨by simpa only [Fin.cons_zero] using hs,
          by rw [Fin.tail_cons]; exact (cornerTail w).2⟩⟩ :=
      Subtype.ext (Fin.cons_self_tail w.1).symm
    rw [e]
    exact ih.cornerCons hs

/-- **A coarsening onto a corner truss gives a framed chart onto `𝕀^σ`** (MD arXiv:2208.13758,
Thm. 2.3.8, the corner truss case of the chart).  Let `c` be an endpoint-preserving coarsening of
the entrance path truss of a `k`-mesh bundle tower `N` with monotone open ends, labelled by `L'`,
onto the corner truss `𝕋^σ` labelled by `K`.  Then the supports of `N` are framed homeomorphic to
the stages of `𝕀^σ`. -/
theorem exists_framedHomeo_of_coarsening_cornerUnit
    {K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ C} (k : ℕ) (σ : Fin k → Corner)
    {N : NMesh k} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (k + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (k + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') (LSTower.cornerUnit K k σ))
    (hc : c.IsEP) : Nonempty (FramedHomeo Z (cornerCubeSupp k σ)) := by
  set Mσ := cornerCubeMesh k σ
  have hΦσ := hasEntrBundles_cornerCubeMesh k σ
  have hBσ := isBundleTower_cornerCubeMesh k σ
  have hEσ := regEndsMono_cornerCubeMesh k σ
  obtain ⟨g₁, gi, h₁, h₂⟩ := exists_isIso_etrsCornerCubeMesh K k σ
  have hgi : gi.IsIso := ⟨g₁, h₂, h₁⟩
  set f := c.comp gi
  have hf : f.IsEP := hc.comp hgi.isEP
  obtain ⟨d₁, hd₁c, hd₁e, -⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen N hΦN) (ETrsGen Mσ hΦσ).toSnoc f.toFun hf
  obtain ⟨d₂, hd₂c, hd₂e, -⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen Mσ hΦσ) (ETrsGen Mσ hΦσ).toSnoc OrderHom.id
      (LSTower.Coarsening.isEP_id ((ETrsGen Mσ hΦσ).toLS (cornerCubeLab K k σ)))
  have hT : (ETrsGen Mσ hΦσ).toSnoc.toTower.RegEndsMono := by
    rw [Tower.toSnoc_toTower]
    exact regEndsMono_ETrsGen Mσ hEσ hΦσ
  obtain ⟨E, -⟩ := exists_framedHomeo_of_homs hBN (hasSingularLimits_of_regEndsMono N hBN hEN)
    hΦN hZ (regEndsMono_ETrsGen N hEN hΦN) hBσ.1 hBσ.2 hΦσ (mem_cornerCubeMesh_iff k σ)
    (regEndsMono_ETrsGen Mσ hEσ hΦσ) hT d₁ hd₁c hd₁e d₂ hd₂c hd₂e
  exact ⟨E⟩

/-- **Compact framed conicality from a coarsening onto a corner truss** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", the point cone case).  If
the labelled entrance path truss of a `k`-mesh bundle tower `N` with monotone open ends coarsens
endpoint-preservingly onto a corner truss `𝕋^σ`, then every stratification read off the labels is
compact framed conical at every point: it is constant, and the supports are framed homeomorphic to
`𝕀^σ`. -/
theorem compactFramedConicalAt_of_coarsening_cornerUnit
    {K : PartOrd.of (FPos pointStrat.{0, 0}) ⥤ C} (k : ℕ) (σ : Fin k → Corner)
    {N : NMesh k} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (k + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (k + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') (LSTower.cornerUnit K k σ))
    (hc : c.IsEP) {I : Type*} (g : Z (Fin.last k) → I)
    (hg : ∀ v v', g v = g v' ↔ L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v')))
    (v : Z (Fin.last k)) : CompactFramedConicalAt Z g v := by
  obtain ⟨E⟩ := exists_framedHomeo_of_coarsening_cornerUnit k σ hBN hEN hΦN hZ L' c hc
  have hconst : ∀ e e', L'.obj e = L'.obj e' := fun e e' => by
    rw [← LSTower.label_obj_eq c e, ← LSTower.label_obj_eq c e', LSTower.cornerUnit_label_obj,
      LSTower.cornerUnit_label_obj]
    exact congrArg K.obj (MeshFamily.fpos_pointStrat_subsingleton _ _)
  refine (compactFramedConicalAt_iff (projClosed_of_mem hZ) E
    (g := fun _ => PUnit.unit.{1}) (fun v v' => ?_) v).1
    (compactFramedConicalAt_cornerCubeSupp PUnit.unit.{1} k σ _)
  rw [hg]
  exact ⟨fun _ => rfl, fun _ => hconst _ _⟩

/-! ### Corner cones -/

/-- **Compact framed conicality from a coarsening onto a corner cone** (MD arXiv:2208.13758,
Thm. 2.3.8, "compact combinatorially conical ⇒ compact framed conical", the chart step).  Let `c`
be an endpoint-preserving coarsening of the entrance path truss of an `n`-mesh bundle tower `N`
with monotone open ends, labelled by `L'`, onto a corner cone `A` over the point (MD Defn.
2.2.15).  If the strata of `g` on the supports of `N` are read off `L'`, then `g` is compact
framed conical at every point whose cell carries the label of a top cell of `A`.

Both branches of `IsCornerCone` are covered: the corner truss (`cornerUnit`, with the model `𝕀^σ`)
and the product of a corner truss with a stratified open cone (`cornerShift`, with the model
`𝕀^σ × coneMesh U`). -/
theorem compactFramedConicalAt_of_coarsening_isCornerCone {n : ℕ}
    {A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n C} (hA : A.IsCornerCone)
    {N : NMesh n} (hBN : N.IsBundleTower) (hEN : N.RegEndsMono) (hΦN : N.HasEntrBundles)
    {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)}
    (hZ : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), N.Mem j ((), v) ↔ v ∈ Z j)
    (L' : (ETrsGen N hΦN).top ⥤ C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N hΦN) L') A) (hc : c.IsEP)
    {I : Type*} (g : Z (Fin.last n) → I)
    (hg : ∀ v v', g v = g v' ↔ L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) =
      L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v')))
    (v : Z (Fin.last n)) {t : A.top} (ht : IsTop t)
    (hv : L'.obj (cellOf N hΦN ((N.zHomeo hZ).symm v)) = A.label.obj t) :
    CompactFramedConicalAt Z g v := by
  rcases hA with ⟨σ, K, -, e, he⟩ | ⟨m, k, rfl, σ, U, ⟨hU, u, hu, hu0, huo⟩, e, he⟩
  · exact compactFramedConicalAt_of_coarsening_cornerUnit n σ hBN hEN hΦN hZ L' (c.comp e)
      (hc.comp he.isEP) g hg v
  · refine compactFramedConicalAt_of_coarsening_cornerShift_cone hU u hu0 huo k σ hBN hEN hΦN hZ
      L' (c.comp e) (hc.comp he.isEP) g hg v ?_
    rw [hv, ← LSTower.label_obj_eq e t]
    exact LSTower.cornerShift_label_obj_of_isTop U hu k σ (e.isTop_map ht)

/-- **A corner star chart at `w`** (the input of MD arXiv:2208.13758, Thm. 2.3.8, "compact
combinatorially conical ⇒ compact framed conical", at `w`): stages `Z'` inside `Z` whose top
stage is open in that of `Z` and contains `w`, the supports of an `n`-mesh bundle tower `N'` with
monotone open ends, and labels `L'` of its entrance path truss reading the strata of `f` on `Z'`,
with an endpoint-preserving coarsening onto a corner cone over the point that sends the cell of
`w` to the label of a top cell.

For a closed normalized truss `N` of `(Z, f)`, the star of the cell of `w` is expected to give
such a chart whenever `N` is compact combinatorially conical there (the closed star meshes, not
yet formalised); `compactFramedConicalAt_of_hasCornerStarChart` turns the chart into compact
framed conicality. -/
def HasCornerStarChart (C : Type*) [Category C] {n : ℕ} (Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ))
    {I : Type*} (f : Z (Fin.last n) → I) (w : Z (Fin.last n)) : Prop :=
  ∃ (Z' : ∀ j : Fin (n + 1), Set (Fin j → ℝ)) (hsub : ∀ j, Z' j ⊆ Z j)
    (_ : IsOpen (Z (Fin.last n) ↓∩ Z' (Fin.last n))) (N' : NMesh n) (_ : N'.IsBundleTower)
    (_ : N'.RegEndsMono) (hΦ : N'.HasEntrBundles)
    (hZ' : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), N'.Mem j ((), v) ↔ v ∈ Z' j)
    (L' : (ETrsGen N' hΦ).top ⥤ C) (A : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n C)
    (c : LSTower.Coarsening (Tower.toLS (ETrsGen N' hΦ) L') A), A.IsCornerCone ∧ c.IsEP ∧
    (∀ v v', f (inclusion (hsub _) v) = f (inclusion (hsub _) v') ↔
      L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v)) =
        L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm v'))) ∧
    ∃ (w' : Z' (Fin.last n)) (t : A.top), inclusion (hsub _) w' = w ∧ IsTop t ∧
      L'.obj (cellOf N' hΦ ((N'.zHomeo hZ').symm w')) = A.label.obj t

/-- **Corner star charts give compact framed conicality** (MD arXiv:2208.13758, Thm. 2.3.8,
"compact combinatorially conical ⇒ compact framed conical", modulo the construction of the chart):
the chart is compact framed conical at the preimage of `w`
(`compactFramedConicalAt_of_coarsening_isCornerCone`), and this passes to `Z`
(`CompactFramedConicalAt.of_subset`). -/
theorem compactFramedConicalAt_of_hasCornerStarChart {n : ℕ}
    {Z : ∀ j : Fin (n + 1), Set (Fin j → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}
    {w : Z (Fin.last n)} (h : HasCornerStarChart C Z f w) : CompactFramedConicalAt Z f w := by
  obtain ⟨Z', hsub, hO, N', hB, hE, hΦ, hZ', L', A, c, hA, hc, hf, w', t, rfl, ht, hv⟩ := h
  exact (compactFramedConicalAt_of_coarsening_isCornerCone hA hB hE hΦ hZ' L' c hc
    (fun v => f (inclusion (hsub _) v)) hf w' ht hv).of_subset hsub hO fun _ _ => Iff.rfl

end NMesh

end FCT.Mesh
