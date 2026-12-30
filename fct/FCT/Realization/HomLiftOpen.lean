module

public import FCT.Realization.HomLift
public import FCT.Realization.BundleIsoPart

/-!
# Transport and homotopy lifting into mesh bundles with singular limits

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Constr 4.92 with Obs 4.93 and
Obs 4.97 (the bundle isomorphism, on identical bundles, and in families), and Prop 4.102 (lifting
fillers), for targets that need not be closed and sources over partial cellular models.

FCT/Realization/HomLift.lean transports maps into a *closed* 1-mesh bundle along families of base
maps out of a space with a (full) cellular model. Here:

* the source base has a **partial** cellular model `M : PCellModel τ P A` by a lower set `A`
  (the bases of the stages of open meshes are of this kind);
* the target `F'` is any 1-mesh bundle with singular limits. The transport is done in its
  fibrewise compactification `F'.compact`, a closed bundle, and restricts to `F'`, since it keeps
  heights in the compactification.

Over a partial base the radial interpolation needs its target cuts bounded (`Interp.CutFam`).
The pulled-back cuts need not be, so the heights are first normalized fibrewise by the affine map
`MeshFamily.nrm`, `y ↦ (y - lo) / (1 + hi - lo)`, which sends every fibre into `[0, 1)`.

* **`MeshFamily.transportP`**: the fibre maps from `β (w, x)` to `η (w, x)` of a closed bundle,
  jointly continuous, strictly monotone, keeping heights, the identity where `β = η`.
* **`MeshFamily.Hom.transportO`**: transport of a continuous family of maps into a 1-mesh bundle
  with singular limits.
* **`MeshTower.HasPCells`**, **`MeshTower.exists_liftP_rel`**, **`MeshTower.exists_liftP`**:
  lifting homotopies of base maps through mesh towers whose source has partial cellular models by
  lower sets of all bases, into mesh bundle towers with singular limits, in a based form that keeps
  the lift constant wherever the family and the homotopy already are.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

universe u v u' v' w w'

namespace PCellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
  [PartialOrder P] {A : Set P} (M : PCellModel τ P A)

lemma φ_symm (v : range M.φ) : M.φ (M.isEmbedding.toHomeomorph.symm v) = v :=
  congrArg Subtype.val (M.isEmbedding.toHomeomorph.apply_symm_apply v)

/-- Reading a family of functions on the base as functions on `|Δ P|` is jointly continuous. -/
lemma continuousOn_ext₂ {W : Type w'} [TopologicalSpace W] {H : W × X → ℝ}
    {S : Set (OrdReal P)} (hS : S ⊆ cellsOf A) (hH : ContinuousOn H {p | M.φ p.2 ∈ S}) :
    ContinuousOn (fun p : W × OrdReal P ↦ M.ext (fun x ↦ H (p.1, x)) p.2) (Prod.snd ⁻¹' S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set e := M.isEmbedding.toHomeomorph
  have hr : ∀ s : (Prod.snd ⁻¹' S : Set (W × OrdReal P)), s.1.2 ∈ range M.φ := fun s ↦
    M.mem_range_of_cellsOf (hS (show s.1.2 ∈ S from s.2))
  have he : (Prod.snd ⁻¹' S : Set (W × OrdReal P)).domRestrict
      (fun p : W × OrdReal P ↦ M.ext (fun x ↦ H (p.1, x)) p.2) =
      H ∘ fun s ↦ (s.1.1, e.symm ⟨s.1.2, hr s⟩) := by
    funext s
    simp only [Set.domRestrict, Function.comp_apply]
    rw [PCellModel.ext, dite_eq_left_of_eq_true (eq_true (hr s))]
  rw [he]
  refine hH.comp_continuous ((continuous_fst.comp continuous_subtypeVal).prodMk
    (e.symm.continuous.comp ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)))
    fun s ↦ ?_
  change M.φ (e.symm ⟨s.1.2, hr s⟩) ∈ S
  rw [M.φ_symm]
  exact s.2

end PCellModel

namespace MeshFamily

/-! ### Fibrewise normalization -/

section Norm

variable {X' : Type u'} [TopologicalSpace X'] {I' : Type v'} {σ' : X' → I'} (F' : MeshFamily σ')

/-- The fibrewise affine normalization of heights; it sends every fibre into `[0, 1)`. -/
def nrm (b : X') (y : ℝ) : ℝ := (y - F'.lo b) / (1 + F'.hi b - F'.lo b)

/-- The inverse of the normalization. -/
def dnm (b : X') (t : ℝ) : ℝ := F'.lo b + t * (1 + F'.hi b - F'.lo b)

lemma nrm_den_pos (b : X') : 0 < 1 + F'.hi b - F'.lo b := by linarith [F'.lo_le_hi b]

lemma dnm_nrm (b : X') (y : ℝ) : F'.dnm b (F'.nrm b y) = y := by
  unfold dnm nrm
  rw [div_mul_cancel₀ _ (F'.nrm_den_pos b).ne']
  ring

lemma nrm_dnm (b : X') (t : ℝ) : F'.nrm b (F'.dnm b t) = t := by
  unfold dnm nrm
  rw [add_sub_cancel_left, mul_div_assoc, div_self (F'.nrm_den_pos b).ne', mul_one]

lemma nrm_lt_nrm {b : X'} {y y' : ℝ} : F'.nrm b y < F'.nrm b y' ↔ y < y' := by
  unfold nrm
  rw [div_lt_div_iff_of_pos_right (F'.nrm_den_pos b), sub_lt_sub_iff_right]

lemma nrm_le_nrm {b : X'} {y y' : ℝ} : F'.nrm b y ≤ F'.nrm b y' ↔ y ≤ y' := by
  unfold nrm
  rw [div_le_div_iff_of_pos_right (F'.nrm_den_pos b), sub_le_sub_iff_right]

lemma nrm_inj {b : X'} {y y' : ℝ} : F'.nrm b y = F'.nrm b y' ↔ y = y' := by
  constructor
  · intro h; rw [← F'.dnm_nrm b y, h, F'.dnm_nrm]
  · rintro rfl; rfl

lemma dnm_lt_dnm {b : X'} {t t' : ℝ} : F'.dnm b t < F'.dnm b t' ↔ t < t' := by
  unfold dnm
  rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right (F'.nrm_den_pos b)]

lemma dnm_le_dnm {b : X'} {t t' : ℝ} : F'.dnm b t ≤ F'.dnm b t' ↔ t ≤ t' := by
  unfold dnm
  rw [add_le_add_iff_left, mul_le_mul_iff_of_pos_right (F'.nrm_den_pos b)]

lemma lt_dnm_iff {b : X'} {y t : ℝ} : y < F'.dnm b t ↔ F'.nrm b y < t := by
  conv_lhs => rw [← F'.dnm_nrm b y]
  exact F'.dnm_lt_dnm

lemma eq_dnm_iff {b : X'} {y t : ℝ} : y = F'.dnm b t ↔ F'.nrm b y = t := by
  constructor
  · rintro rfl
    unfold dnm nrm
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (F'.nrm_den_pos b).ne']
  · rintro rfl; exact (F'.dnm_nrm b y).symm

lemma abs_nrm_le {b : X'} {y : ℝ} (h₀ : F'.lo b ≤ y) (h₁ : y ≤ F'.hi b) : |F'.nrm b y| ≤ 1 := by
  have hd := F'.nrm_den_pos b
  unfold nrm
  rw [abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

lemma continuous_nrm (hlo : Continuous F'.lo) (hhi : Continuous F'.hi) :
    Continuous fun q : X' × ℝ ↦ F'.nrm q.1 q.2 := by
  unfold nrm
  exact (continuous_snd.sub (hlo.comp continuous_fst)).div
    ((continuous_const.add (hhi.comp continuous_fst)).sub (hlo.comp continuous_fst))
    fun q ↦ (F'.nrm_den_pos q.1).ne'

lemma continuous_dnm (hlo : Continuous F'.lo) (hhi : Continuous F'.hi) :
    Continuous fun q : X' × ℝ ↦ F'.dnm q.1 q.2 := by
  unfold dnm
  exact (hlo.comp continuous_fst).add (continuous_snd.mul
    ((continuous_const.add (hhi.comp continuous_fst)).sub (hlo.comp continuous_fst)))

end Norm

/-! ### Transport over a partial cellular base, into a closed bundle -/

section TransportP

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u'} [TopologicalSpace X'] {I' : Type v'} {σ' : X' → I'}
  {F' : MeshFamily σ'} (hF' : F'.IsClosedBundle)
  {P : Type w} [PartialOrder P] {A : Set P} (hA : IsLowerSet A) (M : PCellModel τ P A)
  {W : Type w'} [TopologicalSpace W]
  {β η : W × X → X'} (hβ : Continuous β) (hη : Continuous η) {g : I → I'}
  (hβg : ∀ p, σ' (β p) = g (τ p.2)) (hηg : ∀ p, σ' (η p) = g (τ p.2))

variable (F') in
/-- The normalized `j`-th cut over `r` along a family of base maps. -/
def ncAlong (H : W × X → X') (r : I') (j : ℕ) (p : W × X) : ℝ :=
  F'.nrm (H p) (F'.extendCut r j (H p))

include hF' in
lemma continuousOn_ncAlong {H : W × X → X'} (hH : Continuous H)
    (hHg : ∀ p, σ' (H p) = g (τ p.2)) {r : I} {j : ℕ} (hj : j < F'.ncut (g r)) :
    ContinuousOn (F'.ncAlong H (g r) j) {p | p.2 ∈ closure (τ ⁻¹' {r})} := by
  have hc : ContinuousOn (fun p : W × X ↦ F'.extendCut (g r) j (H p))
      {p | p.2 ∈ closure (τ ⁻¹' {r})} :=
    (hF'.hasSingularLimits.continuousOn_extendCut hj).comp hH.continuousOn fun p hp ↦ by
      have := mem_closure_of_family hH hHg p.1 hp
      rwa [show ((p.1, p.2) : W × X) = p from rfl] at this
  exact (F'.continuous_nrm hF'.1.continuous_lo hF'.1.continuous_hi).comp_continuousOn
    (hH.continuousOn.prodMk hc)

include hF' in
lemma abs_ncAlong_le {H : W × X → X'} (hH : Continuous H)
    (hHg : ∀ p, σ' (H p) = g (τ p.2)) {r : I} {j : ℕ} (hj : j < F'.ncut (g r)) {p : W × X}
    (hp : p.2 ∈ closure (τ ⁻¹' {r})) : |F'.ncAlong H (g r) j p| ≤ 1 := by
  have hb := mem_closure_of_family hH hHg p.1 hp
  obtain ⟨m, hm, he, -⟩ := hF'.hasSingularLimits.extendCut_eq hj hb
  have hc := F'.cut_mem (H (p.1, p.2)) hm
  have hfib : F'.cut _ m _ ∈ F'.supp (H (p.1, p.2)) := hc
  unfold ncAlong
  rw [show ((p.1, p.2) : W × X) = p from rfl] at he hfib
  rw [he]
  exact F'.abs_nrm_le (F'.lo_le_of_mem hfib) (F'.le_hi_of_mem hfib)

omit [TopologicalSpace X] [TopologicalSpace W] in
include hβg in
lemma ncAlong_eq_cut (w : W) {x : X} {r : I} (hx : τ x = r) {j : ℕ} (hj : j < F'.ncut (g r)) :
    F'.ncAlong β (g r) j (w, x) = F'.nrm (β (w, x)) (F'.cut (σ' (β (w, x))) j (β (w, x))) := by
  have hτ : σ' (β (w, x)) = g r := by rw [hβg, hx]
  unfold ncAlong
  rw [extendCut_eq_cut_of_continuousOn hj hτ, hτ]

include hF' hβ hβg in
/-- The landing index of a cut along a family, at a point of the closure, is the same for every
family over the same map of strata. -/
lemma land_pt (w : W) {r r' : I} {j : ℕ} (hj : j < F'.ncut (g r)) {x : X}
    (hx : x ∈ closure (τ ⁻¹' {r})) (hxr : τ x = r') :
    ∃ m < F'.ncut (g r'), F'.extendCut (g r) j (β (w, x)) = F'.extendCut (g r') m (β (w, x)) ∧
      ∀ (η : W × X → X'), Continuous η → (∀ p, σ' (η p) = g (τ p.2)) →
        F'.extendCut (g r) j (η (w, x)) = F'.extendCut (g r') m (η (w, x)) := by
  have hb := mem_closure_of_family hβ hβg w hx
  have hbs : σ' (β (w, x)) = g r' := by rw [hβg, hxr]
  obtain ⟨m, hm, he, -⟩ := hF'.hasSingularLimits.extendCut_eq hj hb
  rw [hbs] at hm he
  refine ⟨m, hm, by rw [he, extendCut_eq_cut_of_continuousOn hm hbs], fun η hη hηg ↦ ?_⟩
  have hb' := mem_closure_of_family hη hηg w hx
  have hbs' : σ' (η (w, x)) = g r' := by rw [hηg, hxr]
  rw [hF'.1.extendCut_eq_of_eq hF'.hasSingularLimits hj hb hb' hbs hbs' hm he,
    extendCut_eq_cut_of_continuousOn hm hbs']

omit [TopologicalSpace W] in
include hF' hβg in
lemma ncut_pos_of_closure (w : W) {r : I} {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) :
    0 < F'.ncut (g r) := by
  obtain ⟨x', hx'⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  have := ncut_pos_of_family hF' hβg w x'
  rwa [show τ x' = r from hx'] at this

include hF' hβ hβg in
lemma land_zero_pt (w : W) {r r' : I} {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) (hxr : τ x = r') :
    F'.extendCut (g r) 0 (β (w, x)) = F'.extendCut (g r') 0 (β (w, x)) := by
  have hx' : x ∈ closure (τ ⁻¹' {r'}) := subset_closure (show x ∈ τ ⁻¹' {r'} from hxr)
  rw [extendCut_zero_eq_lo hF' (mem_closure_of_family hβ hβg w hx)
      (ncut_pos_of_closure hF' hβg w hx),
    extendCut_zero_eq_lo hF' (mem_closure_of_family hβ hβg w hx')
      (ncut_pos_of_closure hF' hβg w hx')]

include hF' hβ hβg in
lemma land_last_pt (w : W) {r r' : I} {x : X} (hx : x ∈ closure (τ ⁻¹' {r})) (hxr : τ x = r') :
    F'.extendCut (g r) (F'.ncut (g r) - 1) (β (w, x)) =
      F'.extendCut (g r') (F'.ncut (g r') - 1) (β (w, x)) := by
  have hx' : x ∈ closure (τ ⁻¹' {r'}) := subset_closure (show x ∈ τ ⁻¹' {r'} from hxr)
  rw [extendCut_last_eq_hi hF' (mem_closure_of_family hβ hβg w hx)
      (ncut_pos_of_closure hF' hβg w hx),
    extendCut_last_eq_hi hF' (mem_closure_of_family hβ hβg w hx')
      (ncut_pos_of_closure hF' hβg w hx')]

variable [Nonempty W]

/-- **The family of cut pairs of two families of pullbacks** of a closed 1-mesh bundle, over a
partial cellular model of the source base, with normalized heights. -/
def transportFamP : Interp.CutFam W P where
  A := A
  isLowerSet_A := hA
  n z := F'.ncut (g (M.ι z))
  f w z j v := M.ext (fun x ↦ F'.ncAlong β (g (M.ι z)) j (w, x)) v
  g w z j v := M.ext (fun x ↦ F'.ncAlong η (g (M.ι z)) j (w, x)) v
  n_pos z hz := by
    have := ncut_pos_of_family hF' hβg (Classical.arbitrary W) (M.pt hz)
    rwa [M.label_pt hz] at this
  continuousOn_f z hz j hj := M.continuousOn_ext₂ inter_subset_right
    ((continuousOn_ncAlong hF' hβ hβg hj).mono fun p hp ↦ by
      change p.2 ∈ closure _
      rw [M.closure_preimage_label hz]; exact hp.1)
  continuousOn_g z hz j hj := M.continuousOn_ext₂ inter_subset_right
    ((continuousOn_ncAlong hF' hη hηg hj).mono fun p hp ↦ by
      change p.2 ∈ closure _
      rw [M.closure_preimage_label hz]; exact hp.1)
  bdd_g z hz j hj _ := ⟨1, Eventually.of_forall fun w v hv ↦ by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hv.2
    rw [M.ext_apply]
    exact abs_ncAlong_le hF' hη hηg hj (p := (w, x))
      (by rw [M.closure_preimage_label hz]; exact hv.1)⟩
  f_lt w z hz i j hij hj v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
    have hτ : τ x = M.ι z := by rw [M.label]; exact congrArg _ hv
    rw [M.ext_apply, M.ext_apply, ncAlong_eq_cut hβg w hτ (hij.trans hj),
      ncAlong_eq_cut hβg w hτ hj, F'.nrm_lt_nrm]
    have hτ' : σ' (β (w, x)) = g (M.ι z) := by rw [hβg, hτ]
    exact F'.cut_lt _ hij (by rw [hτ']; exact hj)
  g_lt w z hz i j hij hj v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf ((show OrdReal.leastVertex v = z from hv) ▸ hz)
    have hτ : τ x = M.ι z := by rw [M.label]; exact congrArg _ hv
    rw [M.ext_apply, M.ext_apply, ncAlong_eq_cut hηg w hτ (hij.trans hj),
      ncAlong_eq_cut hηg w hτ hj, F'.nrm_lt_nrm]
    have hτ' : σ' (η (w, x)) = g (M.ι z) := by rw [hηg, hτ]
    exact F'.cut_lt _ hij (by rw [hτ']; exact hj)
  land w z hz j hj v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hv.2
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv.1
    obtain ⟨m, hm, h₁, h₂⟩ := land_pt hF' hβ hβg w hj hx (M.label x)
    refine ⟨m, hm, ?_, ?_⟩
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [h₁]
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [h₂ η hη hηg]
  land_zero w z hz v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hv.2
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv.1
    refine ⟨?_, ?_⟩
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [land_zero_pt hF' hβ hβg w hx (M.label x)]
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [land_zero_pt hF' hη hηg w hx (M.label x)]
  land_last w z hz v hv := by
    obtain ⟨x, rfl⟩ := M.exists_eq_of_cellsOf hv.2
    have hx : x ∈ closure (τ ⁻¹' {M.ι z}) := by rw [M.closure_preimage_label hz]; exact hv.1
    refine ⟨?_, ?_⟩
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [land_last_pt hF' hβ hβg w hx (M.label x)]
    · rw [M.ext_apply, M.ext_apply]
      unfold ncAlong
      rw [land_last_pt hF' hη hηg w hx (M.label x)]

variable [Fintype P] [DecidableEq P]

/-- **The transport of fibres** of a closed bundle `F'` from `β (w, x)` to `η (w, x)`. -/
def transportP (p : W × X) (y : ℝ) : ℝ :=
  F'.dnm (η p) (((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).G (M.φ p.2)
    (F'.nrm (β p) y))

lemma continuous_transportP :
    Continuous fun q : (W × X) × ℝ ↦ transportP hF' hA M hβ hη hβg hηg q.1 q.2 := by
  have hG := (transportFamP hF' hA M hβ hη hβg hηg).continuousOn_Gp
  have hin : Continuous fun q : (W × X) × ℝ ↦
      ((q.1.1, M.φ q.1.2), F'.nrm (β q.1) q.2) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (M.isEmbedding.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
      ((F'.continuous_nrm hF'.1.continuous_lo hF'.1.continuous_hi).comp
        ((hβ.comp continuous_fst).prodMk continuous_snd))
  have hG' := hG.comp_continuous hin fun q ↦ by
    change OrdReal.leastVertex (M.φ q.1.2) ∈ A
    exact M.leastVertex_mem q.1.2
  exact (F'.continuous_dnm hF'.1.continuous_lo hF'.1.continuous_hi).comp
    ((hη.comp continuous_fst).prodMk hG')

omit [Fintype P] [DecidableEq P] in
lemma transportFamP_f (p : W × X) {i : ℕ} (hi : i < F'.ncut (σ' (β p))) :
    ((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).f (OrdReal.leastVertex (M.φ p.2)) i
      (M.φ p.2) = F'.nrm (β p) (F'.cut (σ' (β p)) i (β p)) := by
  change M.ext (fun x ↦ F'.ncAlong β (g (M.ι (OrdReal.leastVertex (M.φ p.2)))) i (p.1, x))
    (M.φ p.2) = _
  rw [M.ext_apply]
  have hτ : τ p.2 = M.ι (OrdReal.leastVertex (M.φ p.2)) := M.label p.2
  have hi' : i < F'.ncut (g (M.ι (OrdReal.leastVertex (M.φ p.2)))) := by
    rwa [hβg, hτ] at hi
  exact ncAlong_eq_cut hβg p.1 hτ hi'

omit [Fintype P] [DecidableEq P] in
lemma transportFamP_g (p : W × X) {i : ℕ} (hi : i < F'.ncut (σ' (η p))) :
    ((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).g (OrdReal.leastVertex (M.φ p.2)) i
      (M.φ p.2) = F'.nrm (η p) (F'.cut (σ' (η p)) i (η p)) := by
  change M.ext (fun x ↦ F'.ncAlong η (g (M.ι (OrdReal.leastVertex (M.φ p.2)))) i (p.1, x))
    (M.φ p.2) = _
  rw [M.ext_apply]
  have hτ : τ p.2 = M.ι (OrdReal.leastVertex (M.φ p.2)) := M.label p.2
  have hi' : i < F'.ncut (g (M.ι (OrdReal.leastVertex (M.φ p.2)))) := by
    rwa [hηg, hτ] at hi
  exact ncAlong_eq_cut hηg p.1 hτ hi'

omit [Fintype P] [DecidableEq P] in
lemma transportFamP_n (p : W × X) :
    ((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).n (OrdReal.leastVertex (M.φ p.2)) =
      F'.ncut (σ' (β p)) := by
  change F'.ncut (g _) = _
  rw [← M.label p.2, hβg p]

omit [Fintype P] [DecidableEq P] in
lemma mem_dualCell_φ (x : X) : M.φ x ∈ dualCell (OrdReal.leastVertex (M.φ x)) := rfl

omit [Fintype P] [DecidableEq P] in
/-- The normalized fibre over `β p` is the interval between the first and last normalized cuts. -/
lemma nrm_mem_transportFamP (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    F'.nrm (β p) y ∈
      Icc (((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).f
        (OrdReal.leastVertex (M.φ p.2)) 0 (M.φ p.2))
      (((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).f (OrdReal.leastVertex (M.φ p.2))
        (((transportFamP hF' hA M hβ hη hβg hηg).slice p.1).n
          (OrdReal.leastVertex (M.φ p.2)) - 1) (M.φ p.2)) := by
  have hpos := (F'.lo_cut (β p) (hF'.2 _).1).1
  rw [transportFamP_n, transportFamP_f hF' hA M hβ hη hβg hηg p hpos,
    transportFamP_f hF' hA M hβ hη hβg hηg p (by omega),
    (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2]
  rw [closedSupp hF'] at hy
  exact ⟨F'.nrm_le_nrm.2 hy.1, F'.nrm_le_nrm.2 hy.2⟩

/-- The transport maps fibres to fibres. -/
lemma transportP_mem (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    transportP hF' hA M hβ hη hβg hηg p y ∈ F'.supp (η p) := by
  set D := (transportFamP hF' hA M hβ hη hβg hηg).slice p.1
  have hc := M.leastVertex_mem p.2
  have hm := D.G_mem_Icc hc (mem_dualCell_φ M p.2)
    (nrm_mem_transportFamP hF' hA M hβ hη hβg hηg p hy)
  have hk := ncut_eq_of_family (F' := F') hβg hηg p
  have hpos := (F'.lo_cut (η p) (hF'.2 _).1).1
  have hn := transportFamP_n hF' hA M hβ hη hβg hηg p
  rw [hn, transportFamP_g hF' hA M hβ hη hβg hηg p hpos,
    transportFamP_g hF' hA M hβ hη hβg hηg p (by rw [hk]; omega), ← hk,
    (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2] at hm
  rw [closedSupp hF']
  refine ⟨?_, ?_⟩
  · rw [← F'.dnm_nrm (η p) (F'.lo (η p))]
    exact F'.dnm_le_dnm.2 hm.1
  · rw [← F'.dnm_nrm (η p) (F'.hi (η p))]
    exact F'.dnm_le_dnm.2 hm.2

/-- **The transport keeps heights.** -/
lemma height_transportP (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    F'.height (η p) (transportP hF' hA M hβ hη hβg hηg p y) = F'.height (β p) y := by
  set D := (transportFamP hF' hA M hβ hη hβg hηg).slice p.1
  have hc := M.leastVertex_mem p.2
  have hy' := nrm_mem_transportFamP hF' hA M hβ hη hβg hηg p hy
  have hk := ncut_eq_of_family (F' := F') hβg hηg p
  have hn := transportFamP_n hF' hA M hβ hη hβg hηg p
  refine (height_eq_of_cmp' hk.symm (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · unfold transportP
    rw [F'.lt_dnm_iff, ← transportFamP_g hF' hA M hβ hη hβg hηg p (by rw [hk]; exact hi),
      ← (D.lt_iff_lt_G (Interp.CutFam.slice_gStrict _ _) hc (mem_dualCell_φ M p.2) hy'
        (by rw [hn]; exact hi)),
      transportFamP_f hF' hA M hβ hη hβg hηg p hi, F'.nrm_lt_nrm]
  · unfold transportP
    rw [F'.eq_dnm_iff, ← transportFamP_g hF' hA M hβ hη hβg hηg p (by rw [hk]; exact hi),
      ← (D.eq_iff_eq_G (Interp.CutFam.slice_gStrict _ _) hc (mem_dualCell_φ M p.2) hy'
        (by rw [hn]; exact hi)),
      transportFamP_f hF' hA M hβ hη hβg hηg p hi, F'.nrm_inj]

/-- **The transport is strictly monotone on fibres.** -/
lemma transportP_strictMono (p : W × X) {y y' : ℝ} (hy : y ∈ F'.supp (β p))
    (hy' : y' ∈ F'.supp (β p)) (hlt : y < y') :
    transportP hF' hA M hβ hη hβg hηg p y < transportP hF' hA M hβ hη hβg hηg p y' := by
  unfold transportP
  rw [F'.dnm_lt_dnm]
  exact Interp.CutPair.strictMonoOn_G _ ((transportFamP hF' hA M hβ hη hβg hηg).slice_gStrict p.1)
    (M.leastVertex_mem p.2)
    (mem_dualCell_φ M p.2)
    (nrm_mem_transportFamP hF' hA M hβ hη hβg hηg p hy)
    (nrm_mem_transportFamP hF' hA M hβ hη hβg hηg p hy') (F'.nrm_lt_nrm.2 hlt)

/-- **The transport is the identity where the two families agree** (DD Obs 4.93). -/
lemma transportP_eq_self {w : W} (hw : ∀ x, β (w, x) = η (w, x)) (x : X) {y : ℝ}
    (hy : y ∈ F'.supp (β (w, x))) : transportP hF' hA M hβ hη hβg hηg (w, x) y = y := by
  have hfg : ((transportFamP hF' hA M hβ hη hβg hηg).slice w).f =
      ((transportFamP hF' hA M hβ hη hβg hηg).slice w).g := by
    funext z j v
    change M.ext (fun x ↦ F'.ncAlong β _ j (w, x)) v = M.ext (fun x ↦ F'.ncAlong η _ j (w, x)) v
    unfold ncAlong
    simp only [hw]
  unfold transportP
  rw [Interp.CutPair.G_eq_id _ hfg (M.leastVertex_mem x)
    (nrm_mem_transportFamP hF' hA M hβ hη hβg hηg (w, x) hy), ← hw x, F'.dnm_nrm]

/-- **The transport is onto the target fibre.** -/
lemma exists_transportP_eq (p : W × X) {y' : ℝ} (hy' : y' ∈ F'.supp (η p)) :
    ∃ y ∈ F'.supp (β p), transportP hF' hA M hβ hη hβg hηg p y = y' := by
  set D := (transportFamP hF' hA M hβ hη hβg hηg).slice p.1
  have hc := M.leastVertex_mem p.2
  have hk := ncut_eq_of_family (F' := F') hβg hηg p
  have hpos := (F'.lo_cut (η p) (hF'.2 _).1).1
  have hposβ := (F'.lo_cut (β p) (hF'.2 _).1).1
  have hn := transportFamP_n hF' hA M hβ hη hβg hηg p
  have hm : F'.nrm (η p) y' ∈ Icc (D.g (OrdReal.leastVertex (M.φ p.2)) 0 (M.φ p.2))
      (D.g (OrdReal.leastVertex (M.φ p.2)) (D.n (OrdReal.leastVertex (M.φ p.2)) - 1)
        (M.φ p.2)) := by
    rw [hn, transportFamP_g hF' hA M hβ hη hβg hηg p hpos,
      transportFamP_g hF' hA M hβ hη hβg hηg p (by rw [hk]; omega), ← hk,
      (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2]
    rw [closedSupp hF'] at hy'
    exact ⟨F'.nrm_le_nrm.2 hy'.1, F'.nrm_le_nrm.2 hy'.2⟩
  obtain ⟨t, ht, hGt⟩ := D.exists_G_eq hc (mem_dualCell_φ M p.2) hm
  rw [hn, transportFamP_f hF' hA M hβ hη hβg hηg p hposβ,
    transportFamP_f hF' hA M hβ hη hβg hηg p (by omega),
    (F'.lo_cut _ (hF'.2 _).1).2, (F'.hi_cut _ (hF'.2 _).2).2] at ht
  refine ⟨F'.dnm (β p) t, ?_, ?_⟩
  · rw [closedSupp hF']
    refine ⟨?_, ?_⟩
    · rw [← F'.dnm_nrm (β p) (F'.lo (β p))]
      exact F'.dnm_le_dnm.2 ht.1
    · rw [← F'.dnm_nrm (β p) (F'.hi (β p))]
      exact F'.dnm_le_dnm.2 ht.2
  · unfold transportP
    rw [F'.nrm_dnm]
    change F'.dnm (η p) (D.G (M.φ p.2) t) = y'
    rw [hGt, F'.dnm_nrm]

end TransportP

/-! ### Transport into a bundle with singular limits, through its compactification -/

section TransportO

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u'} [TopologicalSpace X'] {I' : Type v'} {σ' : X' → I'}
  {F' : MeshFamily σ'} (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits)
  {P : Type w} [PartialOrder P] [Fintype P] [DecidableEq P] {A : Set P} (hA : IsLowerSet A)
  (M : PCellModel τ P A) {W : Type w'} [TopologicalSpace W] [Nonempty W]
  {β η : W × X → X'} (hβ : Continuous β) (hη : Continuous η) {g : I → I'}
  (hβg : ∀ p, σ' (β p) = g (τ p.2)) (hηg : ∀ p, σ' (η p) = g (τ p.2))

/-- **The transport of fibres of a 1-mesh bundle with singular limits** from `β (w, x)` to
`η (w, x)`, in its compactification. -/
def transportO (p : W × X) (y : ℝ) : ℝ :=
  transportP (hB'.compact hL').1 hA M hβ hη hβg hηg p y

lemma continuous_transportO :
    Continuous fun q : (W × X) × ℝ ↦ transportO hB' hL' hA M hβ hη hβg hηg q.1 q.2 :=
  continuous_transportP _ hA M hβ hη hβg hηg

omit [Fintype P] [DecidableEq P] [Nonempty W] in
lemma mem_supp_compact {b : X'} {y : ℝ} (hy : y ∈ F'.supp b) : y ∈ F'.compact.supp b :=
  mem_total_compact (F := F') (p := (b, y)) |>.2 ⟨F'.lo_le_of_mem hy, F'.le_hi_of_mem hy⟩

/-- The transport maps fibres to fibres and keeps heights. -/
lemma transportO_mem (p : W × X) {y : ℝ} (hy : y ∈ F'.supp (β p)) :
    transportO hB' hL' hA M hβ hη hβg hηg p y ∈ F'.supp (η p) ∧
      F'.height (η p) (transportO hB' hL' hA M hβ hη hβg hηg p y) = F'.height (β p) y := by
  have hc := (hB'.compact hL').1
  have hyc := mem_supp_compact hy
  have hm := transportP_mem hc hA M hβ hη hβg hηg p hyc
  have hh := height_transportP hc hA M hβ hη hβg hηg p hyc
  have hs : σ' (η p) = σ' (β p) := by rw [hβg, hηg]
  rw [compact_height hy] at hh
  have hle := F'.height_le_two_ncut (β p) y
  have hmem : (η p, transportO hB' hL' hA M hβ hη hβg hηg p y) ∈ F'.total := by
    refine mem_total_of_compact_height_mixed hm ?_ ?_
    · change 2 * F'.loNew (σ' (η p)) ≤
        F'.compact.height (η p) (transportP hc hA M hβ hη hβg hηg p y)
      rw [hh, hs]; omega
    · change F'.compact.height (η p) (transportP hc hA M hβ hη hβg hηg p y) +
        2 * F'.hiNew (σ' (η p)) ≤ 2 * F'.compact.ncut (σ' (η p))
      rw [hh, hs, compact_ncut]; omega
  refine ⟨hmem, ?_⟩
  have := compact_height (F := F') (b := η p) (y := transportO hB' hL' hA M hβ hη hβg hηg p y) hmem
  change F'.compact.height (η p) (transportP hc hA M hβ hη hβg hηg p y) = _ at this
  rw [hh, hs] at this
  omega

lemma transportO_strictMono (p : W × X) {y y' : ℝ} (hy : y ∈ F'.supp (β p))
    (hy' : y' ∈ F'.supp (β p)) (hlt : y < y') :
    transportO hB' hL' hA M hβ hη hβg hηg p y < transportO hB' hL' hA M hβ hη hβg hηg p y' :=
  transportP_strictMono _ hA M hβ hη hβg hηg p (mem_supp_compact hy) (mem_supp_compact hy') hlt

lemma transportO_eq_self {w : W} (hw : ∀ x, β (w, x) = η (w, x)) (x : X) {y : ℝ}
    (hy : y ∈ F'.supp (β (w, x))) : transportO hB' hL' hA M hβ hη hβg hηg (w, x) y = y :=
  transportP_eq_self _ hA M hβ hη hβg hηg hw x (mem_supp_compact hy)

/-- **The transport is onto the target fibre.** -/
lemma exists_transportO_eq (p : W × X) {y' : ℝ} (hy' : y' ∈ F'.supp (η p)) :
    ∃ y ∈ F'.supp (β p), transportO hB' hL' hA M hβ hη hβg hηg p y = y' := by
  have hc := (hB'.compact hL').1
  obtain ⟨y, hy, he⟩ := exists_transportP_eq hc hA M hβ hη hβg hηg p (mem_supp_compact hy')
  refine ⟨y, ?_, he⟩
  have hh := height_transportP hc hA M hβ hη hβg hηg p hy
  rw [he, compact_height hy'] at hh
  have hs : σ' (η p) = σ' (β p) := by rw [hβg, hηg]
  have hle := F'.height_le_two_ncut (η p) y'
  refine mem_total_of_compact_height_mixed (q := (β p, y)) hy ?_ ?_
  · change 2 * F'.loNew (σ' (β p)) ≤ F'.compact.height (β p) y
    rw [← hh, ← hs]; omega
  · change F'.compact.height (β p) y + 2 * F'.hiNew (σ' (β p)) ≤ 2 * F'.compact.ncut (σ' (β p))
    rw [← hh, ← hs, compact_ncut]; omega

end TransportO

section TransportHomO

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} {F : MeshFamily σ}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {F' : MeshFamily σ'}
  (hB' : F'.IsBundle) (hL' : F'.HasSingularLimits) {P : Type w} [PartialOrder P] [Fintype P]
  [DecidableEq P] {A : Set P} (hA : IsLowerSet A) (M : PCellModel σ P A)
  {W : Type w'} [TopologicalSpace W] [Nonempty W]
  {β η : W × B → B'} (hβ : Continuous β) (hη : Continuous η) {g : S → S'}
  (hβg : ∀ p, σ' (β p) = g (σ p.2)) (hηg : ∀ p, σ' (η p) = g (σ p.2))
  {f f' : W → StratMap σ σ'} (hf : ∀ w b, (f w).toFun b = β (w, b))
  (hf' : ∀ w b, (f' w).toFun b = η (w, b)) (d : ∀ w, Hom F F' (f w))

/-- **The transport of a family of maps of 1-mesh families** into a 1-mesh bundle `F'` with
singular limits, from the base maps `β (w, -)` to the base maps `η (w, -)` over the same map of
strata, over a partial cellular model of the source base. -/
def Hom.transportO (w : W) : Hom F F' (f' w) where
  toFun q := ⟨(η (w, q.1.1),
      MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2),
    (MeshFamily.transportO_mem hB' hL' hA M hβ hη hβg hηg (w, q.1.1)
      (mem_supp_of_family hf d w q)).1⟩
  continuous := by
    refine Continuous.subtype_mk ?_ _
    have hq : Continuous fun q : F.total ↦ q.1.1 := continuous_fst.comp continuous_subtypeVal
    exact (hη.comp (Continuous.prodMk_right w |>.comp hq)).prodMk
      ((MeshFamily.continuous_transportO hB' hL' hA M hβ hη hβg hηg).comp
        (((Continuous.prodMk_right w).comp hq).prodMk
          (continuous_snd.comp (continuous_subtypeVal.comp (d w).continuous))))
  lab := (d w).lab
  comm q := by
    rw [← (d w).comm]
    refine Prod.ext ?_ ?_
    · change σ' (η (w, q.1.1)) = σ' ((d w).toFun q).1.1
      rw [(d w).fst, hf, hβg, hηg]
    · change F'.height (η (w, q.1.1)) _ = F'.height ((d w).toFun q).1.1 ((d w).toFun q).1.2
      rw [(MeshFamily.transportO_mem hB' hL' hA M hβ hη hβg hηg (w, q.1.1)
        (mem_supp_of_family hf d w q)).2, (d w).fst, hf]
  fst q := (hf' w q.1.1).symm
  mono p q hpq h := by
    change MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 ≤
      MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
    rw [← hpq]
    have hp := mem_supp_of_family hf d w p
    have hq := mem_supp_of_family hf d w q
    rw [← hpq] at hq
    rcases ((d w).mono p q hpq h).lt_or_eq with hlt | heq
    · exact (MeshFamily.transportO_strictMono hB' hL' hA M hβ hη hβg hηg _ hp hq hlt).le
    · rw [heq]

/-- The transport keeps the strata of images. -/
lemma Hom.tot_transportO (w : W) (q : F.total) :
    F'.tot ((Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).toFun q) =
      F'.tot ((d w).toFun q) := by
  rw [(Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).comm, (d w).comm]
  rfl

/-- **The transport is continuous in the parameter**, jointly. -/
lemma Hom.continuous_transportO (hd : Continuous fun p : W × F.total ↦ (d p.1).toFun p.2) :
    Continuous fun p : W × F.total ↦
      (Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d p.1).toFun p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hq : Continuous fun p : W × F.total ↦ (p.1, p.2.1.1) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
  exact (hη.comp hq).prodMk ((MeshFamily.continuous_transportO hB' hL' hA M hβ hη hβg hηg).comp
    (hq.prodMk (continuous_snd.comp (continuous_subtypeVal.comp hd))))

/-- **The transport changes nothing where the two families of base maps agree.** -/
lemma Hom.transportO_eq {w : W} (hw : ∀ b, β (w, b) = η (w, b)) (q : F.total) :
    (Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).toFun q = (d w).toFun q := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change η (w, q.1.1) = ((d w).toFun q).1.1
    rw [(d w).fst, hf, hw]
  · exact MeshFamily.transportO_eq_self hB' hL' hA M hβ hη hβg hηg hw q.1.1
      (mem_supp_of_family hf d w q)

/-- The transport of maps strictly increasing on fibres is strictly increasing on fibres. -/
lemma Hom.fibStrictMono_transportO (hd : ∀ w, (d w).FibStrictMono) (w : W) :
    (Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).FibStrictMono := fun p q hpq h ↦ by
  change MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 <
    MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
  rw [← hpq]
  have hp := mem_supp_of_family hf d w p
  have hq := mem_supp_of_family hf d w q
  rw [← hpq] at hq
  exact MeshFamily.transportO_strictMono hB' hL' hA M hβ hη hβg hηg _ hp hq (hd w p q hpq h)

/-- The transport of maps strictly increasing on the interval strata they do not collapse is
such a map. -/
lemma Hom.intvStrict_transportO (hd : ∀ w, (d w).IntvStrict) (w : W) :
    (Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).IntvStrict := fun p q hpq ht hs h ↦ by
  rw [Hom.tot_transportO] at hs
  change MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 <
    MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, q.1.1) ((d w).toFun q).1.2
  rw [← hpq]
  have hp := mem_supp_of_family hf d w p
  have hq := mem_supp_of_family hf d w q
  rw [← hpq] at hq
  exact MeshFamily.transportO_strictMono hB' hL' hA M hβ hη hβg hηg _ hp hq
    (hd w p q hpq ht hs h)

/-- The transport of maps surjective on fibres is surjective on fibres. -/
lemma Hom.fibSurj_transportO (hd : ∀ w, (d w).FibSurj) (w : W) :
    (Hom.transportO hB' hL' hA M hβ hη hβg hηg hf hf' d w).FibSurj := by
  intro b q hq
  rw [hf'] at hq
  have hy : q.1.2 ∈ F'.supp (η (w, b)) := by rw [← hq]; exact q.2
  obtain ⟨y, hy, he⟩ := MeshFamily.exists_transportO_eq hB' hL' hA M hβ hη hβg hηg (w, b) hy
  obtain ⟨p, hpb, hpq⟩ := hd w b ⟨(β (w, b), y), hy⟩ (hf w b).symm
  refine ⟨p, hpb, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change η (w, p.1.1) = q.1.1
    rw [hpb, hq]
  · change MeshFamily.transportO hB' hL' hA M hβ hη hβg hηg (w, p.1.1) ((d w).toFun p).1.2 = q.1.2
    rw [hpq, hpb]
    exact he

end TransportHomO

end MeshFamily

/-! ### Lifting homotopies of base maps into towers with singular limits -/

namespace MeshTower

/-- The source tower has **partial cellular models of its bases by lower sets**: of the base of
the bottom stage, and of the total space of every stage below the top. -/
def HasPCells : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, _, σ, ⟨_, T⟩ => (∃ (P : Type w) (_ : PartialOrder P) (_ : Fintype P)
      (_ : DecidableEq P) (A : Set P), IsLowerSet A ∧ Nonempty (PCellModel σ P A)) ∧ HasPCells T

/-- **Lifting homotopies of base maps into mesh bundle towers with singular limits** (DD Prop
4.102, in families), out of towers with partial cellular models of their bases.
Let `h x` be a continuous family of maps of mesh towers over base maps `β (x, -)`, all sending
every point to the same stratum, and `Φ` a homotopy of families of base maps over the same map of
strata, from `β` to the constant family at `β (x₀, -)`. Then `h` lifts to a continuous family of
maps over `Φ`, from `h` to the constant family at `h x₀`, sending every point to the same stratum.

At each stage the map is transported along `Φ` from both ends (`MeshFamily.Hom.transportO`), and
the two transports are combined fibrewise with the time as weight (`MeshFamily.Hom.mix`); the
upper stages are lifted along the resulting homotopy of their base maps. 
**Based form**: on the points `x` of a set `Q` where `h x` agrees with `h x₀` and `Φ` is
constantly `β (x₀, -)`, the lift is constantly `h x₀` (both transports are the identity there, and
mixing equal maps changes nothing). **Bijectivity, surjectivity, interval strata**: if every
`h x` is bijective (surjective) on fibres, or strictly increasing on the interval strata it does not
collapse, so is every lift. -/
theorem exists_liftP_rel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.HasPCells.{u, v, w} → T'.IsBundleTower →
    T'.HasSingularLimits →
    {X : Type w'} → [TopologicalSpace X] → (x₀ : X) → {f : X → StratMap σ σ'} →
    (β : X × B → B') → Continuous β → (∀ x b, (f x).toFun b = β (x, b)) → {g : S → S'} →
    (∀ p, σ' (β p) = g (σ p.2)) → (h : ∀ x, T.Hom T' (f x)) → Hom.IsContFam h →
    (∀ x, (h x).SameLab (h x₀)) → {f' : X × unitInterval → StratMap σ σ'} →
    (Φ : (X × unitInterval) × B → B') → Continuous Φ → (∀ p b, (f' p).toFun b = Φ (p, b)) →
    (∀ p, σ' (Φ p) = g (σ p.2)) → (∀ x b, Φ ((x, 0), b) = β (x, b)) →
    (∀ x b, Φ ((x, 1), b) = β (x₀, b)) →
    (Q : X → Prop) → (∀ x, Q x → (h x).Agree (h x₀)) →
    (∀ x, Q x → ∀ t b, Φ ((x, t), b) = β (x₀, b)) →
    ∃ H : ∀ p, T.Hom T' (f' p), Hom.IsContFam H ∧ (∀ p, (H p).SameLab (h x₀)) ∧
      (∀ x, (H (x, 0)).Agree (h x)) ∧ (∀ x, (H (x, 1)).Agree (h x₀)) ∧
      (∀ x, Q x → ∀ t, (H (x, t)).Agree (h x₀)) ∧
      ((∀ x, (h x).IsFibBij) → ∀ p, (H p).IsFibBij) ∧
      ((∀ x, (h x).IsFibSurj) → ∀ p, (H p).IsFibSurj) ∧
      ((∀ x, (h x).IsIntvStrict) → ∀ p, (H p).IsIntvStrict)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _ =>
    ⟨fun _ ↦ PUnit.unit, trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial,
      fun _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | _ + 1, B, _, _, _, B', _, _, _, ⟨F, T⟩, ⟨F', T'⟩, ⟨⟨P, _, _, _, A, hA, ⟨M⟩⟩, hT⟩, ⟨hB', hBT'⟩,
    ⟨hL', hLT'⟩, X, _,
    x₀, f, β, hβ, hfβ, g, hβg, h, ⟨hc, hk⟩, hl, f', Φ, hΦ, hfΦ, hΦg, h0, h1, Q, hQh, hQΦ => by
    have : Nonempty (X × unitInterval) := ⟨(x₀, 0)⟩
    have hl1 : ∀ x q, F'.tot ((Sigma.fst (h x)).toFun q) = F'.tot ((Sigma.fst (h x₀)).toFun q) :=
      fun x ↦ (hl x).1
    -- the transports from both ends
    have hβ' : Continuous fun p : (X × unitInterval) × B ↦ β (p.1.1, p.2) :=
      hβ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hβ'' : Continuous fun p : (X × unitInterval) × B ↦ β (x₀, p.2) :=
      hβ.comp (continuous_const.prodMk continuous_snd)
    set c' := MeshFamily.Hom.transportO hB' hL' hA M hβ' hΦ (fun p ↦ hβg (p.1.1, p.2)) hΦg
      (f := fun w ↦ f w.1) (fun w b ↦ hfβ w.1 b) hfΦ (fun w ↦ Sigma.fst (h w.1))
    set c'' := MeshFamily.Hom.transportO hB' hL' hA M hβ'' hΦ (fun p ↦ hβg (x₀, p.2)) hΦg
      (f := fun _ ↦ f x₀) (fun _ b ↦ hfβ x₀ b) hfΦ (fun _ ↦ Sigma.fst (h x₀))
    have hlab : ∀ w q, F'.tot ((c' w).toFun q) = F'.tot ((c'' w).toFun q) := by
      intro w q
      rw [MeshFamily.Hom.tot_transportO, MeshFamily.Hom.tot_transportO]
      exact hl1 w.1 q
    -- their fibrewise combination
    set c : ∀ w, MeshFamily.Hom F F' (f' w) := fun w ↦ (c' w).mix (c'' w) (hlab w) w.2
    have hc' : Continuous fun p : (X × unitInterval) × F.total ↦ (c' p.1).toFun p.2 :=
      MeshFamily.Hom.continuous_transportO _ _ _ _ _ _ _ _ _ _ _
        (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    have hc'' : Continuous fun p : (X × unitInterval) × F.total ↦ (c'' p.1).toFun p.2 :=
      MeshFamily.Hom.continuous_transportO _ _ _ _ _ _ _ _ _ _ _
        ((Sigma.fst (h x₀)).continuous.comp continuous_snd)
    have hcc : Continuous fun p : (X × unitInterval) × F.total ↦ (c p.1).toFun p.2 := by
      refine Continuous.subtype_mk ?_ _
      have e₁ : Continuous fun p : (X × unitInterval) × F.total ↦
          (((c' p.1).toFun p.2 : F'.total) : B' × ℝ) := continuous_subtypeVal.comp hc'
      have e₂ : Continuous fun p : (X × unitInterval) × F.total ↦
          (((c'' p.1).toFun p.2 : F'.total) : B' × ℝ) := continuous_subtypeVal.comp hc''
      have ht : Continuous fun p : (X × unitInterval) × F.total ↦ ((p.1.2 : unitInterval) : ℝ) :=
        continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
      exact (continuous_fst.comp e₁).prodMk (((continuous_const.sub ht).mul
        (continuous_snd.comp e₁)).add (ht.mul (continuous_snd.comp e₂)))
    have hc0 : ∀ x q, (c (x, 0)).toFun q = (Sigma.fst (h x)).toFun q := by
      intro x q
      change ((c' (x, 0)).mix (c'' (x, 0)) (hlab (x, 0)) 0).toFun q = _
      rw [MeshFamily.Hom.mix_zero]
      exact MeshFamily.Hom.transportO_eq _ _ _ _ _ _ _ _ _ _ _ (fun b ↦ (h0 x b).symm) q
    have hc1 : ∀ x q, (c (x, 1)).toFun q = (Sigma.fst (h x₀)).toFun q := by
      intro x q
      change ((c' (x, 1)).mix (c'' (x, 1)) (hlab (x, 1)) 1).toFun q = _
      rw [MeshFamily.Hom.mix_one]
      exact MeshFamily.Hom.transportO_eq _ _ _ _ _ _ _ _ _ _ _ (fun b ↦ (h1 x b).symm) q
    have htot : ∀ w q, F'.tot ((c w).toFun q) = F'.tot ((Sigma.fst (h x₀)).toFun q) := by
      intro w q
      change F'.tot (((c' w).mix (c'' w) (hlab w) w.2).toFun q) = _
      rw [MeshFamily.Hom.tot_mix, MeshFamily.Hom.tot_transportO]
      exact hl1 w.1 q
    have hQc : ∀ x, Q x → ∀ t q, (c (x, t)).toFun q = (Sigma.fst (h x₀)).toFun q := by
      intro x hx t q
      have e₂ : (c'' (x, t)).toFun q = (Sigma.fst (h x₀)).toFun q :=
        MeshFamily.Hom.transportO_eq _ _ _ _ _ _ _ _ _ _ _ (fun b ↦ (hQΦ x hx t b).symm) q
      have e₁' : (c' (x, t)).toFun q = (Sigma.fst (h x)).toFun q :=
        MeshFamily.Hom.transportO_eq (w := (x, t)) _ _ _ _ _ _ _ _ _ _ _
          (fun b ↦ ((h0 x b).symm.trans (hQΦ x hx 0 b)).trans (hQΦ x hx t b).symm) q
      have e₁ : (c' (x, t)).toFun q = (c'' (x, t)).toFun q :=
        (e₁'.trans ((hQh x hx).1 q)).trans e₂.symm
      change ((c' (x, t)).mix (c'' (x, t)) (hlab (x, t)) t).toFun q = _
      rw [MeshFamily.Hom.mix_of_eq _ _ _ _ e₁, e₂]
    -- the upper stages, over the homotopy `c` of their base maps
    obtain ⟨K, hK, hKl, hK0, hK1, hKQ, hKB, hKS, hKI⟩ := exists_liftP_rel hT hBT' hLT' x₀
      (f := fun x ↦ (Sigma.fst (h x)).toStratMap) (fun p ↦ (Sigma.fst (h p.1)).toFun p.2) hc
      (fun _ _ ↦ rfl) (g := (Sigma.fst (h x₀)).lab)
      (fun p ↦ by rw [hl1]; exact (Sigma.fst (h x₀)).comm p.2) (fun x ↦ Sigma.snd (h x)) hk
      (fun x ↦ (hl x).2) (f' := fun p ↦ (c p).toStratMap) (fun p ↦ (c p.1).toFun p.2) hcc
      (fun _ _ ↦ rfl) (fun p ↦ by rw [htot]; exact (Sigma.fst (h x₀)).comm p.2)
      hc0 hc1 Q (fun x hx ↦ (hQh x hx).2) hQc
    -- surjectivity and bijectivity on fibres are kept
    have hcs : (∀ x, (Sigma.fst (h x)).FibSurj) → ∀ w, (c w).FibSurj := fun hb w ↦
      MeshFamily.Hom.FibSurj.mix
        (MeshFamily.Hom.fibSurj_transportO _ _ _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w)
        (MeshFamily.Hom.fibSurj_transportO _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w) (hlab w) w.2
    have hcm : (∀ x, (Sigma.fst (h x)).FibStrictMono) → ∀ w, (c w).FibStrictMono := fun hb w ↦
      (MeshFamily.Hom.fibStrictMono_transportO _ _ _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w).mix
        (MeshFamily.Hom.fibStrictMono_transportO _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w)
        (hlab w) w.2
    have hci : (∀ x, (Sigma.fst (h x)).IntvStrict) → ∀ w, (c w).IntvStrict := fun hb w ↦
      (MeshFamily.Hom.intvStrict_transportO _ _ _ _ _ _ _ _ _ _ _ (fun w ↦ hb w.1) w).mix
        (MeshFamily.Hom.intvStrict_transportO _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ hb x₀) w)
        (hlab w) w.2
    exact ⟨fun p ↦ ⟨c p, K p⟩, ⟨hcc, hK⟩, fun p ↦ ⟨htot p, hKl p⟩, fun x ↦ ⟨hc0 x, hK0 x⟩,
      fun x ↦ ⟨hc1 x, hK1 x⟩, fun x hx t ↦ ⟨hQc x hx t, hKQ x hx t⟩,
      fun hb p ↦ ⟨hcm (fun x ↦ (hb x).1) p, hcs (fun x ↦ (hb x).2.1) p,
        hKB (fun x ↦ (hb x).2.2) p⟩,
      fun hb p ↦ ⟨hcs (fun x ↦ (hb x).1) p, hKS (fun x ↦ (hb x).2) p⟩,
      fun hb p ↦ ⟨hci (fun x ↦ (hb x).1) p, hKI (fun x ↦ (hb x).2) p⟩⟩

/-- `exists_liftP_rel` without the based part. -/
theorem exists_liftP {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'} {T : MeshTower n σ}
    {T' : MeshTower n σ'} (hC : T.HasPCells.{u, v, w}) (hB' : T'.IsBundleTower)
    (hL' : T'.HasSingularLimits)
    {X : Type w'} [TopologicalSpace X] (x₀ : X) {f : X → StratMap σ σ'} (β : X × B → B')
    (hβ : Continuous β) (hfβ : ∀ x b, (f x).toFun b = β (x, b)) {g : S → S'}
    (hβg : ∀ p, σ' (β p) = g (σ p.2)) (h : ∀ x, T.Hom T' (f x)) (hh : Hom.IsContFam h)
    (hl : ∀ x, (h x).SameLab (h x₀)) {f' : X × unitInterval → StratMap σ σ'}
    (Φ : (X × unitInterval) × B → B') (hΦ : Continuous Φ) (hfΦ : ∀ p b, (f' p).toFun b = Φ (p, b))
    (hΦg : ∀ p, σ' (Φ p) = g (σ p.2)) (h0 : ∀ x b, Φ ((x, 0), b) = β (x, b))
    (h1 : ∀ x b, Φ ((x, 1), b) = β (x₀, b)) :
    ∃ H : ∀ p, T.Hom T' (f' p), Hom.IsContFam H ∧ (∀ p, (H p).SameLab (h x₀)) ∧
      (∀ x, (H (x, 0)).Agree (h x)) ∧ ∀ x, (H (x, 1)).Agree (h x₀) := by
  obtain ⟨H, a, b, c, d, -⟩ :=
    exists_liftP_rel hC hB' hL' x₀ β hβ hfβ hβg h hh hl Φ hΦ hfΦ hΦg h0 h1
    (fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
  exact ⟨H, a, b, c, d⟩

end MeshTower

end FCT.Mesh
