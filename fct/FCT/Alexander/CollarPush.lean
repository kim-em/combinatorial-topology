module

public import FCT.Alexander.Cancellation
public import FCT.Alexander.SphereCut
public import FCT.Alexander.ConeNbhd

/-!
# Absorbing an external collar by fibrewise pushes

The cancellation step of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.3) has to show that `M` is a ball
when a ball `W` attached to `M` along a disk `Δ ⊆ ∂M ∩ ∂W` gives a ball `M ∪ W`. This file does it
by the push argument of Connelly's proof of Brown's collaring theorem (R. Connelly, *A new proof of
Brown's collaring theorem*, Proc. AMS 27 (1971)): `W` is an *external* collar of `Δ` with a global
product structure, and it is absorbed into `M` by finitely many pushes, each supported in a single
local product chart of `M` near `Δ`. No compatibility between different local charts is needed.

Coordinates: points of `ℝ³` are `w = (w 0, Fin.tail w)`; the disk `Δ` is parametrised by
`dΔ : Δ ≅ closedDisk 2`, and `W` by a chart `ω` of the solid inverted pyramid
`lensSet = {‖y‖ - 1 ≤ s ≤ 0}` whose top `s = 0` goes onto `Δ` along `dΔ`. For a PL height
function `0 ≤ φ ≤ 1 - ‖y‖` the region `M ∪ ω(graphRegion (closedDisk 2) (-φ) 0)` interpolates
between `M ∪ W` (`φ = 1 - ‖y‖`) and `M` (`φ = 0`).

* `graphRegion X f g`: the region between the graphs of `f ≤ g` over `X`;
  `isPolyhedralSet_graphRegion` (PL `f`, `g` over a compact polyhedral `X`).
* `fiberPushHomeo`: the fibrewise PL push `s ↦ max s ((s + φ) / 3 - φ')` from the region above `-φ` to
  the region above `-φ'` (below the level `1`); it fixes the fibres where `φ = φ'` and the level
  `1`. The slope is constant on each of the two pieces, so the push is PL (a fibrewise affine
  rescaling would be projective, not PL).
* `LocalCollar M Δ dΔ K L`: a product chart `c : [0, 1] × K ≅ A ⊆ M` with `c (0, y) = dΔ⁻¹ y`,
  and a polyhedral rest `R` with `R ∪ A = M` meeting `A` only over the top `{1} × K` and over
  `L ∪ ∂(closedDisk 2)`.
* **`LocalCollar.push`**: one push step, `M ∪ ω(region of φ) ≅ M ∪ ω(region of φ')` when `φ = φ'`
  on `L` (so the push is supported over `K`).
* **`exists_lensChart`**: the external chart `ω` from a filling of `W` with `Δ` in its boundary.
* **`LocalCollar.exists_plHomeo`**: the single-chart cancellation: a local collar over the whole
  disk (`K = closedDisk 2`, `L = ∅`) makes `M` a ball whenever `M ∪ W` is one.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Regions between graphs -/

section GraphRegion

variable {n : ℕ}

/-- The region of `ℝⁿ⁺¹` between the graphs of `f ≤ g` over `X ⊆ ℝⁿ` (first coordinate vertical). -/
def graphRegion (X : Set (Fin n → ℝ)) (f g : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {w | Fin.tail w ∈ X ∧ f (Fin.tail w) ≤ w 0 ∧ w 0 ≤ g (Fin.tail w)}

theorem mem_graphRegion {X : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ} {w : Fin (n + 1) → ℝ} :
    w ∈ graphRegion X f g ↔ Fin.tail w ∈ X ∧ f (Fin.tail w) ≤ w 0 ∧ w 0 ≤ g (Fin.tail w) :=
  Iff.rfl

theorem cons_mem_graphRegion {X : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ} {s : ℝ}
    {y : Fin n → ℝ} :
    (Fin.cons s y : Fin (n + 1) → ℝ) ∈ graphRegion X f g ↔ y ∈ X ∧ f y ≤ s ∧ s ≤ g y := by
  simp [mem_graphRegion]

theorem graphRegion_mono {X X' : Set (Fin n → ℝ)} {f f' g g' : (Fin n → ℝ) → ℝ} (hX : X ⊆ X')
    (hf : ∀ y ∈ X, f' y ≤ f y) (hg : ∀ y ∈ X, g y ≤ g' y) :
    graphRegion X f g ⊆ graphRegion X' f' g' := fun _ ⟨h₁, h₂, h₃⟩ =>
  ⟨hX h₁, (hf _ h₁).trans h₂, h₃.trans (hg _ h₁)⟩

theorem prism_Icc_eq_graphRegion (a b : ℝ) (X : Set (Fin n → ℝ)) :
    FCT.Geometry.prism (Icc a b) X = graphRegion X (fun _ => a) (fun _ => b) := by
  ext w
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₃, h₁, h₂⟩, fun ⟨h₃, h₁, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- The vertical coordinate as a continuous affine map. -/
noncomputable def vertCAM : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).toContinuousAffineMap

/-- The horizontal coordinates as a continuous affine map. -/
noncomputable def tailCAM : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin n → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin n → Fin (n + 1))).toContinuousLinearMap.toContinuousAffineMap

theorem vertCAM_apply (w : Fin (n + 1) → ℝ) : vertCAM w = w 0 := rfl

theorem tailCAM_apply (w : Fin (n + 1) → ℝ) : tailCAM w = Fin.tail w := rfl

/-- **Regions between graphs of PL functions over compact polyhedral sets are polyhedral.** -/
theorem isPolyhedralSet_graphRegion {X : Set (Fin n → ℝ)} (hX : IsPolyhedralSet X)
    (hXc : IsCompact X) {f g : (Fin n → ℝ) → ℝ} (hf : TauCeti.IsPLOn f X)
    (hg : TauCeti.IsPLOn g X) : IsPolyhedralSet (graphRegion X f g) := by
  obtain ⟨a, C, A, hC, hcov, heq⟩ :=
    TauCeti.isPiecewiseAffineOn_iff.1 (hf.isPiecewiseAffineOn_of_isCompact hXc)
  obtain ⟨b, D, B, hD, hcov', heq'⟩ :=
    TauCeti.isPiecewiseAffineOn_iff.1 (hg.isPiecewiseAffineOn_of_isCompact hXc)
  obtain ⟨m, P, hP, rfl⟩ := hX
  have e : graphRegion (⋃ i, P i) f g = ⋃ p : Fin m × Fin a × Fin b,
      (tailCAM ⁻¹' (P p.1 ∩ C p.2.1 ∩ D p.2.2) ∩
        ({w | (A p.2.1).comp tailCAM w ≤ vertCAM w} ∩ {w | vertCAM w ≤ (B p.2.2).comp tailCAM w})) := by
    ext w
    simp only [mem_graphRegion, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      ContinuousAffineMap.comp_apply, tailCAM_apply, vertCAM_apply]
    constructor
    · rintro ⟨⟨i, hi⟩, h₁, h₂⟩
      have hx : Fin.tail w ∈ ⋃ i, P i := mem_iUnion.2 ⟨i, hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hx)
      refine ⟨(i, j, k), ⟨⟨hi, hj⟩, hk⟩, ?_, ?_⟩
      · rw [← heq j ⟨hx, hj⟩]; exact h₁
      · rw [← heq' k ⟨hx, hk⟩]; exact h₂
    · rintro ⟨⟨i, j, k⟩, ⟨⟨hi, hj⟩, hk⟩, h₁, h₂⟩
      have hx : Fin.tail w ∈ ⋃ i, P i := mem_iUnion.2 ⟨i, hi⟩
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · rw [heq j ⟨hx, hj⟩]; exact h₁
      · rw [heq' k ⟨hx, hk⟩]; exact h₂
  rw [e]
  exact isPolyhedralSet_iUnion fun p =>
    ((((hP p.1).inter (hC p.2.1)).inter (hD p.2.2)).preimage tailCAM).inter
      ((TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _).inter
        (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _))

/-- Regions between graphs of continuous functions over compact sets are compact. -/
theorem isCompact_graphRegion {X : Set (Fin n → ℝ)} (hXc : IsCompact X) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) : IsCompact (graphRegion X f g) := by
  obtain ⟨Cf, hCf⟩ := hXc.exists_bound_of_continuousOn hf
  obtain ⟨Cg, hCg⟩ := hXc.exists_bound_of_continuousOn hg
  have hsub : graphRegion X f g ⊆ FCT.Geometry.prism (Icc (-Cf) Cg) X := by
    rintro w ⟨h₁, h₂, h₃⟩
    have a := hCf _ h₁
    have b := hCg _ h₁
    rw [Real.norm_eq_abs, abs_le] at a b
    exact ⟨⟨by linarith, by linarith⟩, h₁⟩
  have hcl : IsClosed (graphRegion X f g) := by
    have htc : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) := tailCAM.continuous
    have hT : IsClosed (Fin.tail ⁻¹' X : Set (Fin (n + 1) → ℝ)) := hXc.isClosed.preimage htc
    have hf' : ContinuousOn (fun w : Fin (n + 1) → ℝ => f (Fin.tail w)) (Fin.tail ⁻¹' X) :=
      hf.comp htc.continuousOn fun _ h => h
    have hg' : ContinuousOn (fun w : Fin (n + 1) → ℝ => g (Fin.tail w)) (Fin.tail ⁻¹' X) :=
      hg.comp htc.continuousOn fun _ h => h
    have h0 : ContinuousOn (fun w : Fin (n + 1) → ℝ => w 0) (Fin.tail ⁻¹' X) :=
      (continuous_apply 0).continuousOn
    have hF : ContinuousOn (fun w : Fin (n + 1) → ℝ => (f (Fin.tail w) - w 0, w 0 - g (Fin.tail w)))
        (Fin.tail ⁻¹' X) := (hf'.sub h0).prodMk (h0.sub hg')
    have e : graphRegion X f g = Fin.tail ⁻¹' X ∩
        (fun w : Fin (n + 1) → ℝ => (f (Fin.tail w) - w 0, w 0 - g (Fin.tail w))) ⁻¹'
          (Iic 0 ×ˢ Iic 0) := by
      ext w
      simp only [mem_graphRegion, mem_inter_iff, mem_preimage, mem_prod, mem_Iic, sub_nonpos]
    rw [e]
    exact hF.preimage_isClosed_of_isClosed hT (isClosed_Iic.prod isClosed_Iic)
  have hpc : IsCompact (FCT.Geometry.prism (Icc (-Cf) Cg) X) := by
    rw [prism_eq_image]
    exact (isCompact_Icc.prod hXc).image (prismCLE n).continuous
  exact hpc.of_isClosed_subset hcl hsub
end GraphRegion

/-! ### The fibrewise push -/

section Push

variable {n : ℕ}

/-- The fibrewise push `s ↦ max s ((s + φ) / 3 - φ')`: it carries the level `-φ` to `-φ'`. -/
noncomputable def pushFun (φ φ' : (Fin n → ℝ) → ℝ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (max (w 0) ((w 0 + φ (Fin.tail w)) / 3 - φ' (Fin.tail w))) (Fin.tail w)

/-- The inverse push `s ↦ min s (3 (s + φ') - φ)`. -/
def pullFun (φ φ' : (Fin n → ℝ) → ℝ) (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (min (w 0) (3 * (w 0 + φ' (Fin.tail w)) - φ (Fin.tail w))) (Fin.tail w)

theorem isPLOn_fiberMap {X : Set (Fin (n + 1) → ℝ)} {h : (Fin (n + 1) → ℝ) → ℝ}
    (hh : TauCeti.IsPLOn h X) :
    TauCeti.IsPLOn (fun w : Fin (n + 1) → ℝ => (Fin.cons (h w) (Fin.tail w) : Fin (n + 1) → ℝ)) X := by
  refine isPLOn_pi_fin fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hh.congr fun w _ => by simp
  · exact (isPLOn_apply j.succ X).congr fun w _ => by simp [Fin.tail]

theorem isPLOn_comp_tail {X : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (hφ : TauCeti.IsPLOn φ X)
    (Y : Set (Fin (n + 1) → ℝ)) (hY : ∀ w ∈ Y, Fin.tail w ∈ X) :
    TauCeti.IsPLOn (fun w : Fin (n + 1) → ℝ => φ (Fin.tail w)) Y :=
  hφ.comp (isPLOn_tail Y) hY

variable {X : Set (Fin n → ℝ)} {φ φ' : (Fin n → ℝ) → ℝ}

theorem pushFun_mem (hle : ∀ y ∈ X, 0 ≤ φ' y ∧ φ' y ≤ φ y ∧ φ y ≤ 1) {w : Fin (n + 1) → ℝ}
    (hw : w ∈ graphRegion X (fun y => -φ y) (fun _ => 1)) :
    pushFun φ φ' w ∈ graphRegion X (fun y => -φ' y) (fun _ => 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  obtain ⟨a, b, c⟩ := hle _ h₁
  refine cons_mem_graphRegion.2 ⟨h₁, ?_, ?_⟩
  · exact le_max_of_le_right (by linarith)
  · exact max_le h₃ (by linarith)

theorem pullFun_mem (hle : ∀ y ∈ X, 0 ≤ φ' y ∧ φ' y ≤ φ y ∧ φ y ≤ 1) {w : Fin (n + 1) → ℝ}
    (hw : w ∈ graphRegion X (fun y => -φ' y) (fun _ => 1)) :
    pullFun φ φ' w ∈ graphRegion X (fun y => -φ y) (fun _ => 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  obtain ⟨a, b, c⟩ := hle _ h₁
  refine cons_mem_graphRegion.2 ⟨h₁, ?_, ?_⟩
  · exact le_min (by linarith) (by linarith)
  · exact (min_le_left _ _).trans h₃

theorem pullFun_pushFun (w : Fin (n + 1) → ℝ) : pullFun φ φ' (pushFun φ φ' w) = w := by
  simp only [pullFun, pushFun, Fin.cons_zero, Fin.tail_cons]
  conv_rhs => rw [← Fin.cons_self_tail w]
  congr 1
  rcases le_total (w 0) ((w 0 + φ (Fin.tail w)) / 3 - φ' (Fin.tail w)) with h | h
  · rw [max_eq_right h]; exact min_eq_right (by linarith) |>.trans (by ring)
  · rw [max_eq_left h]; exact min_eq_left (by linarith)

theorem pushFun_pullFun (w : Fin (n + 1) → ℝ) : pushFun φ φ' (pullFun φ φ' w) = w := by
  simp only [pullFun, pushFun, Fin.cons_zero, Fin.tail_cons]
  conv_rhs => rw [← Fin.cons_self_tail w]
  congr 1
  rcases le_total (w 0) (3 * (w 0 + φ' (Fin.tail w)) - φ (Fin.tail w)) with h | h
  · rw [min_eq_left h]; exact max_eq_left (by linarith)
  · rw [min_eq_right h]; exact max_eq_right (by linarith) |>.trans (by ring)

/-- The push fixes the fibres where `φ = φ'` (above `-φ`). -/
theorem pushFun_eq_self_of_eq {w : Fin (n + 1) → ℝ} (hw : -φ (Fin.tail w) ≤ w 0)
    (h : φ (Fin.tail w) = φ' (Fin.tail w)) : pushFun φ φ' w = w := by
  rw [pushFun, max_eq_left (by rw [← h]; linarith), Fin.cons_self_tail]

/-- The push fixes the level `1`. -/
theorem pushFun_eq_self_of_one {w : Fin (n + 1) → ℝ} (hw : w 0 = 1)
    (hle : 0 ≤ φ' (Fin.tail w) ∧ φ' (Fin.tail w) ≤ φ (Fin.tail w) ∧ φ (Fin.tail w) ≤ 1) :
    pushFun φ φ' w = w := by
  obtain ⟨a, b, c⟩ := hle
  rw [pushFun, max_eq_left (by rw [hw]; linarith), Fin.cons_self_tail]

theorem pullFun_eq_self_of_eq {w : Fin (n + 1) → ℝ} (hw : -φ' (Fin.tail w) ≤ w 0)
    (h : φ (Fin.tail w) = φ' (Fin.tail w)) : pullFun φ φ' w = w := by
  rw [pullFun, min_eq_left (by rw [h]; linarith), Fin.cons_self_tail]

theorem pullFun_eq_self_of_one {w : Fin (n + 1) → ℝ} (hw : w 0 = 1)
    (hle : 0 ≤ φ' (Fin.tail w) ∧ φ' (Fin.tail w) ≤ φ (Fin.tail w) ∧ φ (Fin.tail w) ≤ 1) :
    pullFun φ φ' w = w := by
  obtain ⟨a, b, c⟩ := hle
  rw [pullFun, min_eq_left (by rw [hw]; linarith), Fin.cons_self_tail]

/-- **The fibrewise push** as a bi-PL homeomorphism of the regions above `-φ` and `-φ'`. -/
noncomputable def fiberPushHomeo (hφ : TauCeti.IsPLOn φ X) (hφ' : TauCeti.IsPLOn φ' X)
    (hle : ∀ y ∈ X, 0 ≤ φ' y ∧ φ' y ≤ φ y ∧ φ y ≤ 1) :
    PLHomeo (graphRegion X (fun y => -φ y) (fun _ => 1))
      (graphRegion X (fun y => -φ' y) (fun _ => 1)) :=
  PLHomeo.ofIsPLOn (pushFun φ φ') (pullFun φ φ')
    (isPLOn_fiberMap (((isPLOn_apply 0 _).max
      ((((isPLOn_apply 0 _).add (isPLOn_comp_tail hφ (graphRegion X (fun y => -φ y) (fun _ => 1))
        fun _ h => h.1)).const_mul (1 / 3)).sub
        (isPLOn_comp_tail hφ' (graphRegion X (fun y => -φ y) (fun _ => 1)) fun _ h => h.1))).congr
          fun w _ => by simp only; congr 1; ring))
    (isPLOn_fiberMap ((isPLOn_apply 0 _).min
      ((((isPLOn_apply 0 _).add (isPLOn_comp_tail hφ' (graphRegion X (fun y => -φ' y) (fun _ => 1))
        fun _ h => h.1)).const_mul 3).sub
        (isPLOn_comp_tail hφ (graphRegion X (fun y => -φ' y) (fun _ => 1)) fun _ h => h.1))))
    (fun _ hw => pushFun_mem hle hw) (fun _ hw => pullFun_mem hle hw)
    (fun w _ => pullFun_pushFun w) (fun w _ => pushFun_pullFun w)

theorem fiberPushHomeo_apply (hφ : TauCeti.IsPLOn φ X) (hφ' : TauCeti.IsPLOn φ' X) {hle}
    (w : graphRegion X (fun y => -φ y) (fun _ => 1)) :
    ((fiberPushHomeo hφ hφ' hle).homeo w : Fin (n + 1) → ℝ) = pushFun φ φ' w := rfl

theorem fiberPushHomeo_symm_apply (hφ : TauCeti.IsPLOn φ X) (hφ' : TauCeti.IsPLOn φ' X) {hle}
    (w : graphRegion X (fun y => -φ' y) (fun _ => 1)) :
    ((fiberPushHomeo hφ hφ' hle).homeo.symm w : Fin (n + 1) → ℝ) = pullFun φ φ' w := rfl

end Push

/-! ### Local collars and one push step -/

section Step

/-- The solid inverted pyramid `{‖y‖ - 1 ≤ s ≤ 0}` over the square: the model of the external
collar `W`, with `Δ` at the top `s = 0`. -/
def lensSet : Set (Fin 3 → ℝ) := graphRegion (closedDisk 2) (fun y => ‖y‖ - 1) (fun _ => 0)

/-- The part of the external collar above the height `-φ`. -/
def lensRegion (φ : (Fin 2 → ℝ) → ℝ) : Set (Fin 3 → ℝ) :=
  graphRegion (closedDisk 2) (fun y => -φ y) (fun _ => 0)

theorem zero_cons_mem_prism {K : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} (hy : y ∈ K) :
    (Fin.cons 0 y : Fin 3 → ℝ) ∈ FCT.Geometry.prism (Icc (0 : ℝ) 1) K :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using hy⟩

theorem norm_le_one_of_mem_closedDisk {y : Fin 2 → ℝ} (hy : y ∈ closedDisk 2) : ‖y‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 hy

theorem zero_cons_mem_lensSet {y : Fin 2 → ℝ} (hy : y ∈ closedDisk 2) :
    (Fin.cons 0 y : Fin 3 → ℝ) ∈ lensSet :=
  cons_mem_graphRegion.2 ⟨hy, by linarith [norm_le_one_of_mem_closedDisk hy], le_rfl⟩

theorem lensRegion_subset_lensSet {φ : (Fin 2 → ℝ) → ℝ} (h : ∀ y ∈ closedDisk 2, φ y ≤ 1 - ‖y‖) :
    lensRegion φ ⊆ lensSet :=
  graphRegion_mono subset_rfl (fun y hy => by linarith [h y hy]) fun _ _ => le_rfl

/-- **A local product collar** of the disk `Δ ⊆ M` (charted by `dΔ`) over `K ⊆ closedDisk 2`: a
bi-PL chart `c : [0, 1] × K ≅ A ⊆ M` with `c (0, y) = dΔ⁻¹ y` and `c⁻¹ Δ` in the bottom, and a
polyhedral rest `R` with `R ∪ A = M` that meets `A` only over the top and over `L ∪ ∂(closedDisk 2)`.
-/
structure LocalCollar (M Δ : Set (Fin 3 → ℝ)) (dΔ : PLHomeo Δ (closedDisk 2))
    (K L : Set (Fin 2 → ℝ)) where
  /-- The collar. -/
  A : Set (Fin 3 → ℝ)
  /-- The rest of `M`. -/
  R : Set (Fin 3 → ℝ)
  /-- The product chart. -/
  chart : PLHomeo (FCT.Geometry.prism (Icc (0 : ℝ) 1) K) A
  subset_closedDisk : K ⊆ closedDisk 2
  A_subset : A ⊆ M
  chart_zero : ∀ y (hy : y ∈ K),
    (chart.homeo ⟨Fin.cons 0 y, zero_cons_mem_prism hy⟩ : Fin 3 → ℝ) =
      dΔ.homeo.symm ⟨y, subset_closedDisk hy⟩
  zero_of_mem : ∀ w, (chart.homeo w : Fin 3 → ℝ) ∈ Δ → (w : Fin 3 → ℝ) 0 = 0
  isPolyhedralSet_R : IsPolyhedralSet R
  union_eq : R ∪ A = M
  fixed : ∀ w, (chart.homeo w : Fin 3 → ℝ) ∈ R →
    (w : Fin 3 → ℝ) 0 = 1 ∨ Fin.tail (w : Fin 3 → ℝ) ∈ L ∪ diskBoundary 2

variable {M W Δ : Set (Fin 3 → ℝ)} {dΔ : PLHomeo Δ (closedDisk 2)} {K L : Set (Fin 2 → ℝ)}

theorem LocalCollar.chart_apply_of_zero (C : LocalCollar M Δ dΔ K L) {w : Fin 3 → ℝ}
    (hw : w ∈ FCT.Geometry.prism (Icc (0 : ℝ) 1) K) (h0 : w 0 = 0) :
    (C.chart.homeo ⟨w, hw⟩ : Fin 3 → ℝ) = dΔ.homeo.symm ⟨Fin.tail w, C.subset_closedDisk hw.2⟩ := by
  have e : w = Fin.cons 0 (Fin.tail w) := by conv_lhs => rw [← Fin.cons_self_tail w, h0]
  rw [show (⟨w, hw⟩ : FCT.Geometry.prism (Icc (0 : ℝ) 1) K) =
    ⟨Fin.cons 0 (Fin.tail w), zero_cons_mem_prism hw.2⟩ from Subtype.ext e]
  exact C.chart_zero _ hw.2

/-- An external chart `ω` of `W` whose top is `Δ` along `dΔ`. -/
def IsLensChart (dΔ : PLHomeo Δ (closedDisk 2)) (ω : PLHomeo lensSet W) : Prop :=
  ∀ y (hy : y ∈ closedDisk 2),
    (ω.homeo ⟨Fin.cons 0 y, zero_cons_mem_lensSet hy⟩ : Fin 3 → ℝ) = dΔ.homeo.symm ⟨y, hy⟩

theorem IsLensChart.apply_of_zero {ω : PLHomeo lensSet W} (hω : IsLensChart dΔ ω)
    {w : Fin 3 → ℝ} (hw : w ∈ lensSet) (h0 : w 0 = 0) :
    (ω.homeo ⟨w, hw⟩ : Fin 3 → ℝ) = dΔ.homeo.symm ⟨Fin.tail w, hw.1⟩ := by
  have e : w = Fin.cons 0 (Fin.tail w) := by conv_lhs => rw [← Fin.cons_self_tail w, h0]
  rw [show (⟨w, hw⟩ : lensSet) = ⟨Fin.cons 0 (Fin.tail w), zero_cons_mem_lensSet hw.1⟩ from
    Subtype.ext e]
  exact hω _ hw.1

/-- Points of `W` in `Δ` come from the top of the lens. -/
theorem IsLensChart.zero_of_mem {ω : PLHomeo lensSet W} (hω : IsLensChart dΔ ω) (w : lensSet)
    (h : (ω.homeo w : Fin 3 → ℝ) ∈ Δ) : (w : Fin 3 → ℝ) 0 = 0 := by
  set z := dΔ.homeo ⟨_, h⟩ with hz
  have e : ω.homeo w = ω.homeo ⟨Fin.cons 0 (z : Fin 2 → ℝ), zero_cons_mem_lensSet z.2⟩ := by
    refine Subtype.ext ?_
    rw [hω _ z.2]
    change _ = ((dΔ.homeo.symm z : Δ) : Fin 3 → ℝ)
    rw [hz, Homeomorph.symm_apply_apply]
  have := congrArg (fun u : lensSet => (u : Fin 3 → ℝ) 0) (ω.homeo.injective e)
  simpa using this

theorem IsLensChart.subset {ω : PLHomeo lensSet W} (hω : IsLensChart dΔ ω) : Δ ⊆ W := by
  intro x hx
  have := hω _ (dΔ.homeo ⟨x, hx⟩).2
  rw [Subtype.coe_eta, Homeomorph.symm_apply_apply] at this
  have h := (ω.homeo ⟨_, zero_cons_mem_lensSet (dΔ.homeo ⟨x, hx⟩).2⟩).2
  rwa [this] at h

/-- **One push step.** Given a local collar over `K` and PL heights `0 ≤ φ' ≤ φ ≤ 1 - ‖y‖` equal on
`L` (where `K ∪ L = closedDisk 2`), the fibrewise push over `K` carries
`M ∪ ω(lensRegion φ)` onto `M ∪ ω(lensRegion φ')` and is the identity off the collar. -/
theorem LocalCollar.push (C : LocalCollar M Δ dΔ K L) {ω : PLHomeo lensSet W}
    (hω : IsLensChart dΔ ω) (hMW : M ∩ W ⊆ Δ) (hKp : IsPolyhedralSet K) (hKc : IsCompact K)
    (hLp : IsPolyhedralSet L) (hLc : IsCompact L) (hKL : K ∪ L = closedDisk 2)
    {φ φ' : (Fin 2 → ℝ) → ℝ} (hφ : TauCeti.IsPLOn φ (closedDisk 2))
    (hφ' : TauCeti.IsPLOn φ' (closedDisk 2))
    (hle : ∀ y ∈ closedDisk 2, 0 ≤ φ' y ∧ φ' y ≤ φ y ∧ φ y ≤ 1 - ‖y‖)
    (heq : ∀ y ∈ L, φ y = φ' y) :
    Nonempty (PLHomeo (M ∪ ω.imageSet (lensRegion φ)) (M ∪ ω.imageSet (lensRegion φ'))) := by
  classical
  have hK := C.subset_closedDisk
  have hL : L ⊆ closedDisk 2 := hKL ▸ subset_union_right
  set P := FCT.Geometry.prism (Icc (0 : ℝ) 1) K with hPdef
  set lensK := graphRegion K (fun y => ‖y‖ - 1) (fun _ => 0) with hlensK
  have hlK : lensK ⊆ lensSet := graphRegion_mono hK (fun _ _ => le_rfl) fun _ _ => le_rfl
  have hPp : IsPolyhedralSet P := by
    rw [hPdef, prism_Icc_eq_graphRegion]
    exact isPolyhedralSet_graphRegion hKp hKc (isPLOn_const _ _) (isPLOn_const _ _)
  have hPc : IsCompact P := by
    rw [hPdef, prism_Icc_eq_graphRegion]
    exact isCompact_graphRegion hKc continuousOn_const continuousOn_const
  have hnorm : TauCeti.IsPLOn (fun y : Fin 2 → ℝ => ‖y‖ - 1) K :=
    (isPLOn_norm_fin K).sub (isPLOn_const 1 K)
  have hlKp : IsPolyhedralSet lensK := isPolyhedralSet_graphRegion hKp hKc hnorm (isPLOn_const _ _)
  have hlKc : IsCompact lensK :=
    isCompact_graphRegion hKc hnorm.continuousOn continuousOn_const
  have hAp : IsPolyhedralSet C.A := (C.chart.isPolyhedralSet hPp hPc).1
  have hIp : IsPolyhedralSet (ω.imageSet lensK) :=
    ((ω.restrictImage hlK).isPolyhedralSet hlKp hlKc).1
  -- the combined chart `Φ` of the collar and the external collar over `K`
  have hag : ∀ x (h₁ : x ∈ P) (h₂ : x ∈ lensK), (C.chart.homeo ⟨x, h₁⟩ : Fin 3 → ℝ) =
      (ω.restrictImage hlK).homeo ⟨x, h₂⟩ := by
    intro x h₁ h₂
    have h0 : x 0 = 0 := le_antisymm h₂.2.2 h₁.1.1
    rw [C.chart_apply_of_zero h₁ h0, PLHomeo.restrictImage_apply, hω.apply_of_zero _ h0]
  have hYB : ∀ y (h₁ : y ∈ C.A), y ∈ ω.imageSet lensK →
      (C.chart.homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ lensK := by
    intro y h₁ h₂
    have hyΔ : y ∈ Δ := hMW ⟨C.A_subset h₁, ω.imageSet_subset _ h₂⟩
    set w := C.chart.homeo.symm ⟨y, h₁⟩ with hw
    have hcw : (C.chart.homeo w : Fin 3 → ℝ) = y := by rw [hw, Homeomorph.apply_symm_apply]
    have h0 := C.zero_of_mem w (hcw ▸ hyΔ)
    refine ⟨w.2.2, ?_, h0.le⟩
    rw [h0]
    linarith [norm_le_one_of_mem_closedDisk (hK w.2.2)]
  obtain ⟨Φ, hΦl, hΦr⟩ : ∃ Φ : PLHomeo (P ∪ lensK : Set (Fin 3 → ℝ)) (C.A ∪ ω.imageSet lensK),
      (∀ w (h : w ∈ P), (Φ.homeo ⟨w, Or.inl h⟩ : Fin 3 → ℝ) = C.chart.homeo ⟨w, h⟩) ∧
      ∀ w (h : w ∈ lensK), (Φ.homeo ⟨w, Or.inr h⟩ : Fin 3 → ℝ) = ω.homeo ⟨w, hlK h⟩ :=
    ⟨C.chart.glue (ω.restrictImage hlK) hPp hlKp hAp hIp hag hYB,
      fun w h => PLHomeo.glue_apply_left _ _ h, fun w h => PLHomeo.glue_apply_right _ _ h⟩
  -- the rest
  set B := C.R ∪ ω.imageSet (graphRegion L (fun y => -φ y) (fun _ => 0)) with hBdef
  have hgrL : graphRegion L (fun y => -φ y) (fun _ => 0) =
      graphRegion L (fun y => -φ' y) (fun _ => 0) := by
    ext w
    simp only [mem_graphRegion]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, by rw [← heq _ h₁]; exact h₂, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, by rw [heq _ h₁]; exact h₂, h₃⟩
  have hgrLs : graphRegion L (fun y => -φ y) (fun _ => 0) ⊆ lensSet :=
    graphRegion_mono hL (fun y hy => by linarith [(hle y (hL hy)).2.2]) fun _ _ => le_rfl
  have hBp : IsPolyhedralSet B := by
    refine C.isPolyhedralSet_R.union ?_
    exact ((ω.restrictImage hgrLs).isPolyhedralSet
      (isPolyhedralSet_graphRegion hLp hLc ((hφ.mono hL).neg) (isPLOn_const _ _))
      (isCompact_graphRegion hLc (hφ.mono hL).continuousOn.neg continuousOn_const)).1
  -- points of the combined chart lying in the rest are in fixed fibres
  have key : ∀ w (hw : w ∈ P ∪ lensK), (Φ.homeo ⟨w, hw⟩ : Fin 3 → ℝ) ∈ B →
      w 0 = 1 ∨ Fin.tail w ∈ L ∪ diskBoundary 2 := by
    intro w hw hB
    by_cases hP : w ∈ P
    · rw [show (⟨w, hw⟩ : ↥(P ∪ lensK)) = ⟨w, Or.inl hP⟩ from rfl, hΦl w hP] at hB
      rcases hB with hR | hI
      · exact C.fixed ⟨w, hP⟩ hR
      · right; left
        have hxΔ := hMW ⟨C.A_subset (C.chart.homeo ⟨w, hP⟩).2, ω.imageSet_subset _ hI⟩
        have h0 := C.zero_of_mem ⟨w, hP⟩ hxΔ
        obtain ⟨hW', hmem⟩ := hI
        have e : ω.homeo.symm ⟨_, hW'⟩ = ⟨Fin.cons 0 (Fin.tail w), zero_cons_mem_lensSet (hK hP.2)⟩ := by
          rw [Homeomorph.symm_apply_eq]
          refine Subtype.ext ?_
          rw [hω _ (hK hP.2)]
          exact C.chart_apply_of_zero hP h0
        rw [e] at hmem
        simpa using hmem.1
    · have hl : w ∈ lensK := hw.resolve_left hP
      rw [show (⟨w, hw⟩ : ↥(P ∪ lensK)) = ⟨w, Or.inr hl⟩ from rfl, hΦr w hl] at hB
      rcases hB with hR | hI
      · exfalso
        have hxΔ := hMW ⟨C.union_eq ▸ Or.inl hR, (ω.homeo ⟨w, hlK hl⟩).2⟩
        have h0 := hω.zero_of_mem ⟨w, hlK hl⟩ hxΔ
        exact hP ⟨⟨h0.ge, h0.trans_le zero_le_one⟩, hl.1⟩
      · right; left
        obtain ⟨_, hmem⟩ := hI
        rw [Subtype.coe_eta, Homeomorph.symm_apply_apply] at hmem
        exact hmem.1
  -- fibres where the push is the identity
  have hfixφ : ∀ y ∈ closedDisk 2, y ∈ L ∪ diskBoundary 2 → φ y = φ' y := by
    intro y hy h
    rcases h with h | h
    · exact heq y h
    · have h1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 h
      obtain ⟨a, b, c⟩ := hle y hy
      linarith
  have hle' : ∀ y ∈ K, 0 ≤ φ' y ∧ φ' y ≤ φ y ∧ φ y ≤ 1 := fun y hy => by
    obtain ⟨a, b, c⟩ := hle y (hK hy)
    exact ⟨a, b, by linarith [norm_nonneg y]⟩
  -- the regions above `-ψ` over `K`, inside the domain of `Φ`
  have hG : ∀ ψ : (Fin 2 → ℝ) → ℝ, (∀ y ∈ K, 0 ≤ ψ y ∧ ψ y ≤ 1 - ‖y‖) →
      graphRegion K (fun y => -ψ y) (fun _ => 1) ⊆ P ∪ lensK := by
    intro ψ hψ w ⟨h₁, h₂, h₃⟩
    rcases le_or_gt 0 (w 0) with h | h
    · exact Or.inl ⟨⟨h, h₃⟩, h₁⟩
    · exact Or.inr ⟨h₁, by linarith [(hψ _ h₁).2], h.le⟩
  have hψφ : ∀ y ∈ K, 0 ≤ φ y ∧ φ y ≤ 1 - ‖y‖ := fun y hy => by
    obtain ⟨a, b, c⟩ := hle y (hK hy); exact ⟨a.trans b, c⟩
  have hψφ' : ∀ y ∈ K, 0 ≤ φ' y ∧ φ' y ≤ 1 - ‖y‖ := fun y hy => by
    obtain ⟨a, b, c⟩ := hle y (hK hy); exact ⟨a, b.trans c⟩
  set Gφ := graphRegion K (fun y => -φ y) (fun _ => 1) with hGφ
  set Gφ' := graphRegion K (fun y => -φ' y) (fun _ => 1) with hGφ'
  have hGp : ∀ ψ : (Fin 2 → ℝ) → ℝ, TauCeti.IsPLOn ψ (closedDisk 2) →
      IsPolyhedralSet (graphRegion K (fun y => -ψ y) (fun _ => 1)) ∧
        IsCompact (graphRegion K (fun y => -ψ y) (fun _ => 1)) := fun ψ hψ =>
    ⟨isPolyhedralSet_graphRegion hKp hKc (hψ.mono hK).neg (isPLOn_const _ _),
      isCompact_graphRegion hKc (hψ.mono hK).continuousOn.neg continuousOn_const⟩
  set Φφ := Φ.restrictImage (hG φ hψφ) with hΦφ
  set Φφ' := Φ.restrictImage (hG φ' hψφ') with hΦφ'
  have hAφp : IsPolyhedralSet (Φ.imageSet Gφ) := (Φφ.isPolyhedralSet (hGp φ hφ).1 (hGp φ hφ).2).1
  have hAφ'p : IsPolyhedralSet (Φ.imageSet Gφ') :=
    (Φφ'.isPolyhedralSet (hGp φ' hφ').1 (hGp φ' hφ').2).1
  set f₁ : PLHomeo (Φ.imageSet Gφ) (Φ.imageSet Gφ') :=
    (Φφ.symm.trans (fiberPushHomeo (hφ.mono hK) (hφ'.mono hK) hle')).trans Φφ' with hf₁
  have hf₁v : ∀ x (h : x ∈ Φ.imageSet Gφ), (f₁.homeo ⟨x, h⟩ : Fin 3 → ℝ) =
      Φ.homeo ⟨pushFun φ φ' (Φ.homeo.symm ⟨x, Φ.imageSet_subset _ h⟩), hG φ' hψφ'
        (pushFun_mem hle' h.2)⟩ := fun x h => rfl
  have hf₁s : ∀ x (h : x ∈ Φ.imageSet Gφ'), (f₁.homeo.symm ⟨x, h⟩ : Fin 3 → ℝ) =
      Φ.homeo ⟨pullFun φ φ' (Φ.homeo.symm ⟨x, Φ.imageSet_subset _ h⟩), hG φ hψφ
        (pullFun_mem hle' h.2)⟩ := fun x h => rfl
  have hag' : ∀ x (h₁ : x ∈ Φ.imageSet Gφ) (h₂ : x ∈ B),
      (f₁.homeo ⟨x, h₁⟩ : Fin 3 → ℝ) = (PLHomeo.refl B).homeo ⟨x, h₂⟩ := by
    intro x h₁ h₂
    rw [hf₁v]
    set v := Φ.homeo.symm ⟨x, Φ.imageSet_subset _ h₁⟩ with hv
    have hvx : (Φ.homeo v : Fin 3 → ℝ) = x := by rw [hv, Homeomorph.apply_symm_apply]
    have hvG : (v : Fin 3 → ℝ) ∈ Gφ := h₁.2
    have hk := key v.1 v.2 (by rw [Subtype.coe_eta, hvx]; exact h₂)
    have hpv : pushFun φ φ' (v : Fin 3 → ℝ) = v := by
      rcases hk with h1 | h1
      · exact pushFun_eq_self_of_one h1 (hle' _ hvG.1)
      · exact pushFun_eq_self_of_eq hvG.2.1 (hfixφ _ (hK hvG.1) h1)
    rw [show (⟨pushFun φ φ' (v : Fin 3 → ℝ), _⟩ : ↥(P ∪ lensK)) = v from Subtype.ext hpv, hvx]
    rfl
  have hYB' : ∀ y (h₁ : y ∈ Φ.imageSet Gφ'), y ∈ B → (f₁.homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ B := by
    intro x h₁ h₂
    rw [hf₁s]
    set v := Φ.homeo.symm ⟨x, Φ.imageSet_subset _ h₁⟩ with hv
    have hvx : (Φ.homeo v : Fin 3 → ℝ) = x := by rw [hv, Homeomorph.apply_symm_apply]
    have hvG : (v : Fin 3 → ℝ) ∈ Gφ' := h₁.2
    have hk := key v.1 v.2 (by rw [Subtype.coe_eta, hvx]; exact h₂)
    have hpv : pullFun φ φ' (v : Fin 3 → ℝ) = v := by
      rcases hk with h1 | h1
      · exact pullFun_eq_self_of_one h1 (hle' _ hvG.1)
      · exact pullFun_eq_self_of_eq hvG.2.1 (hfixφ _ (hK hvG.1) h1)
    rw [show (⟨pullFun φ φ' (v : Fin 3 → ℝ), _⟩ : ↥(P ∪ lensK)) = v from Subtype.ext hpv, hvx]
    exact h₂
  have G := f₁.glue (PLHomeo.refl B) hAφp hBp hAφ'p hBp hag' hYB'
  -- the two unions
  have hunion : ∀ ψ : (Fin 2 → ℝ) → ℝ, (hψ : ∀ y ∈ K, 0 ≤ ψ y ∧ ψ y ≤ 1 - ‖y‖) →
      (∀ y ∈ closedDisk 2, ψ y ≤ 1 - ‖y‖) →
      Φ.imageSet (graphRegion K (fun y => -ψ y) (fun _ => 1)) ∪
        (C.R ∪ ω.imageSet (graphRegion L (fun y => -ψ y) (fun _ => 0))) =
        M ∪ ω.imageSet (lensRegion ψ) := by
    intro ψ hψ hψ1
    apply Subset.antisymm
    · rintro z (⟨hz, hzG⟩ | hR | hI)
      · set v := Φ.homeo.symm ⟨z, hz⟩ with hv
        have hvz : (Φ.homeo v : Fin 3 → ℝ) = z := by rw [hv, Homeomorph.apply_symm_apply]
        by_cases hP : (v : Fin 3 → ℝ) ∈ P
        · left
          rw [← hvz, show v = ⟨v.1, Or.inl hP⟩ from rfl, hΦl _ hP]
          exact C.A_subset (Subtype.prop _)
        · right
          have hl : (v : Fin 3 → ℝ) ∈ lensK := v.2.resolve_left hP
          rw [← hvz, show v = ⟨v.1, Or.inr hl⟩ from rfl, hΦr _ hl]
          refine (ω.mem_imageSet _ _).2 ⟨hK hl.1, hzG.2.1, ?_⟩
          by_contra h
          exact hP ⟨⟨(not_le.1 h).le, hzG.2.2⟩, hl.1⟩
      · exact Or.inl (C.union_eq ▸ Or.inl hR)
      · exact Or.inr (ω.imageSet_mono (graphRegion_mono hL (fun _ _ => le_rfl)
          fun _ _ => le_rfl) hI)
    · rintro z (hM | ⟨hz, hzr⟩)
      · rw [← C.union_eq] at hM
        rcases hM with hR | hA
        · exact Or.inr (Or.inl hR)
        · left
          set w := C.chart.homeo.symm ⟨z, hA⟩ with hw
          have hwz : (C.chart.homeo w : Fin 3 → ℝ) = z := by rw [hw, Homeomorph.apply_symm_apply]
          have hwG : (w : Fin 3 → ℝ) ∈ graphRegion K (fun y => -ψ y) (fun _ => 1) :=
            ⟨w.2.2, by linarith [(hψ _ w.2.2).1, w.2.1.1], w.2.1.2⟩
          rw [← hwz, ← hΦl _ w.2]
          exact (Φ.mem_imageSet _ _).2 hwG
      · set v := ω.homeo.symm ⟨z, hz⟩ with hv
        have hvz : (ω.homeo v : Fin 3 → ℝ) = z := by rw [hv, Homeomorph.apply_symm_apply]
        have hcov : Fin.tail (v : Fin 3 → ℝ) ∈ K ∪ L := hKL ▸ hzr.1
        rcases hcov with hk | hl
        · left
          have hl : (v : Fin 3 → ℝ) ∈ lensK := ⟨hk, v.2.2.1, hzr.2.2⟩
          rw [← hvz, show v = ⟨v.1, hlK hl⟩ from rfl, ← hΦr _ hl]
          exact (Φ.mem_imageSet _ _).2 ⟨hk, hzr.2.1, hzr.2.2.trans zero_le_one⟩
        · exact Or.inr (Or.inr ⟨hz, hl, hzr.2⟩)
  have e₁ := hunion φ hψφ fun y hy => (hle y hy).2.2
  have e₂ := hunion φ' hψφ' fun y hy => (hle y hy).2.1.trans (hle y hy).2.2
  rw [← hgrL] at e₂
  exact ⟨((PLHomeo.ofEq e₁).symm.trans G).trans (PLHomeo.ofEq e₂)⟩

end Step

/-! ### The external chart and single-chart cancellation -/

section Lens

/-- The lens is the solid pyramid moved down by one. -/
theorem lensSet_eq_image_pyramid :
    lensSet = (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-Pi.single 0 1)) '' pyramid 2 := by
  rw [ContinuousAffineEquiv.image_eq_preimage_symm]
  ext w
  have h0 : (Pi.single 0 1 : Fin 3 → ℝ) 0 = 1 := by simp
  have ht : Fin.tail ((Pi.single 0 1 : Fin 3 → ℝ) + w) = Fin.tail w := by
    funext i
    simp [Fin.tail, Fin.succ_ne_zero]
  have hs : (ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-Pi.single 0 1)).symm w =
      Pi.single 0 1 + w := by
    rw [ContinuousAffineEquiv.symm_apply_eq]
    change w = -Pi.single 0 1 + (Pi.single 0 1 + w)
    abel
  rw [mem_preimage, hs]
  simp only [ pyramid, mem_ofPred_eq, Pi.add_apply, h0, ht, lensSet, mem_graphRegion,
    closedDisk, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨-, h₁, h₂⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith, by linarith⟩

theorem isSolidPolytope_lensSet : IsSolidPolytope lensSet := by
  rw [lensSet_eq_image_pyramid]
  exact (isSolidPolytope_pyramid (n := 2)).image _

/-- The top of the lens. -/
theorem prism_zero_subset_frontier_lensSet :
    FCT.Geometry.prism {0} (closedDisk 2) ⊆ frontier lensSet := by
  intro w ⟨h0, ht⟩
  have h0' : w 0 = 0 := h0
  have hw : w ∈ lensSet := ⟨ht, by rw [h0']; linarith [norm_le_one_of_mem_closedDisk ht], h0'.le⟩
  refine ⟨subset_closure hw, fun hi => ?_⟩
  have hsub : lensSet ⊆ (fun z : Fin 3 → ℝ => z 0) ⁻¹' Iic 0 := fun z hz => hz.2.2
  have h := interior_mono hsub hi
  rw [← (isOpenMap_eval (0 : Fin 3)).preimage_interior_eq_interior_preimage (continuous_apply 0),
    interior_Iic] at h
  exact (lt_irrefl (0 : ℝ)) (h0' ▸ h)

/-- **The external chart.** If `W` fills `S₂ ⊇ Δ`, some bi-PL chart of the lens onto `W` carries
the top of the lens onto `Δ` along `dΔ`. -/
theorem exists_lensChart {W Δ S₂ : Set (Fin 3 → ℝ)} (hW : IsPLBallFilling 3 S₂ W)
    (dΔ : PLHomeo Δ (closedDisk 2)) (hΔ : Δ ⊆ S₂) : ∃ ω : PLHomeo lensSet W, IsLensChart dΔ ω := by
  have hT := prism_zero_subset_frontier_lensSet
  obtain ⟨ΦL, -, hΦL, -⟩ := isSolidPolytope_lensSet.isPLBallFilling.exists_chart_top
    (PLHomeo.levelPrism 0 (closedDisk 2)) hT
  obtain ⟨ΦW, -, hΦW, -⟩ := hW.exists_chart_top dΔ hΔ
  set χL := ΦL.trans cubePrism with hχL
  set χW := ΦW.trans cubePrism with hχW
  have hTL : FCT.Geometry.prism {0} (closedDisk 2) ⊆ lensSet := hT.trans
    isSolidPolytope_lensSet.isPLBallFilling.subset
  have hTop : FCT.Geometry.prism {1} (closedDisk 2) ⊆ FCT.Geometry.prism (Icc (-1 : ℝ) 1)
      (closedDisk 2) := fun w ⟨h₁, h₂⟩ => ⟨by rw [mem_singleton_iff.1 h₁]; norm_num, h₂⟩
  -- the reference chart of `Δ` onto the top face, through the lens chart
  set ρ : PLHomeo (FCT.Geometry.prism {0} (closedDisk 2)) (FCT.Geometry.prism {1} (closedDisk 2)) :=
    χL.restrictIff hTL hTop hΦL with hρ
  set χΔ := (dΔ.trans (PLHomeo.levelPrism 0 (closedDisk 2)).symm).trans ρ with hχΔ
  have hΔW : Δ ⊆ W := hΔ.trans hW.subset
  have hD₁ : ∀ x : Δ, (χΔ.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔
      (x : Fin 3 → ℝ) ∈ Δ := fun x => ⟨fun _ => x.2, fun _ => (χΔ.homeo x).2⟩
  have hD₂ : ∀ x : W, (χW.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔
      (x : Fin 3 → ℝ) ∈ Δ := hΦW
  set χW' := χΔ.adjust χW hD₁ hD₂ subset_rfl hΔW rfl (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  refine ⟨χL.trans χW'.symm, fun y hy => ?_⟩
  have e := PLHomeo.adjust_apply_of_mem χΔ χW (hD₁ := hD₁) (hD₂ := hD₂) (hDB₁ := subset_rfl)
    (hDB₂ := hΔW) (ht₁ := rfl) (ht₂ := (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1))
    _ (dΔ.homeo.symm ⟨y, hy⟩).2 (hΔW (dΔ.homeo.symm ⟨y, hy⟩).2) (dΔ.homeo.symm ⟨y, hy⟩).2
  have e' : χW'.homeo.symm (χL.homeo ⟨Fin.cons 0 y, zero_cons_mem_lensSet hy⟩) =
      ⟨_, hΔW (dΔ.homeo.symm ⟨y, hy⟩).2⟩ := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    rw [e]
    change _ = ((ρ.homeo ((PLHomeo.levelPrism 0 (closedDisk 2)).homeo.symm
      (dΔ.homeo ⟨_, (dΔ.homeo.symm ⟨y, hy⟩).2⟩))) : Fin 3 → ℝ)
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
    rfl
  change ((χW'.homeo.symm (χL.homeo ⟨Fin.cons 0 y, zero_cons_mem_lensSet hy⟩)) : Fin 3 → ℝ) = _
  rw [e']

end Lens

/-! ### Cancellation from a local collar over the whole disk -/

section Cancel

variable {M W Δ : Set (Fin 3 → ℝ)} {dΔ : PLHomeo Δ (closedDisk 2)} {K L : Set (Fin 2 → ℝ)}

theorem LocalCollar.subset (C : LocalCollar M Δ dΔ (closedDisk 2) L) : Δ ⊆ M := by
  intro x hx
  have := C.chart_zero _ (dΔ.homeo ⟨x, hx⟩).2
  rw [Subtype.coe_eta, Homeomorph.symm_apply_apply] at this
  have h := C.A_subset (C.chart.homeo ⟨_, zero_cons_mem_prism (dΔ.homeo ⟨x, hx⟩).2⟩).2
  rwa [this] at h

theorem IsLensChart.imageSet_lensRegion_zero {ω : PLHomeo lensSet W} (hω : IsLensChart dΔ ω) :
    ω.imageSet (lensRegion fun _ => 0) = Δ := by
  apply Subset.antisymm
  · rintro z ⟨hz, h₁, h₂, h₃⟩
    have h0 : (ω.homeo.symm ⟨z, hz⟩ : Fin 3 → ℝ) 0 = 0 := le_antisymm h₃ (by simpa using h₂)
    have e := hω.apply_of_zero (ω.homeo.symm ⟨z, hz⟩).2 h0
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply] at e
    rw [show z = _ from e]
    exact Subtype.prop _
  · intro x hx
    have := hω _ (dΔ.homeo ⟨x, hx⟩).2
    rw [Subtype.coe_eta, Homeomorph.symm_apply_apply] at this
    change _ = x at this
    rw [← this]
    exact (ω.mem_imageSet _ _).2 (cons_mem_graphRegion.2 ⟨(dΔ.homeo ⟨x, hx⟩).2, by simp, le_rfl⟩)

theorem lensRegion_one_sub_norm : lensRegion (fun y => 1 - ‖y‖) = lensSet := by
  ext w
  simp only [lensRegion, lensSet, mem_graphRegion, neg_sub]

/-- **Cancellation from a single local collar.** If `M ∪ W` is a PL ball, `W` fills `S₂ ⊇ Δ`, `M`
meets `W` only in `Δ`, and `M` has a local product collar over the whole disk `Δ`, then `M` is a
PL ball. -/
theorem LocalCollar.exists_plHomeo {S₂ : Set (Fin 3 → ℝ)}
    (C : LocalCollar M Δ dΔ (closedDisk 2) ∅) (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3)))
    (hW : IsPLBallFilling 3 S₂ W) (hΔ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) :
    Nonempty (PLHomeo M (closedDisk 3)) := by
  obtain ⟨ω, hω⟩ := exists_lensChart hW dΔ hΔ
  have hle : ∀ y ∈ closedDisk 2, 0 ≤ (fun _ => (0 : ℝ)) y ∧ (fun _ => (0 : ℝ)) y ≤
      (fun y : Fin 2 → ℝ => 1 - ‖y‖) y ∧ (fun y : Fin 2 → ℝ => 1 - ‖y‖) y ≤ 1 - ‖y‖ :=
    fun y hy => ⟨le_rfl, by simp [norm_le_one_of_mem_closedDisk hy], le_rfl⟩
  obtain ⟨G⟩ := C.push hω hMW (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
    (isCompact_closedDisk 2) isPolyhedralSet_empty isCompact_empty (union_empty _)
    ((isPLOn_const 1 _).sub (isPLOn_norm_fin _)) (isPLOn_const 0 _) hle (fun _ h => h.elim)
  rw [lensRegion_one_sub_norm, ω.imageSet_self, hω.imageSet_lensRegion_zero,
    union_eq_left.2 C.subset] at G
  exact ⟨G.symm.trans hB.some⟩

/-- **Cancellation from a single local collar, as a filling**: `M` fills its frontier. -/
theorem LocalCollar.isPLBallFilling_frontier {S₂ : Set (Fin 3 → ℝ)}
    (C : LocalCollar M Δ dΔ (closedDisk 2) ∅) (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3)))
    (hW : IsPLBallFilling 3 S₂ W) (hΔ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) :
    IsPLBallFilling 3 (frontier M) M :=
  (C.exists_plHomeo hB hW hΔ hMW).some.isPLBallFilling_frontier

end Cancel

end FCT.Geometry
