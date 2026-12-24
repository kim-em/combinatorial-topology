module

public import FCT.Alexander.LocalCollar

/-!
# Cancelling a ball attached along a disk of a polyhedral PL sphere

**PL form of Hatcher's Lemma 1.3** (Hatcher, *Notes on Basic 3-Manifold Topology*; the nested case
of the recombination in the height induction of the native Alexander theorem, PLAN §5.2 W3,
step 10): let `M ⊆ ℝ³` be a polyhedron whose frontier is a compact polyhedral locally planar
surface `S`, `Δ ⊆ S` a PL disk, and `W` a PL ball filling `S₂ ⊇ Δ` with `M ∩ W ⊆ Δ`. If `M ∪ W` is
a PL ball, so is `M`.

The proof is the push argument of `FCT.Alexander.CollarPush` (Connelly's proof of Brown's collaring
theorem) with finitely many pushes:

* every point of the square `closedDisk 2` (the chart of `Δ`) has a radius `ρ` such that `M` has a
  local collar of `Δ` over every compact polyhedral `K` within `ρ` of it
  (`forall_exists_localCollar`, from the pyramid charts of `FCT.Alexander.LocalCollar` and the
  continuity of the chart);
* finitely many balls `ball yᵢ (ρᵢ / 4)` cover the square; the height of the external collar is
  lowered from `1 - ‖y‖` to `0` in as many steps, the `i`-th step by the PL plBump `plBump yᵢ (ρᵢ / 4)`
  (`1` on `closedBall yᵢ (ρᵢ / 4)`, `0` off `ball yᵢ (ρᵢ / 2)`), each step a push supported in the
  local collar over `closedDisk 2 ∩ closedBall yᵢ (ρᵢ / 2)` (`LocalCollar.push`);
* **`exists_plHomeo_of_localCollars`**: the abstract iteration; **`exists_plHomeo_of_attached`**,
  **`isPLBallFilling_of_attached`**: the cancellation lemma.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Bumps -/

section Bump

/-- The PL plBump: `1` on `closedBall c r`, `0` off `ball c (2 r)` (sup norm). -/
noncomputable def plBump (c : Fin 2 → ℝ) (r : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  min 1 (max 0 (2 - ‖y - c‖ / r))

theorem isPLOn_norm_sub (c : Fin 2 → ℝ) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (fun y : Fin 2 → ℝ => ‖y - c‖) s :=
  ((isPLOn_norm_fin univ).comp (TauCeti.isPLOn_continuousAffineMap
    (ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (-c)).toContinuousAffineMap s)
      fun _ _ => mem_univ _).congr fun y _ => by
    simp only [Function.comp_apply]
    congr 1
    change y - c = -c + y
    abel

theorem isPLOn_plBump (c : Fin 2 → ℝ) (r : ℝ) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (plBump c r) s :=
  ((isPLOn_const 1 s).min ((isPLOn_const 0 s).max ((isPLOn_const 2 s).sub
    (((isPLOn_norm_sub c s).const_mul r⁻¹).congr fun y _ => by simp only; ring)))).congr
    fun y _ => rfl

theorem plBump_nonneg (c : Fin 2 → ℝ) (r : ℝ) (y : Fin 2 → ℝ) : 0 ≤ plBump c r y :=
  le_min zero_le_one (le_max_left _ _)

theorem plBump_le_one (c : Fin 2 → ℝ) (r : ℝ) (y : Fin 2 → ℝ) : plBump c r y ≤ 1 := min_le_left _ _

theorem plBump_eq_one {c y : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) (h : ‖y - c‖ ≤ r) : plBump c r y = 1 := by
  have : 1 ≤ 2 - ‖y - c‖ / r := by linarith [(div_le_one hr).2 h]
  exact min_eq_left (le_max_of_le_right this)

theorem plBump_eq_zero {c y : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ ‖y - c‖) :
    plBump c r y = 0 := by
  have : 2 - ‖y - c‖ / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]; linarith
  rw [plBump, max_eq_left this, min_eq_right zero_le_one]

/-- The maximum of finitely many bumps. -/
noncomputable def plBumpMax : List ((Fin 2 → ℝ) × ℝ) → (Fin 2 → ℝ) → ℝ
  | [] => fun _ => 0
  | p :: l => fun y => max (plBump p.1 p.2 y) (plBumpMax l y)

theorem isPLOn_plBumpMax (l : List ((Fin 2 → ℝ) × ℝ)) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (plBumpMax l) s := by
  induction l with
  | nil => exact isPLOn_const 0 s
  | cons p l ih => exact (isPLOn_plBump p.1 p.2 s).max ih

theorem plBumpMax_nonneg (l : List ((Fin 2 → ℝ) × ℝ)) (y : Fin 2 → ℝ) : 0 ≤ plBumpMax l y := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact le_max_of_le_right ih

theorem plBumpMax_le_one (l : List ((Fin 2 → ℝ) × ℝ)) (y : Fin 2 → ℝ) : plBumpMax l y ≤ 1 := by
  induction l with
  | nil => exact zero_le_one
  | cons p l ih => exact max_le (plBump_le_one _ _ _) ih

theorem plBump_le_plBumpMax {l : List ((Fin 2 → ℝ) × ℝ)} {p : (Fin 2 → ℝ) × ℝ} (hp : p ∈ l)
    (y : Fin 2 → ℝ) : plBump p.1 p.2 y ≤ plBumpMax l y := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    rcases List.mem_cons.1 hp with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The height of the external collar after the pushes along `l`. -/
noncomputable def collarHeight (l : List ((Fin 2 → ℝ) × ℝ)) (y : Fin 2 → ℝ) : ℝ :=
  min (1 - ‖y‖) (1 - plBumpMax l y)

theorem isPLOn_collarHeight (l : List ((Fin 2 → ℝ) × ℝ)) (s : Set (Fin 2 → ℝ)) :
    TauCeti.IsPLOn (collarHeight l) s :=
  ((isPLOn_const 1 s).sub (isPLOn_norm_fin s)).min ((isPLOn_const 1 s).sub (isPLOn_plBumpMax l s))

end Bump

/-! ### Iterated pushes -/

section Iterate

variable {M W Δ S₂ : Set (Fin 3 → ℝ)} {dΔ : PLHomeo Δ (closedDisk 2)}

theorem lensRegion_congr {φ φ' : (Fin 2 → ℝ) → ℝ} (h : ∀ y ∈ closedDisk 2, φ y = φ' y) :
    lensRegion φ = lensRegion φ' := by
  ext w
  simp only [lensRegion, mem_graphRegion]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, by rw [← h _ h₁]; exact h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, by rw [h _ h₁]; exact h₂, h₃⟩

theorem isConvexPolyhedron_closedBall_two (c : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R) :
    TauCeti.IsConvexPolyhedron (closedBall c R) := by
  set A : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (R⁻¹ • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap.comp
      (ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (-c)).toContinuousAffineMap
  have e : closedBall c R = A ⁻¹' closedDisk 2 := by
    ext y
    change _ ↔ R⁻¹ • (-c + y) ∈ closedBall (0 : Fin 2 → ℝ) 1
    rw [mem_closedBall, mem_closedBall_zero_iff, dist_eq_norm, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one, neg_add_eq_sub]
  rw [e]
  exact (isConvexPolyhedron_closedDisk 2).preimage A

/-- The frontier of a closed piece of the square, off the boundary of the square, lies in the
closure of the rest of the square. -/
theorem frontier_subset_closure_sdiff {K : Set (Fin 2 → ℝ)} (hK : IsClosed K)
    (hKD : K ⊆ closedDisk 2) :
    frontier K ⊆ closure (closedDisk 2 \ K) ∪ diskBoundary 2 := by
  intro z hz
  by_cases hz1 : z ∈ diskBoundary 2
  · exact Or.inr hz1
  · left
    have hzK : z ∈ K := hK.frontier_subset hz
    have hzc : z ∈ closure Kᶜ := by
      rw [frontier_eq_closure_inter_closure] at hz; exact hz.2
    have hzD : z ∈ closedDisk 2 := hKD hzK
    have hzb : z ∈ ball (0 : Fin 2 → ℝ) 1 := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hzD)
        fun h => hz1 (mem_sphere_zero_iff_norm.2 h)
    have := isOpen_ball.inter_closure ⟨hzb, hzc⟩
    exact closure_mono (fun w (hw : w ∈ ball (0 : Fin 2 → ℝ) 1 ∩ Kᶜ) =>
      (⟨ball_subset_closedBall hw.1, hw.2⟩ : w ∈ closedDisk 2 \ K)) this

/-- **Cancellation from local collars at every point.** If `M ∪ W` is a PL ball, `W` fills
`S₂ ⊇ Δ`, `Δ ⊆ M` and `M ∩ W ⊆ Δ`, and every point of the chart square of `Δ` has a radius
within which `M` has local collars of `Δ` over all compact polyhedral pieces, then `M` is a PL
ball. -/
theorem exists_plHomeo_of_localCollars (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3)))
    (hW : IsPLBallFilling 3 S₂ W) (hΔ₂ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) (hΔM : Δ ⊆ M)
    (hloc : ∀ y ∈ closedDisk 2, ∃ ρ > 0, ∀ K L : Set (Fin 2 → ℝ), IsPolyhedralSet K →
      IsCompact K → K ⊆ closedDisk 2 → K ⊆ ball y ρ → frontier K ⊆ L ∪ diskBoundary 2 →
        Nonempty (LocalCollar M Δ dΔ K L)) :
    Nonempty (PLHomeo M (closedDisk 3)) := by
  classical
  obtain ⟨ω, hω⟩ := exists_lensChart hW dΔ hΔ₂
  choose ρ hρ hcol using hloc
  set p : closedDisk 2 → (Fin 2 → ℝ) × ℝ := fun y => (y.1, ρ y.1 y.2 / 4) with hp
  have hD := isCompact_closedDisk 2
  have hDp : IsPolyhedralSet (closedDisk 2) := (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover (fun y : closedDisk 2 => ball y.1 (ρ y.1 y.2 / 4))
    (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by linarith [hρ y hy])⟩)
  -- one push, supported over a small piece of the square
  have step : ∀ (y : closedDisk 2) (l : List ((Fin 2 → ℝ) × ℝ)),
      Nonempty (PLHomeo (M ∪ ω.imageSet (lensRegion (collarHeight l)))
        (M ∪ ω.imageSet (lensRegion (collarHeight (p y :: l))))) := by
    intro y l
    set r := ρ y.1 y.2 / 4 with hr
    have hr0 : 0 < r := by linarith [hρ y.1 y.2]
    set K := closedDisk 2 ∩ closedBall y.1 (2 * r) with hK
    set L := closure (closedDisk 2 \ K) with hL
    have hKp : IsPolyhedralSet K := hDp.inter (isConvexPolyhedron_closedBall_two _ (by linarith))
    have hKc : IsCompact K := hD.inter_right isClosed_closedBall
    have hKD : K ⊆ closedDisk 2 := inter_subset_left
    have hKb : K ⊆ ball y.1 (ρ y.1 y.2) := fun z hz => by
      have := mem_closedBall.1 hz.2
      rw [mem_ball]
      linarith [hρ y.1 y.2]
    have hLD : L ⊆ closedDisk 2 := closure_minimal sdiff_subset hD.isClosed
    obtain ⟨C⟩ := hcol y.1 y.2 K L hKp hKc hKD hKb
      (frontier_subset_closure_sdiff hKc.isClosed hKD)
    have hLp : IsPolyhedralSet L := hDp.closure_sdiff hKp
    have hLc : IsCompact L := hD.of_isClosed_subset isClosed_closure hLD
    have hKL : K ∪ L = closedDisk 2 := by
      apply Subset.antisymm (union_subset hKD hLD)
      intro z hz
      by_cases hzK : z ∈ K
      · exact Or.inl hzK
      · exact Or.inr (subset_closure ⟨hz, hzK⟩)
    have hbump0 : ∀ z ∈ L, plBump y.1 r z = 0 := by
      intro z hz
      refine plBump_eq_zero hr0 ?_
      have hsub : closedDisk 2 \ K ⊆ {z | 2 * r ≤ ‖z - y.1‖} := fun w ⟨hw, hwK⟩ => by
        have : w ∉ closedBall y.1 (2 * r) := fun h => hwK ⟨hw, h⟩
        rw [mem_closedBall, dist_eq_norm, not_le] at this
        exact this.le
      exact closure_minimal hsub (isClosed_le continuous_const
        (continuous_norm.comp (continuous_sub_right _))) hz
    have hpy : p y = (y.1, r) := rfl
    rw [hpy]
    refine C.push hω hMW hKp hKc hLp hLc hKL (isPLOn_collarHeight l _) (isPLOn_collarHeight _ _)
      (fun z hz => ?_) (fun z hz => ?_)
    · have h1 := mem_closedBall_zero_iff.1 hz
      have hb := plBump_le_one y.1 r z
      have hm := plBumpMax_le_one l z
      have hmax := max_le hb hm
      have hmax' := le_max_right (plBump y.1 r z) (plBumpMax l z)
      simp only [collarHeight, plBumpMax]
      refine ⟨le_min (by linarith) (by linarith), ?_, min_le_left _ _⟩
      exact min_le_min le_rfl (by linarith)
    · simp only [collarHeight, plBumpMax]
      rw [hbump0 z hz, max_eq_right (plBumpMax_nonneg l z)]
  -- all the pushes
  have chain : ∀ l : List (closedDisk 2),
      Nonempty (PLHomeo (M ∪ W) (M ∪ ω.imageSet (lensRegion (collarHeight (l.map p))))) := by
    intro l
    induction l with
    | nil =>
      have e : lensRegion (collarHeight (([] : List (closedDisk 2)).map p)) = lensSet := by
        rw [← lensRegion_one_sub_norm]
        refine lensRegion_congr fun y hy => ?_
        simp only [List.map_nil, collarHeight, plBumpMax, sub_zero]
        exact min_eq_left (by linarith [norm_nonneg y])
      rw [e, ω.imageSet_self]
      exact ⟨PLHomeo.refl _⟩
    | cons y l ih =>
      obtain ⟨G⟩ := ih
      obtain ⟨G'⟩ := step y (l.map p)
      rw [List.map_cons]
      exact ⟨G.trans G'⟩
  obtain ⟨G⟩ := chain t.toList
  have hend : lensRegion (collarHeight (t.toList.map p)) = lensRegion fun _ => 0 := by
    refine lensRegion_congr fun z hz => ?_
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht hz)
    have hr0 : 0 < ρ y.1 y.2 / 4 := by linarith [hρ y.1 y.2]
    have h1 : plBump (p y).1 (p y).2 z = 1 := by
      refine plBump_eq_one hr0 ?_
      rw [mem_ball, dist_eq_norm] at hzy
      exact hzy.le
    have h2 := plBump_le_plBumpMax (List.mem_map_of_mem (f := p) (Finset.mem_toList.2 hyt)) z
    have h3 := plBumpMax_le_one (t.toList.map p) z
    simp only [collarHeight]
    rw [show plBumpMax (t.toList.map p) z = 1 by linarith, sub_self]
    exact min_eq_right (by linarith [mem_closedBall_zero_iff.1 hz])
  rw [hend, hω.imageSet_lensRegion_zero, union_eq_left.2 hΔM] at G
  exact ⟨G.symm.trans hB.some⟩

end Iterate

/-! ### The cancellation lemma -/

section Cancel

variable {M S W Δ S₂ : Set (Fin 3 → ℝ)}

/-- **Local collars near every point of a disk of the frontier.** -/
theorem forall_exists_localCollar (hMp : IsPolyhedralSet M) (hMS : frontier M = S)
    (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    (dΔ : PLHomeo Δ (closedDisk 2)) (hΔS : Δ ⊆ S) (hMi : ∀ x ∈ Δ, x ∈ closure (interior M)) :
    ∀ y ∈ closedDisk 2, ∃ ρ > 0, ∀ K L : Set (Fin 2 → ℝ), IsPolyhedralSet K →
      IsCompact K → K ⊆ closedDisk 2 → K ⊆ ball y ρ → frontier K ⊆ L ∪ diskBoundary 2 →
        Nonempty (LocalCollar M Δ dΔ K L) := by
  intro y hy
  set x := (dΔ.homeo.symm ⟨y, hy⟩ : Fin 3 → ℝ) with hx
  have hxΔ : x ∈ Δ := Subtype.prop _
  obtain ⟨δ, σ, hσ⟩ := (eventually_isPyramidChart hMp hMS hS hSp hSc (hΔS hxΔ) (hMi x hxΔ)).exists
  obtain ⟨e, he, heΔ⟩ := dΔ.isPLEquiv.pl_symm
  have hcont : ContinuousWithinAt e (closedDisk 2) y := he.continuousOn y hy
  obtain ⟨ρ, hρ, hρe⟩ := Metric.continuousWithinAt_iff.1 hcont δ hσ.1
  refine ⟨ρ, hρ, fun K L hKp hKc hKD hKb hfr => ?_⟩
  refine hσ.nonempty_localCollar hMp hΔS hKp hKc hKD (fun z hz => ?_) hfr
  have h := hρe (hKD hz) (mem_ball.1 (hKb hz))
  rw [heΔ ⟨z, hKD hz⟩, heΔ ⟨y, hy⟩] at h
  exact mem_ball.2 h

/-- **Cancelling a ball attached along a disk (PL Hatcher Lemma 1.3).** Let `M ⊆ ℝ³` be a
polyhedron whose frontier is a compact polyhedral locally planar surface `S` (for instance a
polyhedral PL 2-sphere), `Δ ⊆ S` a PL disk of limit points of the interior of `M`, and `W` a PL
ball filling `S₂ ⊇ Δ` with `M ∩ W ⊆ Δ`. If `M ∪ W` is a PL ball, so is `M`. -/
theorem exists_plHomeo_of_attached (hMp : IsPolyhedralSet M) (hMS : frontier M = S)
    (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    (dΔ : PLHomeo Δ (closedDisk 2)) (hΔS : Δ ⊆ S) (hMi : ∀ x ∈ Δ, x ∈ closure (interior M))
    (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hΔ₂ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) : Nonempty (PLHomeo M (closedDisk 3)) := by
  have hΔM : Δ ⊆ M := hΔS.trans (hMS ▸ hMp.isClosed.frontier_subset)
  exact exists_plHomeo_of_localCollars hB hW hΔ₂ hMW hΔM
    (forall_exists_localCollar hMp hMS hS hSp hSc dΔ hΔS hMi)

/-- **Cancelling a ball attached along a disk, as a filling**: `M` fills `S`. -/
theorem isPLBallFilling_of_attached (hMp : IsPolyhedralSet M) (hMS : frontier M = S)
    (hS : IsLocallyPlanar S) (hSp : IsPolyhedralSet S) (hSc : IsCompact S)
    (dΔ : PLHomeo Δ (closedDisk 2)) (hΔS : Δ ⊆ S) (hMi : ∀ x ∈ Δ, x ∈ closure (interior M))
    (hB : Nonempty (PLHomeo (M ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hΔ₂ : Δ ⊆ S₂) (hMW : M ∩ W ⊆ Δ) : IsPLBallFilling 3 S M := by
  rw [← hMS]
  exact (exists_plHomeo_of_attached hMp hMS hS hSp hSc dΔ hΔS hMi hB hW hΔ₂
    hMW).some.isPLBallFilling_frontier

end Cancel

end FCT.Geometry
