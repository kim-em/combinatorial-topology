module

public import FCT.Alexander.PLArith

/-!
# Piecewise linear maps of prisms between cuts

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6): two linear meshes with the same truss are related by a
piecewise linear framed homeomorphism, built prism by prism over the simplices of a common
subdivision of the bases.

Over a base point `x`, the cuts of a linear mesh are finitely many heights `h₀ x ≤ ⋯ ≤ h_N x`,
affine in `x`.  Rescaling each fibre affinely between consecutive cuts is not piecewise linear in
`x` (the slope is a ratio of affine functions).  Instead we interpolate through nodes whose
consecutive target differences are fixed multiples `ρ_k` of the source differences.  The fibre map
`t ↦ interp N (h · x) ρ (c x) t` is then affine, jointly in `(x, t)`, on each cell
`h_k x ≤ t ≤ h_{k+1} x`: these cells are the simplices of a triangulation of the prism compatible
with both cut systems, and the map is simplexwise linear.  Choosing the nodes along a monotone
lattice path through the cut points over the vertices of a base simplex (each step moves one vertex
up by one cut) makes every ratio `ρ_k` a constant, namely a ratio of fibre lengths over a single
vertex.

* **`PLPrism.interp`**: the interpolation `c + min (t - u 0) 0 + Σ_{j<N} ρ_j (clamp_j t - u j) +
  max (t - u N) 0`, a single formula, so no case split is needed to define it.
* **`PLPrism.interp_eq_of_mem`**, `interp_eq_of_le`, `interp_eq_of_ge`: it is affine on each cell
  and of slope one outside; `interp_node`: it takes `u k` to the target node `tgt u ρ c k`.
* **`PLPrism.interp_tgt_interp`**, `interp_interp_tgt`: the interpolation through the target nodes
  with the inverse slopes is its inverse; **`strictMono_interp`**.
* **`PLPrism.isPLOn_fibreMap`**: with nodes and base value piecewise linear in the base point, the
  map `(x, t) ↦ interp N (h · x) ρ (c x) t` is piecewise linear on `E × ℝ`
  (Tau Ceti `IsPLOn`), and so is its inverse (`isPLOn_fibreMapInv`).
-/

@[expose] public section

noncomputable section

open Set Function Finset

namespace FCT.Mesh.PLPrism

/-! ### Interpolation on the line -/

/-- `t` clamped to `[a, b]`. -/
def clamp (a b t : ℝ) : ℝ := max a (min t b)

lemma clamp_of_le {a b t : ℝ} (_hab : a ≤ b) (ht : t ≤ a) : clamp a b t = a :=
  max_eq_left ((min_le_left t b).trans ht)

lemma clamp_of_ge {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) : clamp a b t = b := by
  rw [clamp, min_eq_right ht, max_eq_right hab]

lemma clamp_of_mem {a b t : ℝ} (h₁ : a ≤ t) (h₂ : t ≤ b) : clamp a b t = t := by
  rw [clamp, min_eq_left h₂, max_eq_right h₁]

lemma monotone_clamp (a b : ℝ) : Monotone (clamp a b) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min h le_rfl)

/-- The target nodes: `tgt u ρ c k = c + Σ_{j<k} ρ_j (u (j+1) - u j)`. -/
def tgt (u ρ : ℕ → ℝ) (c : ℝ) (k : ℕ) : ℝ := c + ∑ j ∈ range k, ρ j * (u (j + 1) - u j)

lemma tgt_zero (u ρ : ℕ → ℝ) (c : ℝ) : tgt u ρ c 0 = c := by simp [tgt]

lemma tgt_succ (u ρ : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    tgt u ρ c (k + 1) = tgt u ρ c k + ρ k * (u (k + 1) - u k) := by
  simp only [tgt, sum_range_succ]; ring

/-- **The interpolation** through the nodes `u 0, …, u N` with slopes `ρ 0, …, ρ (N-1)` between
them, value `c` at `u 0`, and slope one outside `[u 0, u N]`. -/
def interp (N : ℕ) (u ρ : ℕ → ℝ) (c t : ℝ) : ℝ :=
  c + min (t - u 0) 0 + ∑ j ∈ range N, ρ j * (clamp (u j) (u (j + 1)) t - u j) +
    max (t - u N) 0

variable {N : ℕ} {u ρ : ℕ → ℝ} {c t : ℝ}

/-- The nodes are ordered. -/
def Ordered (N : ℕ) (u : ℕ → ℝ) : Prop := ∀ j < N, u j ≤ u (j + 1)

lemma Ordered.le (hu : Ordered N u) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hu j (by omega))

lemma interp_congr {u' : ℕ → ℝ} (h : ∀ k ≤ N, u k = u' k) (ρ : ℕ → ℝ) (c t : ℝ) :
    interp N u ρ c t = interp N u' ρ c t := by
  unfold interp
  rw [h 0 (Nat.zero_le _), h N le_rfl]
  congr 2
  exact sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [h j hj.le, h (j + 1) hj]

lemma tgt_congr {u' : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, u i = u' i) (ρ : ℕ → ℝ) (c : ℝ) :
    tgt u ρ c k = tgt u' ρ c k := by
  unfold tgt
  congr 1
  exact sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [h j hj.le, h (j + 1) hj]

/-- **On the cell `[u k, u (k+1)]` the interpolation is affine** with slope `ρ k`. -/
lemma interp_eq_of_mem (hu : Ordered N u) {k : ℕ} (hk : k < N) (h₁ : u k ≤ t)
    (h₂ : t ≤ u (k + 1)) : interp N u ρ c t = tgt u ρ c k + ρ k * (t - u k) := by
  have hmin : min (t - u 0) 0 = 0 :=
    min_eq_right (sub_nonneg.2 ((hu.le (Nat.zero_le k) hk.le).trans h₁))
  have hmax : max (t - u N) 0 = 0 :=
    max_eq_right (sub_nonpos.2 (h₂.trans (hu.le (by omega) le_rfl)))
  have hsplit : ∑ j ∈ range N, ρ j * (clamp (u j) (u (j + 1)) t - u j) =
      (∑ j ∈ range k, ρ j * (u (j + 1) - u j)) + ρ k * (t - u k) := by
    rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ N by omega), sum_range_succ,
      clamp_of_mem h₁ h₂]
    have h0 : ∑ j ∈ Ico (k + 1) N, ρ j * (clamp (u j) (u (j + 1)) t - u j) = 0 :=
      sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        rw [clamp_of_le (hu j hj.2) (h₂.trans (hu.le hj.1 hj.2.le)), sub_self, mul_zero]
    rw [h0, add_zero]
    congr 1
    exact sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [clamp_of_ge (hu j (by omega)) ((hu.le (by omega) (by omega)).trans h₁)]
  rw [interp, hmin, hmax, hsplit, tgt]
  ring

/-- Below the first node the interpolation is a translation. -/
lemma interp_eq_of_le (hu : Ordered N u) (ht : t ≤ u 0) : interp N u ρ c t = c + (t - u 0) := by
  have hsum : ∑ j ∈ range N, ρ j * (clamp (u j) (u (j + 1)) t - u j) = 0 :=
    sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [clamp_of_le (hu j hj) (ht.trans (hu.le (Nat.zero_le j) hj.le)), sub_self, mul_zero]
  have hmax : max (t - u N) 0 = 0 :=
    max_eq_right (sub_nonpos.2 (ht.trans (hu.le (Nat.zero_le N) le_rfl)))
  rw [interp, hsum, hmax, min_eq_left (sub_nonpos.2 ht)]
  ring

/-- Above the last node the interpolation is a translation. -/
lemma interp_eq_of_ge (hu : Ordered N u) (ht : u N ≤ t) :
    interp N u ρ c t = tgt u ρ c N + (t - u N) := by
  have hsum : ∑ j ∈ range N, ρ j * (clamp (u j) (u (j + 1)) t - u j) =
      ∑ j ∈ range N, ρ j * (u (j + 1) - u j) :=
    sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [clamp_of_ge (hu j hj) ((hu.le (by omega) le_rfl).trans ht)]
  have hmin : min (t - u 0) 0 = 0 :=
    min_eq_right (sub_nonneg.2 ((hu.le (Nat.zero_le N) le_rfl).trans ht))
  rw [interp, hsum, hmin, max_eq_left (sub_nonneg.2 ht), tgt]
  ring

/-- Every point is below the first node, above the last, or in a cell. -/
lemma cases_cell (N : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    t ≤ u 0 ∨ u N ≤ t ∨ ∃ k < N, u k ≤ t ∧ t ≤ u (k + 1) := by
  classical
  by_cases h₀ : t ≤ u 0
  · exact Or.inl h₀
  by_cases hN : u N ≤ t
  · exact Or.inr (Or.inl hN)
  rw [not_le] at h₀ hN
  have hex : ∃ k, t ≤ u k := ⟨N, hN.le⟩
  have hk₀t : t ≤ u (Nat.find hex) := Nat.find_spec hex
  have hk₀N : Nat.find hex ≤ N := Nat.find_min' hex hN.le
  have hk₀0 : Nat.find hex ≠ 0 := fun h ↦ by rw [h] at hk₀t; exact absurd hk₀t (not_le.2 h₀)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk₀0
  rw [hk] at hk₀t hk₀N
  refine Or.inr (Or.inr ⟨k, by omega, ?_, hk₀t⟩)
  have := Nat.find_min hex (show k < Nat.find hex by omega)
  exact (not_le.1 this).le

/-- **The interpolation takes the nodes to the target nodes.** -/
lemma interp_node (hu : Ordered N u) {k : ℕ} (hk : k ≤ N) : interp N u ρ c (u k) = tgt u ρ c k := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [interp_eq_of_mem hu hk le_rfl (hu k hk), sub_self, mul_zero, add_zero]
  · rw [interp_eq_of_ge hu le_rfl, sub_self, add_zero]

lemma monotone_interp (hρ : ∀ j < N, 0 ≤ ρ j) : Monotone (interp N u ρ c) := by
  intro t t' h
  unfold interp
  refine add_le_add (add_le_add (add_le_add le_rfl (min_le_min (by linarith) le_rfl)) ?_)
    (max_le_max (by linarith) le_rfl)
  exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_right (monotone_clamp _ _ h) _) (hρ j (Finset.mem_range.1 hj))

/-- The target nodes are ordered. -/
lemma Ordered.tgt (hu : Ordered N u) (hρ : ∀ j < N, 0 ≤ ρ j) : Ordered N (tgt u ρ c) :=
  fun j hj ↦ by
    rw [tgt_succ]
    exact le_add_of_nonneg_right (mul_nonneg (hρ j hj) (sub_nonneg.2 (hu j hj)))

/-- The target nodes of the target nodes, with the inverse slopes, are the nodes. -/
lemma tgt_tgt (hρ : ∀ j < N, ρ j ≠ 0) {k : ℕ} (hk : k ≤ N) :
    tgt (tgt u ρ c) (fun j ↦ (ρ j)⁻¹) (u 0) k = u k := by
  induction k with
  | zero => exact tgt_zero _ _ _
  | succ k ih =>
    rw [tgt_succ, ih (by omega), tgt_succ, add_sub_cancel_left, ← mul_assoc,
      inv_mul_cancel₀ (hρ k (by omega)), one_mul, add_sub_cancel]

/-- **The interpolation through the target nodes with the inverse slopes is a left inverse.** -/
theorem interp_tgt_interp (hu : Ordered N u) (hρ : ∀ j < N, 0 < ρ j) (t : ℝ) :
    interp N (tgt u ρ c) (fun j ↦ (ρ j)⁻¹) (u 0) (interp N u ρ c t) = t := by
  have hv : Ordered N (tgt u ρ c) := hu.tgt fun j hj ↦ (hρ j hj).le
  have hρ' : ∀ j < N, ρ j ≠ 0 := fun j hj ↦ (hρ j hj).ne'
  rcases cases_cell N u t with h | h | ⟨k, hk, h₁, h₂⟩
  · rw [interp_eq_of_le hu h, interp_eq_of_le hv (by rw [tgt_zero]; linarith), tgt_zero]
    ring
  · rw [interp_eq_of_ge hu h, interp_eq_of_ge hv (by linarith), tgt_tgt hρ' le_rfl]
    ring
  · rw [interp_eq_of_mem hu hk h₁ h₂]
    have hd : 0 ≤ ρ k * (t - u k) := mul_nonneg (hρ k hk).le (sub_nonneg.2 h₁)
    have hd' : ρ k * (t - u k) ≤ ρ k * (u (k + 1) - u k) :=
      mul_le_mul_of_nonneg_left (by linarith) (hρ k hk).le
    rw [interp_eq_of_mem hv hk (by linarith) (by rw [tgt_succ]; linarith),
      tgt_tgt hρ' hk.le, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ (hρ' k hk), one_mul]
    ring

/-- **The interpolation through the target nodes with the inverse slopes is a right inverse.** -/
theorem interp_interp_tgt (hu : Ordered N u) (hρ : ∀ j < N, 0 < ρ j) (s : ℝ) :
    interp N u ρ c (interp N (tgt u ρ c) (fun j ↦ (ρ j)⁻¹) (u 0) s) = s := by
  have hv : Ordered N (tgt u ρ c) := hu.tgt fun j hj ↦ (hρ j hj).le
  have hρ' : ∀ j < N, 0 < (ρ j)⁻¹ := fun j hj ↦ inv_pos.2 (hρ j hj)
  have h := interp_tgt_interp (c := u 0) hv hρ' s
  rw [tgt_zero, interp_congr (fun k hk ↦ tgt_tgt (fun j hj ↦ (hρ j hj).ne') hk)] at h
  simpa only [inv_inv] using h

theorem strictMono_interp (hu : Ordered N u) (hρ : ∀ j < N, 0 < ρ j) :
    StrictMono (interp N u ρ c) :=
  (monotone_interp fun j hj ↦ (hρ j hj).le).strictMono_of_injective
    (LeftInverse.injective (g := interp N (tgt u ρ c) (fun j ↦ (ρ j)⁻¹) (u 0))
      (interp_tgt_interp hu hρ))

/-! ### Piecewise linearity in the base point -/

section PL

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {s : Set E}

open FCT.Geometry

lemma _root_.TauCeti.IsPLOn.finsetSum {ι : Type*} {f : ι → E → ℝ} (S : Finset ι)
    (hf : ∀ i ∈ S, TauCeti.IsPLOn (f i) s) : TauCeti.IsPLOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isPLOn_const 0 s
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a S)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **The fibre interpolation is piecewise linear in the base point and the height**, when the
nodes and the base value are piecewise linear in the base point. -/
theorem isPLOn_interp {h : ℕ → E → ℝ} {c : E → ℝ} {g : E → ℝ}
    (hh : ∀ k ≤ N, TauCeti.IsPLOn (h k) s) (hc : TauCeti.IsPLOn c s)
    (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x ↦ interp N (fun k ↦ h k x) ρ (c x) (g x)) s := by
  unfold interp clamp
  refine ((hc.add ((hg.sub (hh 0 (Nat.zero_le _))).min (isPLOn_const 0 s))).add
    (TauCeti.IsPLOn.finsetSum _ fun j hj ↦ ?_)).add
      ((hg.sub (hh N le_rfl)).max (isPLOn_const 0 s))
  have hj : j < N := Finset.mem_range.1 hj
  exact (((hh j hj.le).max (hg.min (hh (j + 1) hj))).sub (hh j hj.le)).const_mul (ρ j)

/-- The target nodes are piecewise linear in the base point. -/
theorem isPLOn_tgt {h : ℕ → E → ℝ} {c : E → ℝ} (k : ℕ) (hh : ∀ i ≤ k, TauCeti.IsPLOn (h i) s)
    (hc : TauCeti.IsPLOn c s) : TauCeti.IsPLOn (fun x ↦ tgt (fun i ↦ h i x) ρ (c x) k) s := by
  unfold tgt
  exact hc.add (TauCeti.IsPLOn.finsetSum _ fun j hj ↦ by
    have hj : j < k := Finset.mem_range.1 hj
    exact ((hh (j + 1) hj).sub (hh j hj.le)).const_mul (ρ j))

/-- **The fibre map of a prism**: `(x, t) ↦ interp N (h · x) ρ (c x) t`. -/
def fibreMap (N : ℕ) (h : ℕ → E → ℝ) (ρ : ℕ → ℝ) (c : E → ℝ) (p : E × ℝ) : ℝ :=
  interp N (fun k ↦ h k p.1) ρ (c p.1) p.2

/-- **The inverse fibre map**: the interpolation through the target nodes with inverse slopes. -/
def fibreMapInv (N : ℕ) (h : ℕ → E → ℝ) (ρ : ℕ → ℝ) (c : E → ℝ) (p : E × ℝ) : ℝ :=
  interp N (tgt (fun k ↦ h k p.1) ρ (c p.1)) (fun j ↦ (ρ j)⁻¹) (h 0 p.1) p.2

theorem isPLOn_fibreMap {h : ℕ → E → ℝ} {c : E → ℝ} (hh : ∀ k ≤ N, TauCeti.IsPLOn (h k) univ)
    (hc : TauCeti.IsPLOn c univ) : TauCeti.IsPLOn (fibreMap N h ρ c) univ := by
  have hfst : ∀ {f : E → ℝ}, TauCeti.IsPLOn f univ →
      TauCeti.IsPLOn (fun p : E × ℝ ↦ f p.1) univ := fun hf ↦
    hf.comp (TauCeti.isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ) fun _ _ ↦ mem_univ _
  exact isPLOn_interp (fun k hk ↦ hfst (hh k hk)) (hfst hc)
    (TauCeti.isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap univ)

theorem isPLOn_fibreMapInv {h : ℕ → E → ℝ} {c : E → ℝ}
    (hh : ∀ k ≤ N, TauCeti.IsPLOn (h k) univ) (hc : TauCeti.IsPLOn c univ) :
    TauCeti.IsPLOn (fibreMapInv N h ρ c) univ := by
  have hfst : ∀ {f : E → ℝ}, TauCeti.IsPLOn f univ →
      TauCeti.IsPLOn (fun p : E × ℝ ↦ f p.1) univ := fun hf ↦
    hf.comp (TauCeti.isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap univ) fun _ _ ↦ mem_univ _
  exact isPLOn_interp (fun k hk ↦ hfst (isPLOn_tgt k (fun i hi ↦ hh i (hi.trans hk)) hc))
    (hfst (hh 0 (Nat.zero_le _)))
    (TauCeti.isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap univ)

variable {h : ℕ → E → ℝ} {c : E → ℝ}

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
theorem fibreMapInv_fibreMap {x : E} (hu : Ordered N fun k ↦ h k x) (hρ : ∀ j < N, 0 < ρ j)
    (t : ℝ) : fibreMapInv N h ρ c (x, fibreMap N h ρ c (x, t)) = t :=
  interp_tgt_interp hu hρ t

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
theorem fibreMap_fibreMapInv {x : E} (hu : Ordered N fun k ↦ h k x) (hρ : ∀ j < N, 0 < ρ j)
    (s : ℝ) : fibreMap N h ρ c (x, fibreMapInv N h ρ c (x, s)) = s :=
  interp_interp_tgt hu hρ s

end PL

end FCT.Mesh.PLPrism
