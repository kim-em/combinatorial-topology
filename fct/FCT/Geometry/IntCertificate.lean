module

public import FCT.Geometry.RayCertificate
public import FCT.Geometry.MarkedPair

/-!
# Integer ray certificates

Ray certificates (`FCT.Geometry.IsRayCert`) and the per-facet marks conditions of
`STower.standardSpherePair_of_isRayCert`, read off integer data, so that concrete certificates
are checked by `decide`.

* `intForm a`: the real linear form of an integer vector, with
  `intForm a (↑b) = ↑(idot a b)` (`intForm_cast`).
* `linearIndepOn_of_duals`: a family of integer vectors with a dual family (`idot (d v) (u w) = 0`
  exactly when `w ≠ v`) is linearly independent over `ℝ`.
* **`isRayCert_of_int`**: the convex-position certificate (`isRayCert_of_normals`) with integer
  vectors, normals, heights and duals.
* `mem_coordinatePlane_of_int` and `exists_form_of_int`: the marks conditions, for integer
  vectors and integer forms that vanish on the first `s` coordinates.
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {r : ℕ}

/-- The integer dot product. -/
def idot (a b : Fin r → ℤ) : ℤ := ∑ k, a k * b k

/-- The real linear form of an integer vector. -/
noncomputable def intForm (a : Fin r → ℤ) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, (a k : ℝ) • LinearMap.proj k

lemma intForm_apply (a : Fin r → ℤ) (x : Fin r → ℝ) : intForm a x = ∑ k, (a k : ℝ) * x k := by
  simp [intForm]

/-- The real vector of an integer vector. -/
def realVec (b : Fin r → ℤ) : Fin r → ℝ := fun k => (b k : ℝ)

lemma intForm_cast (a b : Fin r → ℤ) : intForm a (realVec b) = (idot a b : ℝ) := by
  simp [intForm_apply, idot, realVec]

variable {V ι : Type*} [Fintype V]

omit [Fintype V] in
/-- **Integer vectors with duals are linearly independent.** -/
theorem linearIndepOn_of_duals {s : Finset V} (u : V → Fin r → ℤ) (d : V → Fin r → ℤ)
    (h : ∀ v ∈ s, ∀ w ∈ s, (idot (d v) (u w) = 0 ↔ w ≠ v)) :
    LinearIndepOn ℝ (fun v => realVec (u v)) (s : Set V) := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hsum
  ext v
  by_contra hv
  have hvs : v ∈ s := hl (Finsupp.mem_support_iff.2 hv)
  have happ := congrArg (intForm (d v)) hsum
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at happ
  rw [Finsupp.sum, Finset.sum_eq_single v] at happ
  · rw [map_smul, intForm_cast, smul_eq_mul] at happ
    have hd : (idot (d v) (u v) : ℝ) ≠ 0 := by
      exact_mod_cast fun h0 => ((h v hvs v hvs).1 h0) rfl
    exact hv (by simpa [hd] using happ)
  · intro w hw hwv
    have hws : w ∈ s := hl hw
    rw [map_smul, intForm_cast, (h v hvs w hws).2 hwv]
    simp
  · intro hv'
    exact absurd (Finsupp.mem_support_iff.2 hv) hv'

omit [Fintype V] in
/-- **The integer convex-position certificate.**  Integer vectors `u`, facets in a vertex set
`S`, with integer duals on each facet and integer normals `nrm i` of positive height `c i`, equal
to `c i` on the facet and smaller at the other vertices of `S`, form a ray certificate. -/
theorem isRayCert_of_int (u : V → Fin r → ℤ) (F : ι → Finset V) (S : Finset V)
    (hFS : ∀ i, F i ⊆ S) (d : ι → V → Fin r → ℤ)
    (hd : ∀ i, ∀ v ∈ F i, ∀ w ∈ F i, (idot (d i v) (u w) = 0 ↔ w ≠ v))
    (nrm : ι → Fin r → ℤ) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (heq : ∀ i, ∀ v ∈ F i, idot (nrm i) (u v) = c i)
    (hlt : ∀ i, ∀ v ∈ S, v ∉ F i → idot (nrm i) (u v) < c i) :
    IsRayCert (fun v => realVec (u v)) F :=
  isRayCert_of_normals S hFS (fun i => linearIndepOn_of_duals u (d i) (hd i))
    (fun i => intForm (nrm i)) (fun i => (c i : ℝ)) (fun i => by exact_mod_cast hc i)
    (fun i v hv => by rw [intForm_cast, heq i v hv])
    (fun i v hv hvi => by rw [intForm_cast]; exact_mod_cast hlt i v hv hvi)

/-- An integer vector vanishing from coordinate `s` on lies in `ℝˢ`. -/
lemma mem_coordinatePlane_of_int {s : ℕ} (b : Fin r → ℤ) (h : ∀ k : Fin r, s ≤ k.val → b k = 0) :
    realVec b ∈ coordinatePlane r s := fun k hk => by simp [realVec, h k hk]

omit [Fintype V] in
/-- **An integer form vanishing on `ℝˢ`**, positive at the given integer vectors. -/
lemma exists_form_of_int {s : ℕ} (a : Fin r → ℤ) (ha : ∀ k : Fin r, k.val < s → a k = 0)
    (P : V → Prop) (u : V → Fin r → ℤ) (hpos : ∀ v, P v → 0 < idot a (u v)) :
    ∃ ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ coordinatePlane r s, ℓ x = 0) ∧
      ∀ v, P v → 0 < ℓ (realVec (u v)) := by
  refine ⟨intForm a, fun x hx => ?_, fun v hv => ?_⟩
  · rw [intForm_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < s
    · simp [ha k hk]
    · simp [hx k (by omega)]
  · rw [intForm_cast]; exact_mod_cast hpos v hv

end FCT.Geometry
