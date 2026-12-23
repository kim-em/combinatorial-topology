module

public import FCT.ManifoldDiagram.FramedConicalOne

/-!
# Framed conicality is local (MD arXiv:2208.13758, Defn. 2.1.3; Lemma 2.3.1, Thm. 2.3.3)

Both directions of MD's proof of Thm. 2.3.3, and the proof of Lemma 2.3.1, pass between
framed conical neighbourhoods in a stratification and in its open submeshes (open stars of cells).
This file proves the topological half of that passage, in every dimension.

* `NMesh.contract c λ`: the contraction `q ↦ λ q + (1 - λ) c` of the open cube towards `c`,
  stagewise.  For `0 < λ ≤ 1` it maps the cube into itself, and on the top stage it is an open
  embedding (`isOpenEmbedding_contractCube`).
* `NMesh.FramedConicalWithin Z f z W`: framed conicality at `z` by a neighbourhood whose image lies
  in `W`.
* **`NMesh.FramedConicalAt.within`**, **`NMesh.framedConicalAt_iff_within`**: framed conical
  neighbourhoods can be shrunk into any neighbourhood of `z`, by contracting the cube towards the
  preimage of `z`.  The cone factor only scales, and cone stratifications are invariant under
  scaling, so the contracted neighbourhood is again a substratification.
* **`NMesh.framedConicalAt_iff_of_subset`**: if the stages `Z'` lie in `Z`, are closed under the
  coordinate projections, and `Z'` is open in `Z` at the top, then a stratification of `Z'` that
  matches `f` is framed conical at a point iff `f` is.  So framed conicality only depends on an
  open neighbourhood with projection-closed stages.
* **`isOpen_setOf_fpos_le`**: for a stratification with finitely many strata, the open star of a
  stratum (the points whose stratum lies below it in the entrance path order, faces ordered
  generic `≤` special) is open.  **`NMesh.framedConicalAt_iff_within_star`**: for a stratification
  refined by a mesh, framed conicality at `z` can be witnessed inside the open star of the cell of
  `z`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Set.Notation

namespace FCT.Mesh

/-! ### Open stars -/

/-- **Open stars are open**: for a stratification with finitely many strata, the points whose
stratum lies below `x` in the entrance path order form an open set.  Its complement is a finite
union of strata `t` with `t ≰ x`, and is closed because a point in its closure lies above one of
them. -/
theorem isOpen_setOf_fpos_le {X J : Type*} [TopologicalSpace X] {τ : X → J}
    [Fact (IsEntrAntisymm τ)] (hfin : (range τ).Finite) (x : FPos τ) :
    IsOpen {p | FPos.of τ p ≤ x} := by
  have hC : IsClosed (FPos.pts {t : FPos τ | ¬ t ≤ x}) := by
    refine closure_subset_iff_isClosed.1 fun w hw => ?_
    obtain ⟨t, ht, htw⟩ := FPos.exists_le_of_mem_closure hfin _ hw
    exact fun hwx => ht (htw.trans hwx)
  have e : {p | FPos.of τ p ≤ x} = (FPos.pts {t : FPos τ | ¬ t ≤ x})ᶜ := by
    ext p
    simp [FPos.pts]
  rw [e]
  exact hC.isOpen_compl

namespace NMesh

variable {n : ℕ}

/-! ### Contracting the cube -/

/-- **The contraction of the cube towards `c`** at stage `k`: `q ↦ λ q + (1 - λ) c`. -/
def contract (c : Fin n → ℝ) (lam : ℝ) (k : Fin (n + 1)) (q : Fin k → ℝ) : Fin k → ℝ :=
  fun i => lam * q i + (1 - lam) * c ⟨i, by omega⟩

lemma contract_mem {c : Fin n → ℝ} (hc : c ∈ openCube n) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (k : Fin (n + 1)) (q : openCube k) : contract c lam k q.1 ∈ openCube k := fun i => by
  obtain ⟨hq₁, hq₂⟩ := q.2 i
  obtain ⟨hc₁, hc₂⟩ := hc ⟨i, by omega⟩
  have : 0 ≤ 1 - lam := by linarith
  constructor <;> simp only [contract] <;> nlinarith

/-- The contraction on the cube at stage `k`. -/
def contractCube {c : Fin n → ℝ} (hc : c ∈ openCube n) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (k : Fin (n + 1)) (q : openCube k) : openCube k :=
  ⟨contract c lam k q.1, contract_mem hc h0 h1 k q⟩

lemma init_contract (c : Fin n → ℝ) (lam : ℝ) (k : ℕ) (hk : k < n) (q : Fin (k + 1) → ℝ) :
    Fin.init (contract c lam ⟨k + 1, by omega⟩ q) = contract c lam ⟨k, by omega⟩ (Fin.init q) :=
  rfl

lemma contract_self (c : Fin n → ℝ) (lam : ℝ) : contract c lam (Fin.last n) c = c :=
  funext fun i => by change lam * c i + (1 - lam) * c i = c i; ring

/-- **The contraction of the top cube is an open embedding**: it is the restriction of an affine
homeomorphism of `ℝⁿ`. -/
lemma isOpenEmbedding_contractCube {c : Fin n → ℝ} (hc : c ∈ openCube n) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) : IsOpenEmbedding (contractCube hc h0 h1 (Fin.last n)) := by
  have hO := (isOpen_openCube n).isOpenEmbedding_subtypeVal
  rw [← IsOpenEmbedding.of_comp_iff _ hO]
  let A : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero lam h0.ne').trans (Homeomorph.addRight ((1 - lam) • c))
  have e : Subtype.val ∘ contractCube hc h0 h1 (Fin.last n) = A ∘ Subtype.val := by
    funext q
    funext i
    simp [A, contractCube, contract, Homeomorph.smulOfNeZero]
  have h : IsOpenEmbedding (Subtype.val ∘ contractCube hc h0 h1 (Fin.last n)) := by
    rw [e]; exact A.isOpenEmbedding.comp hO
  exact h

/-- `dist (contract q) c = λ · dist q c`, bounded by `2 λ` on the cube. -/
lemma dist_contract_lt {c : Fin n → ℝ} (hc : c ∈ openCube n) {lam : ℝ} (h0 : 0 < lam)
    (q : openCube n) : dist (contract c lam (Fin.last n) q.1) c < 2 * lam + lam := by
  refine (dist_pi_lt_iff (by linarith)).2 fun i => ?_
  obtain ⟨hq₁, hq₂⟩ := q.2 i
  obtain ⟨hc₁, hc₂⟩ := hc i
  rw [Real.dist_eq]
  have e : contract c lam (Fin.last n) q.1 i - c i = lam * (q.1 i - c i) := by
    simp only [contract]
    have : (⟨i, by omega⟩ : Fin n) = i := rfl
    rw [this]; ring
  rw [e, abs_mul, abs_of_pos h0]
  have : |q.1 i - c i| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  nlinarith

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}

/-- **The contraction of a framed embedding** towards `c`. -/
def FramedEmb.contract (U : FramedEmb Z) {c : Fin n → ℝ} (hc : c ∈ openCube n) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) : FramedEmb Z where
  φ k q := U.φ k (contractCube hc h0 h1 k q)
  framed k hk p := by
    rw [U.framed k hk]
    rfl
  isOpenEmbedding := U.isOpenEmbedding.comp (isOpenEmbedding_contractCube hc h0 h1)

/-! ### Shrinking framed conical neighbourhoods -/

/-- **Framed conicality within `W`**: framed conicality at `z` (MD Defn. 2.1.3) by a neighbourhood
whose image lies in `W`. -/
def FramedConicalWithin (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (f : Z (Fin.last n) → I)
    (z : Z (Fin.last n)) (W : Set (Z (Fin.last n))) : Prop :=
  ∃ (k m : ℕ) (h : k + m = n) (J : Type) (g : (Fin m → ℝ) → Option J) (U : FramedEmb Z),
    IsConeStrat g ∧
    (∀ p q, coneLabel k m h g p = coneLabel k m h g q → f (U.φ _ p) = f (U.φ _ q)) ∧
    (∀ p q, p ∈ closure {r | coneLabel k m h g r = coneLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → coneLabel k m h g p = coneLabel k m h g q) ∧
    (∃ p : openCube n, (∀ j : Fin n, k ≤ j.val → p.1 j = 0) ∧ U.φ _ p = z) ∧
    range (U.φ (Fin.last n)) ⊆ W

variable {f : Z (Fin.last n) → I}

lemma FramedConicalWithin.framedConicalAt {z : Z (Fin.last n)} {W : Set (Z (Fin.last n))}
    (h : FramedConicalWithin Z f z W) : FramedConicalAt Z f z := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hc, hp, -⟩ := h
  exact ⟨k, m, hkm, J, g, U, hg, hs, hc, hp⟩

/-- The cone label is invariant under contraction towards a point of `𝕀ᵏ × 0`. -/
lemma coneLabel_contract {J : Type} {k m : ℕ} (h : k + m = n) {g : (Fin m → ℝ) → Option J}
    (hg : IsConeStrat g) {c : openCube n} (hc0 : ∀ j : Fin n, k ≤ j.val → c.1 j = 0) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (p : openCube n) :
    coneLabel k m h g (contractCube c.2 h0 h1 (Fin.last n) p : openCube n) =
      coneLabel k m h g p := by
  have e : (fun i : Fin m => (contractCube c.2 h0 h1 (Fin.last n) p : openCube n).1
      ⟨k + i, by simp only [Fin.val_last]; omega⟩) =
      lam • fun i : Fin m => p.1 ⟨k + i, by omega⟩ := by
    funext i
    change lam * p.1 ⟨k + i, by omega⟩ + (1 - lam) * c.1 ⟨k + i, by omega⟩ = _
    rw [hc0 ⟨k + i, by omega⟩ (by simp)]
    simp
  change g _ = g _
  rw [e, hg.smul _ _ h0]

/-- **Framed conical neighbourhoods shrink into any neighbourhood** of the point: contract the
cube towards the preimage of `z`. -/
theorem FramedConicalAt.within {z : Z (Fin.last n)} (h : FramedConicalAt Z f z)
    {W : Set (Z (Fin.last n))} (hW : W ∈ 𝓝 z) : FramedConicalWithin Z f z W := by
  obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, p₀, hp₀, hpz⟩ := h
  -- a ball around the preimage of `z` mapping into `W`
  have hpre : U.φ (Fin.last n) ⁻¹' W ∈ 𝓝 p₀ :=
    U.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (hpz ▸ hW)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set lam := min 1 (ε / 3) with hlam
  have h0 : 0 < lam := lt_min one_pos (by linarith)
  have h1 : lam ≤ 1 := min_le_left _ _
  have h3 : 3 * lam ≤ ε := by
    have := min_le_right 1 (ε / 3); linarith
  set S := contractCube p₀.2 h0 h1 (Fin.last n)
  have hS : ∀ p, coneLabel k m hkm g (S p) = coneLabel k m hkm g p :=
    coneLabel_contract hkm hg hp₀ h0 h1
  have hSc : Continuous S := (isOpenEmbedding_contractCube p₀.2 h0 h1).continuous
  have hU : ∀ p, (U.contract p₀.2 h0 h1).φ (Fin.last n) p = U.φ (Fin.last n) (S p) := fun _ => rfl
  refine ⟨k, m, hkm, J, g, U.contract p₀.2 h0 h1, hg, fun p q hpq => ?_, fun p q hp he => ?_,
    ⟨p₀, hp₀, ?_⟩, ?_⟩
  · rw [hU, hU]
    exact hs _ _ (by rw [hS, hS, hpq])
  · rw [hU, hU] at he
    have hp' : S p ∈ closure {r | coneLabel k m hkm g r = coneLabel k m hkm g (S q)} := by
      refine map_mem_closure hSc hp fun r hr => ?_
      change coneLabel k m hkm g (S r) = coneLabel k m hkm g (S q)
      rw [hS, hS]; exact hr
    have := hcons _ _ hp' he
    rwa [hS, hS] at this
  · rw [hU, ← hpz]
    congr 1
    exact Subtype.ext (contract_self _ _)
  · rintro _ ⟨p, rfl⟩
    rw [hU]
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact (dist_contract_lt p₀.2 h0 p).trans_le (by linarith)

/-- **Framed conicality is witnessed in every neighbourhood.** -/
theorem framedConicalAt_iff_within {z : Z (Fin.last n)} :
    FramedConicalAt Z f z ↔ ∀ W ∈ 𝓝 z, FramedConicalWithin Z f z W :=
  ⟨fun h _ hW => h.within hW, fun h => (h univ Filter.univ_mem).framedConicalAt⟩

/-! ### Passing to open sub-stages -/

/-- **Framed conicality only depends on an open neighbourhood with projection-closed stages.**  If
the stages `Z'` lie in `Z`, are closed under the coordinate projections, and the top stage of `Z'`
is open in that of `Z`, then a stratification `f'` of `Z'` with the same strata as `f` is framed
conical at `z` iff `f` is. -/
theorem framedConicalAt_iff_of_subset {Z' : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hsub : ∀ k, Z' k ⊆ Z k) (hP : FramedHomeo.ProjClosed Z')
    (hO : IsOpen (Z (Fin.last n) ↓∩ Z' (Fin.last n))) {I' : Type*} {f' : Z' (Fin.last n) → I'}
    (hf : ∀ w w', f' w = f' w' ↔ f (inclusion (hsub _) w) = f (inclusion (hsub _) w'))
    (z : Z' (Fin.last n)) :
    FramedConicalAt Z' f' z ↔ FramedConicalAt Z f (inclusion (hsub _) z) := by
  constructor
  · rintro ⟨k, m, hkm, J, g, U, hg, hs, hcons, p, hp, hpz⟩
    refine ⟨k, m, hkm, J, g, ⟨fun i q => inclusion (hsub i) (U.φ i q), fun i hi q => U.framed i hi q,
      (IsOpenEmbedding.inclusion (hsub _) hO).comp U.isOpenEmbedding⟩, hg,
      fun p q hpq => (hf _ _).1 (hs p q hpq), fun p q hp he => hcons p q hp ((hf _ _).2 he),
      p, hp, by rw [← hpz]⟩
  · intro h
    have hW : Z (Fin.last n) ↓∩ Z' (Fin.last n) ∈ 𝓝 (inclusion (hsub _) z) :=
      hO.mem_nhds (show (inclusion (hsub _) z).1 ∈ Z' (Fin.last n) from z.2)
    obtain ⟨k, m, hkm, J, g, U, hg, hs, hcons, ⟨p, hp, hpz⟩, hW⟩ := h.within hW
    -- every stage of `U` lands in `Z'`, by downward induction from the top
    have hmem : ∀ (d k : ℕ) (hk : k < n + 1), k + d = n → ∀ q : openCube k,
        (U.φ ⟨k, hk⟩ q).1 ∈ Z' ⟨k, hk⟩ := by
      intro d
      induction d with
      | zero =>
        intro k hk hkd q
        obtain rfl : k = n := by omega
        exact hW ⟨q, rfl⟩
      | succ d ih =>
        intro k hk hkd q
        have hq : Fin.snoc (α := fun _ => ℝ) q.1 0 ∈ openCube (k + 1) := fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simpa using q.2 j
        have h₁ := ih (k + 1) (by omega) (by omega) ⟨_, hq⟩
        have h₂ := hP k (by omega) _ h₁
        rw [U.framed k (by omega) ⟨_, hq⟩] at h₂
        have e : (⟨Fin.init (Fin.snoc (α := fun _ => ℝ) q.1 0), init_mem_openCube hq⟩ :
            openCube k) = q := Subtype.ext (Fin.init_snoc (α := fun _ => ℝ) _ _)
        rwa [e] at h₂
    let φ' : ∀ i : Fin (n + 1), openCube i → Z' i := fun i q =>
      ⟨(U.φ i q).1, hmem (n - i) i i.isLt (by omega) q⟩
    have hφ' : ∀ i q, inclusion (hsub i) (φ' i q) = U.φ i q := fun _ _ => rfl
    have hU' : IsOpenEmbedding (φ' (Fin.last n)) := by
      rw [← IsOpenEmbedding.of_comp_iff _ (IsOpenEmbedding.inclusion (hsub _) hO)]
      exact U.isOpenEmbedding
    refine ⟨k, m, hkm, J, g, ⟨φ', fun i hi q => U.framed i hi q, hU'⟩, hg,
      fun p q hpq => (hf _ _).2 (hs p q hpq), fun p q hp he => hcons p q hp ((hf _ _).1 he),
      p, hp, Subtype.ext (show (U.φ (Fin.last n) p).1 = z.1 from congrArg Subtype.val hpz)⟩

/-! ### Open stars of refining meshes -/

/-- **The open star of a cell of a refining mesh**, in the top stage: the points whose cell lies
below the given cell. -/
def star (M : NMesh n) (hR : M.Refines Z f) (e : FPos M.topStrat) : Set (Z (Fin.last n)) :=
  {w | FPos.of M.topStrat ((M.zHomeo hR.supp).symm w) ≤ e}

/-- **Open stars of refining meshes are open.** -/
theorem isOpen_star (M : NMesh n) (hR : M.Refines Z f) (e : FPos M.topStrat) :
    IsOpen (M.star hR e) := by
  have hfin : (range M.topStrat).Finite :=
    MeshTower.finite_range_topStrat M ((Set.finite_singleton PUnit.unit).subset (by
      rintro _ ⟨b, rfl⟩; rfl))
  exact (isOpen_setOf_fpos_le hfin e).preimage (M.zHomeo hR.supp).symm.continuous

/-- **Framed conicality is witnessed in the open star of the cell of the point**: for a
stratification refined by a mesh, a framed conical neighbourhood of `z` can be chosen inside the
open star of the cell containing `z` (the first step of both directions of MD's proof of Thm.
2.3.3). -/
theorem framedConicalAt_iff_within_star (M : NMesh n) (hR : M.Refines Z f)
    (z : Z (Fin.last n)) : FramedConicalAt Z f z ↔
      FramedConicalWithin Z f z (M.star hR (FPos.of M.topStrat ((M.zHomeo hR.supp).symm z))) :=
  ⟨fun h => h.within ((M.isOpen_star hR _).mem_nhds (by
    change FPos.of M.topStrat _ ≤ _; exact le_rfl)),
    FramedConicalWithin.framedConicalAt⟩

end NMesh

end FCT.Mesh
