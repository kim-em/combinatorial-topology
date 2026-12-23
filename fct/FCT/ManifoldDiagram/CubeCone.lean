module

public import FCT.ManifoldDiagram.RealVertex

/-!
# Framed conicality of products with the open interval (MD arXiv:2208.13758, Lemma 2.3.1(1))

If `f` is framed conical at `z` with a framed neighbourhood `𝕀ᵏ × cone(g)`, then `f ∘ pr₂` on
`𝕀 × Z` (`NMesh.cubeSupp`, cube coordinate first) is framed conical at `(s, z)` with the framed
neighbourhood `𝕀ᵏ⁺¹ × cone(g)`: the new cube coordinate is a small interval around `s`.

* `NMesh.consCubeHomeo`: `𝕀ⁿ⁺¹ ≅ 𝕀 × 𝕀ⁿ`; `NMesh.cubeSuppHomeo`: `(𝕀 × Z)ₙ₊₁ ≅ 𝕀 × Zₙ`.
* **`NMesh.FramedConicalAt.cubeCons`**: framed conicality at `z` gives framed conicality of
  `f ∘ pr₂` at `(s, z)`, for every `s ∈ (-1, 1)`.
* **`NMesh.FramedConicalAt.cubeIter`**: the same for `𝕀ᵏ × Z`.
* **`NMesh.framedConicalAt_cubeIter_of_pointCell`**: the standard model `𝕀ᵏ × M` over an open
  mesh `M` with an isolated point cell `z` is framed conical along `𝕀ᵏ × {z}`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace FCT.Mesh

namespace NMesh

variable {n : ℕ}

lemma cons_mem_openCube {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {v : Fin n → ℝ} (hv : v ∈ openCube n) :
    (Fin.cons a v : Fin (n + 1) → ℝ) ∈ openCube (n + 1) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using ha
  · simpa only [Fin.cons_succ] using hv j

lemma tail_mem_openCube {v : Fin (n + 1) → ℝ} (hv : v ∈ openCube (n + 1)) :
    Fin.tail v ∈ openCube n := fun i => hv i.succ

lemma continuous_cons_pair {X : Type*} [TopologicalSpace X] {a : X → ℝ} {v : X → Fin n → ℝ}
    (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => (Fin.cons (a x) (v x) : Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact ha
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp hv

lemma continuous_tail' : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

/-- `𝕀ⁿ⁺¹ ≅ 𝕀 × 𝕀ⁿ`. -/
def consCubeHomeo : openCube (n + 1) ≃ₜ Ioo (-1 : ℝ) 1 × openCube n where
  toFun q := (⟨q.1 0, q.2 0⟩, ⟨Fin.tail q.1, tail_mem_openCube q.2⟩)
  invFun x := ⟨Fin.cons x.1.1 x.2.1, cons_mem_openCube x.1.2 x.2.2⟩
  left_inv q := Subtype.ext (Fin.cons_self_tail q.1)
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _
    · exact (continuous_tail'.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_cons_pair (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- `(𝕀 × Z)ₙ₊₁ ≅ 𝕀 × Zₙ`. -/
def cubeSuppHomeo : cubeSupp Z (Fin.last (n + 1)) ≃ₜ Ioo (-1 : ℝ) 1 × Z (Fin.last n) where
  toFun v := (⟨v.1 (0 : Fin (n + 1)), ((mem_cubeSupp_last v.1).1 v.2).1⟩, cubeTail v)
  invFun x := ⟨Fin.cons x.1.1 x.2.1, (mem_cubeSupp_last _).2 ⟨by
    simpa only [Fin.cons_zero] using x.1.2, by rw [Fin.tail_cons]; exact x.2.2⟩⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_cubeTail
    exact ((continuous_apply (0 : Fin (n + 1))).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_cons_pair (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- **Framed conicality is stable under products with the open interval** (MD arXiv:2208.13758,
Lemma 2.3.1(1), framed side): if `f` is framed conical at `z`, then `f ∘ pr₂` is framed conical at
`(s, z)`, with one more cube coordinate. -/
theorem FramedConicalAt.cubeCons {z : Z (Fin.last n)} (h : FramedConicalAt Z f z) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    FramedConicalAt (cubeSupp Z) (cubeStrat f)
      ⟨Fin.cons s z.1, (mem_cubeSupp_last _).2 ⟨by simpa only [Fin.cons_zero] using hs,
        by rw [Fin.tail_cons]; exact z.2⟩⟩ := by
  obtain ⟨k, m, hkm, J, g, U, hg, hconst, hcons, p, hp0, hpz⟩ := h
  set δ := 1 - |s| with hδ
  have hδ0 : 0 < δ := by rw [hδ, sub_pos, abs_lt]; exact ⟨hs.1, hs.2⟩
  have hA : ∀ a ∈ Ioo (-1 : ℝ) 1, s + δ * a ∈ Ioo (-1 : ℝ) 1 := fun a ha => by
    have ha' : |a| < 1 := abs_lt.2 ⟨ha.1, ha.2⟩
    have h1 : |s + δ * a| ≤ |s| + δ * |a| := by
      calc |s + δ * a| ≤ |s| + |δ * a| := abs_add_le _ _
        _ = |s| + δ * |a| := by rw [abs_mul, abs_of_pos hδ0]
    have h2 : δ * |a| < δ := by nlinarith
    have : |s + δ * a| < 1 := by linarith
    exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2⟩
  -- the stage maps
  let φ' : ∀ j : Fin (n + 2), openCube j → cubeSupp Z j :=
    Fin.cases (motive := fun j : Fin (n + 2) => openCube j → cubeSupp Z j)
      (fun q => ⟨q.1, mem_univ _⟩)
      (fun i q => ⟨Fin.cons (s + δ * q.1 (0 : Fin (i + 1)))
          (U.φ i ⟨Fin.tail q.1, tail_mem_openCube q.2⟩).1,
        (mem_cubeSupp_succ i _).2 ⟨by simpa only [Fin.cons_zero] using hA _ (q.2 (0 : Fin (i + 1))),
          by rw [Fin.tail_cons]; exact (U.φ i _).2⟩⟩)
  have hφs : ∀ (i : Fin (n + 1)) (q : openCube (i + 1)), (φ' i.succ q).1 =
      Fin.cons (s + δ * q.1 (0 : Fin (i + 1))) (U.φ i ⟨Fin.tail q.1, tail_mem_openCube q.2⟩).1 :=
    fun _ _ => rfl
  let A : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun a => ⟨s + δ * a.1, hA _ a.2⟩
  have hAo : IsOpenEmbedding A := by
    let H : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ δ hδ0.ne').trans (Homeomorph.addLeft s)
    refine IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    have e : Subtype.val ∘ A = H ∘ (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) := rfl
    rw [e]
    exact H.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  let U' : FramedEmb (cubeSupp Z) :=
    { φ := φ'
      framed := by
        intro j hj q
        cases j with
        | zero => funext i; exact i.elim0
        | succ i =>
          have hi : i < n := by omega
          change Fin.init (φ' (Fin.succ ⟨i + 1, by omega⟩) q).1 =
            (φ' (Fin.succ ⟨i, by omega⟩) ⟨Fin.init q.1, init_mem_openCube q.2⟩).1
          rw [hφs, hφs]
          have hU := U.framed i hi ⟨Fin.tail q.1, tail_mem_openCube q.2⟩
          funext l
          refine Fin.cases ?_ (fun l => ?_) l
          · rfl
          · change (Fin.cons (s + δ * q.1 (0 : Fin (i + 2))) (U.φ ⟨i + 1, by omega⟩ _).1 :
                Fin (i + 2) → ℝ) (Fin.castSucc l.succ) = _
            rw [show (Fin.castSucc l.succ : Fin (i + 2)) = (Fin.castSucc l).succ from rfl,
              Fin.cons_succ, Fin.cons_succ]
            exact congrFun hU l
      isOpenEmbedding := by
        have e : φ' (Fin.last (n + 1)) = cubeSuppHomeo.symm ∘ Prod.map A (U.φ (Fin.last n)) ∘
            consCubeHomeo := by
          funext q
          exact Subtype.ext rfl
        rw [e]
        exact cubeSuppHomeo.symm.isOpenEmbedding.comp
          ((hAo.prodMap U.isOpenEmbedding).comp consCubeHomeo.isOpenEmbedding) }
  have hUφ : ∀ q : openCube (n + 1), (U'.φ (Fin.last (n + 1)) q).1 =
      Fin.cons (s + δ * q.1 (0 : Fin (n + 1)))
        (U.φ (Fin.last n) ⟨Fin.tail q.1, tail_mem_openCube q.2⟩).1 :=
    fun q => hφs (Fin.last n) q
  have hstrat : ∀ q : openCube (n + 1), cubeStrat f (U'.φ _ q) =
      f (U.φ (Fin.last n) ⟨Fin.tail q.1, tail_mem_openCube q.2⟩) := fun q => by
    change f (cubeTail _) = _
    congr 1
  have hkm' : (k + 1) + m = n + 1 := by omega
  have hcl : ∀ q : openCube (n + 1), coneLabel (k + 1) m hkm' g q =
      coneLabel k m hkm g ⟨Fin.tail q.1, tail_mem_openCube q.2⟩ := fun q => by
    simp only [coneLabel]
    congr 1
    funext i
    exact congrArg q.1 (Fin.ext (by simp only [Fin.val_succ]; omega))
  refine ⟨k + 1, m, hkm', J, g, U', hg, fun q q' hqq => ?_, fun q q' hq hqq => ?_,
    ⟨Fin.cons 0 p.1, cons_mem_openCube ⟨by norm_num, by norm_num⟩ p.2⟩, fun j hj => ?_, ?_⟩
  · rw [hcl, hcl] at hqq
    rw [hstrat, hstrat]
    exact hconst _ _ hqq
  · rw [hcl, hcl]
    rw [hstrat, hstrat] at hqq
    refine hcons _ _ ?_ hqq
    refine map_mem_closure (f := fun r : openCube (n + 1) =>
      (⟨Fin.tail r.1, tail_mem_openCube r.2⟩ : openCube n))
      ((continuous_tail'.comp continuous_subtypeVal).subtype_mk _) hq fun r hr => ?_
    change coneLabel (k + 1) m hkm' g r = coneLabel (k + 1) m hkm' g q' at hr
    rw [hcl, hcl] at hr
    exact hr
  · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' := ⟨j.pred (by rintro rfl; simp at hj),
      (Fin.succ_pred _ _).symm⟩
    simp only [Fin.cons_succ]
    exact hp0 j' (by simp only [Fin.val_succ] at hj; omega)
  · apply Subtype.ext
    rw [hUφ]
    simp only [Fin.cons_zero, mul_zero, add_zero, Fin.tail_cons]
    rw [show (⟨p.1, _⟩ : openCube n) = p from rfl, hpz]

/-! ### Iterated products -/

/-- The projection `𝕀ᵏ × Z → Z` at the top. -/
def cubeTailIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)} :
    (k : ℕ) → cubeSuppIter k Z (Fin.last (n + k + 1)) → Z (Fin.last (n + 1))
  | 0, w => w
  | k + 1, w => cubeTailIter k (cubeTail w)

/-- **Framed conicality is stable under products with the open cube** (MD arXiv:2208.13758,
Lemma 2.3.1(1), framed side): if `f` is framed conical at `z`, then `f ∘ pr₂` on `𝕀ᵏ × Z` is
framed conical at every point over `z`. -/
theorem FramedConicalAt.cubeIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} {z : Z (Fin.last (n + 1))} (h : FramedConicalAt Z f z) :
    (k : ℕ) → (w : cubeSuppIter k Z (Fin.last (n + k + 1))) → cubeTailIter k w = z →
      FramedConicalAt (cubeSuppIter k Z) (cubeStratIter k f) w
  | 0, w, hw => by
    subst hw
    exact h
  | k + 1, w, hw => by
    have ih := h.cubeIter k (cubeTail w) hw
    have hs : w.1 (0 : Fin (n + k + 2)) ∈ Ioo (-1 : ℝ) 1 := ((mem_cubeSupp_last w.1).1 w.2).1
    have e : w = ⟨Fin.cons (w.1 (0 : Fin (n + k + 2))) (cubeTail w).1,
        (mem_cubeSupp_last _).2 ⟨by simpa only [Fin.cons_zero] using hs,
          by rw [Fin.tail_cons]; exact (cubeTail w).2⟩⟩ :=
      Subtype.ext (Fin.cons_self_tail w.1).symm
    rw [e]
    exact ih.cubeCons hs

/-- **The product mesh `𝕀ᵏ × M`.** -/
def cubeMeshIter : (k : ℕ) → NMesh (n + 1) → NMesh (n + k + 1)
  | 0, M => M
  | k + 1, M => cubeCons (cubeMeshIter k M)

theorem isOpenTower_cubeMeshIter {M : NMesh (n + 1)} (hM : M.IsOpenTower) :
    (k : ℕ) → (cubeMeshIter k M).IsOpenTower
  | 0 => hM
  | k + 1 => isOpenTower_cubeCons (isOpenTower_cubeMeshIter hM k)

/-- **`𝕀ᵏ × M` refines `f ∘ pr₂` on `𝕀ᵏ × Z`.** -/
theorem refines_cubeMeshIter {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} {M : NMesh (n + 1)} (hR : M.Refines Z f) :
    (k : ℕ) → (cubeMeshIter k M).Refines (cubeSuppIter k Z) (cubeStratIter k f)
  | 0 => hR
  | k + 1 => refines_cubeCons (refines_cubeMeshIter hR k)

/-- **The standard model `𝕀ᵏ × M` is framed conical along `𝕀ᵏ × {z}`** for an isolated point cell
`z` of an open mesh `M` (MD arXiv:2208.13758, the model `𝕀ᵏ × cone` of Thm. 2.3.3): every point of
`𝕀ᵏ × Z` over `z` is framed conical for `f ∘ pr₂`. -/
theorem framedConicalAt_cubeIter_of_pointCell {Z : ∀ j : Fin (n + 2), Set (Fin j → ℝ)}
    {f : Z (Fin.last (n + 1)) → I} (M : NMesh (n + 1)) (hO : M.IsOpenTower)
    (hR : M.Refines Z f) (z : M.TopSp)
    (hpt : ∀ w, FPos.of M.topStrat w = FPos.of M.topStrat z → w = z)
    (hown : ∀ w, FPos.of M.topStrat w ≤ FPos.of M.topStrat z →
      f (M.zHomeo hR.supp w) = f (M.zHomeo hR.supp z) →
        FPos.of M.topStrat w = FPos.of M.topStrat z)
    (k : ℕ) (w : cubeSuppIter k Z (Fin.last (n + k + 1)))
    (hw : cubeTailIter k w = M.zHomeo hR.supp z) :
    FramedConicalAt (cubeSuppIter k Z) (cubeStratIter k f) w :=
  (framedConicalAt_of_pointCell M hO hR z hpt hown).cubeIter k w hw

end NMesh

end FCT.Mesh
