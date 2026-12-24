module

public import FCT.ManifoldDiagram.CompactComb
public import FCT.ManifoldDiagram.CubeCone

/-!
# Compact framed conicality of corner products (MD arXiv:2208.13758, Defn. 2.1.11)

* **`NMesh.CompactFramedConicalAt.map`**, **`compactFramedConicalAt_iff`**: compact framed
  conicality is invariant under framed homeomorphisms matching strata.
* `NMesh.cornerSuppCons c Z`: the stages `𝕀^c × Z` of the product with a corner interval,
  `cornerTail`, `cornerStratCons f = f ∘ pr₂`.
* **`NMesh.CompactFramedConicalAt.cornerCons`**: if `f` is compact framed conical at `z`, then
  `f ∘ pr₂` on `𝕀^c × Z` is compact framed conical at `(s, z)` for every `s` in the corner
  interval, with the corner `c` on the new first coordinate.
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss

namespace FCT.Mesh

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-! ### Invariance under framed homeomorphisms -/

/-- **Framed homeomorphisms matching strata carry compact framed conical points to compact framed
conical points.** -/
theorem CompactFramedConicalAt.map (E : FramedHomeo Z W) {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z'))
    {z : Z (Fin.last n)} (h : CompactFramedConicalAt Z f z) :
    CompactFramedConicalAt W g (E.e _ z) := by
  obtain ⟨k, m, hkm, σ, J, c, U, hσ, hc, hs, hcons, p, hp0, hpz⟩ := h
  refine ⟨k, m, hkm, σ, J, c, ⟨fun i q => E.e i (U.φ i q), fun i hi q => ?_,
    (E.e _).isOpenEmbedding.comp U.isOpenEmbedding⟩, hσ, hc,
    fun p q hpq => (hfg _ _).1 (hs p q hpq), fun p q hp he => hcons p q hp ((hfg _ _).2 he), p,
    hp0, by rw [← hpz]⟩
  have hz : Fin.init (U.φ ⟨i + 1, by omega⟩ q).1 ∈ Z ⟨i, by omega⟩ := by
    rw [U.framed i hi q]; exact (U.φ _ _).2
  have e : (⟨Fin.init (U.φ ⟨i + 1, by omega⟩ q).1, hz⟩ : Z ⟨i, by omega⟩) =
      U.φ ⟨i, by omega⟩ ⟨Fin.init q.1, init_mem_cornerCube hi q.2⟩ :=
    Subtype.ext (U.framed i hi q)
  rw [E.framed i hi _ hz, e]

/-- **Compact framed conicality is invariant under framed homeomorphisms matching strata.** -/
theorem compactFramedConicalAt_iff (hZ : FramedHomeo.ProjClosed Z) (E : FramedHomeo Z W)
    {I I' : Type*} {f : Z (Fin.last n) → I} {g : W (Fin.last n) → I'}
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) (z : Z (Fin.last n)) :
    CompactFramedConicalAt W g (E.e _ z) ↔ CompactFramedConicalAt Z f z := by
  refine ⟨fun h => ?_, fun h => h.map E hfg⟩
  have hgf : ∀ w w', g w = g w' ↔ f ((E.symm hZ).e _ w) = f ((E.symm hZ).e _ w') := by
    intro w w'
    change _ ↔ f ((E.e _).symm w) = f ((E.e _).symm w')
    rw [hfg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have := h.map (E.symm hZ) hgf
  change CompactFramedConicalAt Z f ((E.e _).symm (E.e _ z)) at this
  rwa [Homeomorph.symm_apply_apply] at this

/-! ### Products with a corner interval -/

/-- **The stages of `𝕀^c × Z`.** -/
def cornerSuppCons (c : Corner) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) :
    ∀ k : Fin (n + 2), Set (Fin k → ℝ) :=
  Fin.cases (motive := fun k : Fin (n + 2) => Set (Fin k → ℝ)) univ
    fun j => ({v : Fin (j + 1) → ℝ | v 0 ∈ c.interval ∧ Fin.tail v ∈ Z j} :
      Set (Fin (j + 1) → ℝ))

lemma mem_cornerSuppCons_succ (c : Corner) (j : Fin (n + 1)) (v : Fin (j + 1) → ℝ) :
    v ∈ cornerSuppCons c Z j.succ ↔ v 0 ∈ c.interval ∧ Fin.tail v ∈ Z j := Iff.rfl

lemma mem_cornerSuppCons_last (c : Corner) (v : Fin (n + 1) → ℝ) :
    v ∈ cornerSuppCons c Z (Fin.last (n + 1)) ↔ v 0 ∈ c.interval ∧ Fin.tail v ∈ Z (Fin.last n) :=
  Iff.rfl

/-- The second projection `𝕀^c × Z → Z` at the top. -/
def cornerTail {c : Corner} (v : cornerSuppCons c Z (Fin.last (n + 1))) : Z (Fin.last n) :=
  ⟨Fin.tail v.1, ((mem_cornerSuppCons_last c v.1).1 v.2).2⟩

lemma continuous_cornerTail {c : Corner} : Continuous (cornerTail (Z := Z) (c := c)) :=
  (continuous_tail'.comp continuous_subtypeVal).subtype_mk _

/-- **The stratification `f ∘ pr₂` of `𝕀^c × Z`.** -/
def cornerStratCons {I : Type*} {c : Corner} (f : Z (Fin.last n) → I)
    (v : cornerSuppCons c Z (Fin.last (n + 1))) : I :=
  f (cornerTail v)

/-- `(𝕀^c × Z)ₙ₊₁ ≅ 𝕀^c × Zₙ`. -/
def cornerSuppHomeo (c : Corner) :
    cornerSuppCons c Z (Fin.last (n + 1)) ≃ₜ c.interval × Z (Fin.last n) where
  toFun v := (⟨v.1 (0 : Fin (n + 1)), ((mem_cornerSuppCons_last c v.1).1 v.2).1⟩, cornerTail v)
  invFun x := ⟨Fin.cons x.1.1 x.2.1, (mem_cornerSuppCons_last c _).2 ⟨by
    simpa only [Fin.cons_zero] using x.1.2, by rw [Fin.tail_cons]; exact x.2.2⟩⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_cornerTail
    exact ((continuous_apply (0 : Fin (n + 1))).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_cons_pair (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

section CornerCube

variable {c : Corner} {σ : Fin n → Corner}

lemma head_mem_cornerCube {j : ℕ} (hj : j ≤ n)
    {q : Fin (j + 1) → ℝ} (hq : q ∈ cornerCube (Corner.restr (Fin.cons c σ) ⟨j + 1, by omega⟩)) :
    q 0 ∈ c.interval :=
  hq 0

lemma tail_mem_cornerCube {j : ℕ} (hj : j ≤ n)
    {q : Fin (j + 1) → ℝ} (hq : q ∈ cornerCube (Corner.restr (Fin.cons c σ) ⟨j + 1, by omega⟩)) :
    Fin.tail q ∈ cornerCube (Corner.restr σ ⟨j, by omega⟩) := fun i => hq i.succ

lemma cons_mem_cornerCube {j : ℕ} (hj : j ≤ n) {a : ℝ} (ha : a ∈ c.interval)
    {v : Fin j → ℝ} (hv : v ∈ cornerCube (Corner.restr σ ⟨j, by omega⟩)) :
    (Fin.cons a v : Fin (j + 1) → ℝ) ∈
      cornerCube (Corner.restr (Fin.cons c σ) ⟨j + 1, by omega⟩) := fun i => by
  refine Fin.cases ?_ (fun l => ?_) i
  · exact ha
  · exact hv l

/-- `𝕀^{(c, σ)} ≅ 𝕀^c × 𝕀^σ`. -/
def consCornerHomeo :
    cornerCube (Corner.restr (Fin.cons c σ) (Fin.last (n + 1))) ≃ₜ
      c.interval × cornerCube (Corner.restr σ (Fin.last n)) where
  toFun q := (⟨q.1 (0 : Fin (n + 1)), head_mem_cornerCube le_rfl q.2⟩,
    ⟨Fin.tail q.1, tail_mem_cornerCube le_rfl q.2⟩)
  invFun x := ⟨Fin.cons x.1.1 x.2.1, cons_mem_cornerCube le_rfl x.1.2 x.2.2⟩
  left_inv q := Subtype.ext (Fin.cons_self_tail q.1)
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_apply (0 : Fin (n + 1))).comp continuous_subtypeVal).subtype_mk _
    · exact (continuous_tail'.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_cons_pair (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

end CornerCube

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- **Compact framed conicality is stable under products with a corner interval** (MD
arXiv:2208.13758, Lemma 2.3.1(1) with corners, framed side): if `f` is compact framed conical at
`z`, then `f ∘ pr₂` on `𝕀^c × Z` is compact framed conical at `(s, z)` for every `s` in the corner
interval, with the corner `c` on the new first coordinate. -/
theorem CompactFramedConicalAt.cornerCons {z : Z (Fin.last n)} (h : CompactFramedConicalAt Z f z)
    {c : Corner} {s : ℝ} (hs : s ∈ c.interval) :
    CompactFramedConicalAt (cornerSuppCons c Z) (cornerStratCons f)
      ⟨Fin.cons s z.1, (mem_cornerSuppCons_last c _).2 ⟨by simpa only [Fin.cons_zero] using hs,
        by rw [Fin.tail_cons]; exact z.2⟩⟩ := by
  obtain ⟨k, m, hkm, σ, J, g, U, hσ, hg, hconst, hcons, p, hp0, hpz⟩ := h
  -- the stage maps
  let φ' : ∀ j : Fin (n + 2), cornerCube (Corner.restr (Fin.cons c σ) j) → cornerSuppCons c Z j :=
    Fin.cases (motive := fun j : Fin (n + 2) =>
        cornerCube (Corner.restr (Fin.cons c σ) j) → cornerSuppCons c Z j)
      (fun q => ⟨q.1, mem_univ _⟩)
      (fun i q => ⟨Fin.cons (q.1 (0 : Fin (i + 1)))
          (U.φ i ⟨Fin.tail q.1, tail_mem_cornerCube (Nat.lt_succ_iff.1 i.isLt) q.2⟩).1,
        (mem_cornerSuppCons_succ c i _).2 ⟨by
          simpa only [Fin.cons_zero] using head_mem_cornerCube (Nat.lt_succ_iff.1 i.isLt) q.2,
          by rw [Fin.tail_cons]; exact (U.φ i _).2⟩⟩)
  have hφs : ∀ (i : Fin (n + 1)) (q : cornerCube (Corner.restr (Fin.cons c σ) i.succ)),
      (φ' i.succ q).1 = Fin.cons (q.1 (0 : Fin (i + 1)))
        (U.φ i ⟨Fin.tail q.1, tail_mem_cornerCube (Nat.lt_succ_iff.1 i.isLt) q.2⟩).1 :=
    fun _ _ => rfl
  let U' : FramedCornerEmb (cornerSuppCons c Z) (Fin.cons c σ) :=
    { φ := φ'
      framed := by
        intro j hj q
        cases j with
        | zero => funext i; exact i.elim0
        | succ i =>
          have hi : i < n := by omega
          change Fin.init (φ' (Fin.succ ⟨i + 1, by omega⟩) q).1 =
            (φ' (Fin.succ ⟨i, by omega⟩) ⟨Fin.init q.1, init_mem_cornerCube hj q.2⟩).1
          rw [hφs, hφs]
          have hU := U.framed i hi ⟨Fin.tail q.1, tail_mem_cornerCube (by omega) q.2⟩
          funext l
          refine Fin.cases ?_ (fun l => ?_) l
          · rfl
          · change (Fin.cons (q.1 (0 : Fin (i + 2))) (U.φ ⟨i + 1, by omega⟩ _).1 :
                Fin (i + 2) → ℝ) (Fin.castSucc l.succ) = _
            rw [show (Fin.castSucc l.succ : Fin (i + 2)) = (Fin.castSucc l).succ from rfl,
              Fin.cons_succ, Fin.cons_succ]
            exact congrFun hU l
      isOpenEmbedding := by
        have e : φ' (Fin.last (n + 1)) = (cornerSuppHomeo c).symm ∘
            Prod.map id (U.φ (Fin.last n)) ∘ consCornerHomeo := by
          funext q
          exact Subtype.ext rfl
        rw [e]
        exact (cornerSuppHomeo c).symm.isOpenEmbedding.comp
          ((IsOpenEmbedding.id.prodMap U.isOpenEmbedding).comp
            consCornerHomeo.isOpenEmbedding) }
  have hUφ : ∀ q : cornerCube (Corner.restr (Fin.cons c σ) (Fin.last (n + 1))),
      (U'.φ (Fin.last (n + 1)) q).1 = Fin.cons (q.1 (0 : Fin (n + 1)))
        (U.φ (Fin.last n) ⟨Fin.tail q.1, tail_mem_cornerCube le_rfl q.2⟩).1 :=
    fun q => hφs (Fin.last n) q
  have hstrat : ∀ q : cornerCube (Corner.restr (Fin.cons c σ) (Fin.last (n + 1))),
      cornerStratCons f (U'.φ _ q) =
        f (U.φ (Fin.last n) ⟨Fin.tail q.1, tail_mem_cornerCube le_rfl q.2⟩) := fun q => by
    change f (cornerTail _) = _
    congr 1
  have hkm' : (k + 1) + m = n + 1 := by omega
  have hcl : ∀ q : cornerCube (Corner.restr (Fin.cons c σ) (Fin.last (n + 1))),
      cornerConeLabel (k + 1) m hkm' g q =
        cornerConeLabel k m hkm g ⟨Fin.tail q.1, tail_mem_cornerCube le_rfl q.2⟩ := fun q => by
    simp only [cornerConeLabel]
    congr 1
    funext i
    exact congrArg q.1 (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
  refine ⟨k + 1, m, hkm', Fin.cons c σ, J, g, U', fun j hj => ?_, hg, fun q q' hqq => ?_,
    fun q q' hq hqq => ?_, ⟨Fin.cons s p.1, cons_mem_cornerCube le_rfl hs p.2⟩,
    fun j hj => ?_, ?_⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' := ⟨j.pred (by rintro rfl; simp at hj),
      (Fin.succ_pred _ _).symm⟩
    rw [Fin.cons_succ]
    exact hσ j' (by simp only [Fin.val_succ] at hj; omega)
  · rw [hcl, hcl] at hqq
    rw [hstrat, hstrat]
    exact hconst _ _ hqq
  · rw [hcl, hcl]
    rw [hstrat, hstrat] at hqq
    refine hcons _ _ ?_ hqq
    refine map_mem_closure (f := fun r : cornerCube (Corner.restr (Fin.cons c σ) (Fin.last (n + 1))) =>
      (⟨Fin.tail r.1, tail_mem_cornerCube le_rfl r.2⟩ :
        cornerCube (Corner.restr σ (Fin.last n))))
      ((continuous_tail'.comp continuous_subtypeVal).subtype_mk _) hq fun r hr => ?_
    change cornerConeLabel (k + 1) m hkm' g r = cornerConeLabel (k + 1) m hkm' g q' at hr
    rw [hcl, hcl] at hr
    exact hr
  · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.succ j' := ⟨j.pred (by rintro rfl; simp at hj),
      (Fin.succ_pred _ _).symm⟩
    simp only [Fin.cons_succ]
    exact hp0 j' (by simp only [Fin.val_succ] at hj; omega)
  · apply Subtype.ext
    rw [hUφ]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [show (⟨p.1, _⟩ : cornerCube (Corner.restr σ (Fin.last n))) = p from rfl, hpz]

/-! ### Iterated corner products -/

variable {m : ℕ}

/-- **The stages of `𝕀^σ × Z`**, the corner on the first `k` coordinates. -/
def cornerSuppIter (Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)) :
    (k : ℕ) → (Fin k → Corner) → ∀ j : Fin (m + k + 1 + 1), Set (Fin j → ℝ)
  | 0, _ => Y
  | k + 1, σ => cornerSuppCons (σ 0) (cornerSuppIter Y k (Fin.tail σ))

/-- The projection `𝕀^σ × Y → Y` at the top. -/
def cornerTailIter {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)} :
    (k : ℕ) → (σ : Fin k → Corner) → cornerSuppIter Y k σ (Fin.last (m + k + 1)) →
      Y (Fin.last (m + 1))
  | 0, _, w => w
  | k + 1, σ, w => cornerTailIter k (Fin.tail σ) (cornerTail w)

/-- The projection `𝕀^σ × Y → Y` keeps the last `m + 1` coordinates. -/
lemma cornerTailIter_val {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)} :
    (k : ℕ) → (σ : Fin k → Corner) → (w : cornerSuppIter Y k σ (Fin.last (m + k + 1))) →
      ∀ i : Fin (m + 1), (cornerTailIter k σ w).1 i = w.1 ⟨k + i, by simp only [Fin.val_last]; omega⟩
  | 0, _, w, i => congrArg w.1 (Fin.ext (by simp))
  | k + 1, σ, w, i => by
    refine (cornerTailIter_val k (Fin.tail σ) (cornerTail w) i).trans ?_
    change Fin.tail w.1 _ = _
    simp only [Fin.tail]
    exact congrArg w.1 (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- The stratification `f ∘ pr₂` of `𝕀^σ × Y`. -/
def cornerStratIter {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)} {I : Type*}
    (f : Y (Fin.last (m + 1)) → I) (k : ℕ) (σ : Fin k → Corner)
    (w : cornerSuppIter Y k σ (Fin.last (m + k + 1))) : I :=
  f (cornerTailIter k σ w)

/-- **Compact framed conicality is stable under products with corners** (MD arXiv:2208.13758,
Lemma 2.3.1(1) with corners, framed side): if `f` is compact framed conical at `z`, then
`f ∘ pr₂` on `𝕀^σ × Y` is compact framed conical at every point over `z`. -/
theorem CompactFramedConicalAt.cornerIter {Y : ∀ j : Fin (m + 1 + 1), Set (Fin j → ℝ)}
    {I : Type*} {f : Y (Fin.last (m + 1)) → I} {z : Y (Fin.last (m + 1))}
    (h : CompactFramedConicalAt Y f z) :
    (k : ℕ) → (σ : Fin k → Corner) → (w : cornerSuppIter Y k σ (Fin.last (m + k + 1))) →
      cornerTailIter k σ w = z →
      CompactFramedConicalAt (cornerSuppIter Y k σ) (cornerStratIter f k σ) w
  | 0, _, w, hw => by
    subst hw
    exact h
  | k + 1, σ, w, hw => by
    have ih := h.cornerIter k (Fin.tail σ) (cornerTail w) hw
    have hs : w.1 (0 : Fin (m + k + 2)) ∈ (σ 0).interval :=
      ((mem_cornerSuppCons_last (σ 0) w.1).1 w.2).1
    have e : w = ⟨Fin.cons (w.1 (0 : Fin (m + k + 2))) (cornerTail w).1,
        (mem_cornerSuppCons_last (σ 0) _).2 ⟨by simpa only [Fin.cons_zero] using hs,
          by rw [Fin.tail_cons]; exact (cornerTail w).2⟩⟩ :=
      Subtype.ext (Fin.cons_self_tail w.1).symm
    rw [e]
    exact ih.cornerCons hs

end NMesh

end FCT.Mesh
