module

public import FCT.Realization.Equivalence

/-!
# Classifying meshes of closed truss maps

The classifying mesh of maps of closed truss towers (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Def 4.106, here also over cellular bases), and
naturality of `ETrs (CMsh T) ≅ T` (Obs 4.108).

* **`FCT.Truss.Bundle.height_le_height_of_mono`**: over one base point of `|Δ B|`, heights in
  `|Δ E|` against any fibrewise monotone function are ordered like frame-position heights. Height
  moments over the base vertices are comparable (`not_fibMom_lt_lt`), and over each base vertex a
  point is a two-point average at consecutive frame positions (`exists_two_point`).
* **`FCT.Mesh.MeshFamily.realStageHom`**: a map of closed 1-truss bundles realizes, through
  `|Δ E| → |Δ E'|`, to a map of the realized 1-mesh bundles over a compatible map of cellular
  models (`CellModel.Compat`), compatible again with the realized models
  (`compat_realStageHom`).
* **`FCT.Mesh.CMshAux.map`**, **`FCT.Mesh.CMsh.map`**: realizations of maps of closed truss
  towers, and **`FCT.Mesh.ETrs.map`**, the entrance path truss of maps of closed mesh towers.
* **`FCT.Mesh.isNatSq_etrsCMshAuxIso`**, **`FCT.Mesh.isNatSq_etrsCMshIso`**: naturality
  (`FCT.Truss.Tower.Hom.IsNatSq`), level by level.
-/

@[expose] public section

noncomputable section

open Set FCT.Geometry TauCeti.AbstractSimplicialComplex

/-! ### Realized maps are fibrewise monotone -/

namespace FCT.Truss.Bundle

open OneTrussStr

universe w

variable {B E : Type w} [PartialOrder B] [PartialOrder E] {p : Bundle B E}

/-- Frame successors have consecutive frame positions. -/
lemma fpos_eq_add_one_of_fCov {b : B} {s t : {e : E // p.proj e = b}} (h : (p.fibre b).FCov s t) :
    p.fpos t.1 = p.fpos s.1 + 1 := by
  have hlt : p.fpos s.1 < p.fpos t.1 := fpos_lt_fpos_iff.2 h.1
  by_contra hne
  have hlt' : p.fpos s.1 + 1 < p.fcard b := by
    have := fpos_lt (p := p) t.1; rw [t.2] at this; omega
  have hm : p.fpos (p.elt b (p.fpos s.1 + 1)) = p.fpos s.1 + 1 := fpos_elt hlt'
  refine h.2 (c := ⟨p.elt b (p.fpos s.1 + 1), proj_elt _ _⟩) ?_ ?_
  · exact fpos_lt_fpos_iff.1 (by rw [hm]; omega)
  · exact fpos_lt_fpos_iff.1 (by rw [hm]; omega)

lemma fpos_elt_min (b : B) (r : ℕ) : p.fpos (p.elt b r) = min r (p.fcard b - 1) := by
  have h : p.elt b r = p.elt b (min r (p.fcard b - 1)) := by
    unfold elt; simp only [fcard, min_assoc, min_self]
  rw [h, fpos_elt]
  have := fcard_pos (p := p) b
  omega

/-- Two-point averages of a monotone sequence are ordered like their means. -/
lemma two_point_le {φ : ℕ → ℝ} (hφ : Monotone φ) {m A A' : ℝ} {i i' : ℕ}
    (hA : 0 ≤ A) (hAm : A ≤ m) (hA' : 0 ≤ A') (hAm' : A' ≤ m)
    (h : m * i + A ≤ m * i' + A') :
    (m - A) * φ i + A * φ (i + 1) ≤ (m - A') * φ i' + A' * φ (i' + 1) := by
  have hm : 0 ≤ m := hA.trans hAm
  rcases lt_trichotomy i i' with hii | rfl | hii
  · have h1 : φ i ≤ φ (i + 1) := hφ (Nat.le_succ i)
    have h2 : φ (i + 1) ≤ φ i' := hφ hii
    have h3 : φ i' ≤ φ (i' + 1) := hφ (Nat.le_succ i')
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hAm),
      mul_le_mul_of_nonneg_left h3 hA', mul_le_mul_of_nonneg_left h2 hm]
  · have h1 : φ i ≤ φ (i + 1) := hφ (Nat.le_succ i)
    have hAA : A ≤ A' := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hAA)]
  · have hc : (i' + 1 : ℝ) ≤ i := by exact_mod_cast hii
    have hmi : m * (i' + 1) ≤ m * i := mul_le_mul_of_nonneg_left hc hm
    have hA0 : A = 0 := by nlinarith
    have hAm' : A' = m := by nlinarith
    have hi : m = 0 ∨ i = i' + 1 := by
      rcases eq_or_lt_of_le hm with hm0 | hm0
      · exact Or.inl hm0.symm
      · right
        have : (i : ℝ) ≤ i' + 1 := by nlinarith
        exact_mod_cast le_antisymm (by exact_mod_cast this) hii
    rcases hi with hm0 | rfl
    · subst hA0; subst hAm'; rw [hm0]; simp
    · subst hA0; subst hAm'; simp

variable [DecidableEq B]

/-- Over a base vertex of positive mass, the support of a point lies at two consecutive frame
positions: weights against any function of positions are a two-point average. -/
lemma exists_two_point (x : OrdReal E) (b : B) (hpos : 0 < ∑ e ∈ p.supp x b, coords x e) :
    ∃ (i : ℕ) (A : ℝ), 0 ≤ A ∧ A ≤ ∑ e ∈ p.supp x b, coords x e ∧
      ∀ g : ℕ → ℝ, ∑ e ∈ p.supp x b, coords x e * g (p.fpos e) =
        (∑ e ∈ p.supp x b, coords x e - A) * g i + A * g (i + 1) := by
  classical
  set S := p.supp x b
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image S p.fpos hS
  obtain ⟨i, hi⟩ : ∃ i, p.fpos e₀ = i := ⟨_, rfl⟩
  have hpos2 : ∀ e ∈ S, p.fpos e = i ∨ p.fpos e = i + 1 := by
    intro e he
    rcases eq_or_ne e e₀ with rfl | hne
    · exact Or.inl hi
    rcases fCov_or_fCov he he₀ hne with hc | hc
    · have h1 := fpos_eq_add_one_of_fCov hc
      have h2 := hmin e he
      dsimp only at h1
      omega
    · have h1 := fpos_eq_add_one_of_fCov hc
      dsimp only at h1
      omega
  refine ⟨i, ∑ e ∈ S, if p.fpos e = i + 1 then coords x e else 0, ?_, ?_, fun g ↦ ?_⟩
  · exact Finset.sum_nonneg fun e he ↦ by
      split_ifs
      · exact (coords_pos (mem_supp.1 he).1).le
      · exact le_rfl
  · exact Finset.sum_le_sum fun e he ↦ by
      split_ifs
      · exact le_rfl
      · exact (coords_pos (mem_supp.1 he).1).le
  · have : ∀ e ∈ S, coords x e * g (p.fpos e) =
        coords x e * g i + (if p.fpos e = i + 1 then coords x e else 0) * (g (i + 1) - g i) := by
      intro e he
      rcases hpos2 e he with h | h
      · simp only [h, Nat.left_eq_add, one_ne_zero, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring

/-- A function on the total poset is **frame-monotone** if it is monotone on each fibre. -/
def IsFrameMono (p : Bundle B E) (k : E → ℝ) : Prop :=
  ∀ y (s t : {e : E // p.proj e = y}), (p.fibre y).FLE s t → k s.1 ≤ k t.1

/-- **Moments against frame-monotone functions are ordered like height moments.** -/
lemma fibMom_le_of_fibMom_le {k : E → ℝ} (hk : IsFrameMono p k) {x x' : OrdReal E} {b : B}
    (hm : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e)
    (hpos : 0 < ∑ e ∈ p.supp x b, coords x e)
    (hM : p.fibMom p.fh x b ≤ p.fibMom p.fh x' b) : p.fibMom k x b ≤ p.fibMom k x' b := by
  obtain ⟨i, A, hA, hAm, hg⟩ := exists_two_point x b hpos
  obtain ⟨i', A', hA', hAm', hg'⟩ := exists_two_point x' b (hm ▸ hpos)
  rw [← hm] at hAm' hg'
  set φ : ℕ → ℝ := fun j ↦ k (p.elt b j)
  have hφ : Monotone φ := by
    intro j j' hjj
    refine hk b ⟨_, proj_elt b j⟩ ⟨_, proj_elt b j'⟩ ?_
    rw [← fpos_le_fpos_iff]
    change p.fpos (p.elt b j) ≤ p.fpos (p.elt b j')
    rw [fpos_elt_min, fpos_elt_min]
    omega
  have hke : ∀ z : OrdReal E, p.fibMom k z b = ∑ e ∈ p.supp z b, coords z e * φ (p.fpos e) := by
    intro z
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [φ]
    rw [← (mem_supp.1 he).2, elt_fpos]
  have hfe : ∀ z : OrdReal E, p.fibMom p.fh z b =
      ∑ e ∈ p.supp z b, coords z e * (fun j : ℕ ↦ (j : ℝ)) (p.fpos e) := fun _ ↦ rfl
  rw [hke, hke, hg, hg']
  rw [hfe, hfe, hg, hg'] at hM
  refine two_point_le hφ hA hAm hA' hAm' ?_
  push_cast at hM
  linarith

/-- **Realized maps are fibrewise monotone**: over one base point, heights against a
frame-monotone function are ordered like heights. -/
theorem height_le_height_of_mono {k : E → ℝ} (hk : IsFrameMono p k) {x x' : OrdReal E}
    (hy : OrdReal.map p.proj x = OrdReal.map p.proj x') (ht : height p.fh x ≤ height p.fh x') :
    height k x ≤ height k x' := by
  have hm (b : B) : ∑ e ∈ p.supp x b, coords x e = ∑ e ∈ p.supp x' b, coords x' e := by
    rw [← coords_map_proj, ← coords_map_proj, hy]
  set S := (OrdReal.map p.proj x).val.support
  have hS : (OrdReal.map p.proj x').val.support = S := by rw [← hy]
  have hle : ∀ b ∈ S, p.fibMom p.fh x b ≤ p.fibMom p.fh x' b := by
    by_contra hne
    simp only [not_forall, not_le] at hne
    obtain ⟨b₂, hb₂S, hb₂⟩ := hne
    have hge : ∀ b ∈ S, p.fibMom p.fh x' b ≤ p.fibMom p.fh x b := fun b₁ _ ↦
      le_of_not_gt fun h₁ ↦ not_fibMom_lt_lt isHeight_fpos hy b₁ b₂ h₁ hb₂
    have hlt := Finset.sum_lt_sum hge ⟨b₂, hb₂S, hb₂⟩
    rw [← height_eq_sum_fibMom, ← hS, ← height_eq_sum_fibMom] at hlt
    linarith
  rw [height_eq_sum_fibMom (p := p) x, height_eq_sum_fibMom (p := p) x', hS]
  refine Finset.sum_le_sum fun b hb ↦ fibMom_le_of_fibMom_le hk (hm b) ?_ (hle b hb)
  rw [← coords_map_proj]
  exact coords_pos hb

end FCT.Truss.Bundle

namespace FCT.Truss

universe w

variable {E E' : Type w} [PartialOrder E] [PartialOrder E'] [DecidableEq E']

/-- Heights of realized points are heights against the composite. -/
lemma height_map (c : E →o E') (h : E' → ℝ) (x : OrdReal E) :
    Bundle.height h (OrdReal.map c x) = Bundle.height (h ∘ c) x := by
  have key : ∀ z : OrdReal E', Bundle.height h z = z.val.sum fun e a ↦ a * h e := fun _ ↦ rfl
  have key' : ∀ z : OrdReal E, Bundle.height (h ∘ c) z = z.val.sum fun e a ↦ a * h (c e) :=
    fun _ ↦ rfl
  rw [key, key', OrdReal.map_val, Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _)
    (fun _ _ _ ↦ add_mul _ _ _)]

end FCT.Truss

/-! ### Natural squares of truss tower maps -/

namespace FCT.Truss

universe u u'

/-- A **natural square** of truss tower maps through tower isomorphisms: on every level, the
isomorphisms carry the first map to the second. -/
def Tower.Hom.IsNatSq : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → {a' : C →o C'} → T.Hom T' a → Tower.Iso T S β →
    Tower.Iso T' S' β' → S.Hom S' a' → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, _, ⟨c, h⟩, ⟨i, j⟩,
    ⟨i', j'⟩, ⟨d, k⟩ =>
    (∀ e, i'.toOrderIso (c.toFun e) = d.toFun (i.toOrderIso e)) ∧ Tower.Hom.IsNatSq h j j' k

end FCT.Truss

/-! ### The realization of a map of closed 1-truss bundles -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-- Cellular models **compatible** with a stratified map over a poset map: the map is the
realized poset map on the models, and carries the label of a cell to the label of its image. -/
structure CellModel.Compat {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
    {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
    {P P' : Type w} [PartialOrder P] [PartialOrder P'] [DecidableEq P']
    (M : CellModel τ P) (M' : CellModel τ' P') (f : StratMap τ τ') (α : P →o P') : Prop where
  φ_apply : ∀ x, M'.φ (f.toFun x) = OrdReal.map α (M.φ x)
  lab_ι : ∀ a, f.lab (M.ι a) = M'.ι (α a)

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {B E : Type w} [PartialOrder B] [PartialOrder E] [Fintype B] [DecidableEq B] [Fintype E]
  {p : Bundle B E} {hc : ∀ y, (p.fibre y).IsClosed} {M : CellModel τ B}

omit [Fintype E] in
lemma realPt_fst (w : OrdReal E) : M.φ (realPt p hc M w).1.1 = OrdReal.map p.proj w :=
  Homeomorph.apply_symm_apply _ _

omit [Fintype E] in
lemma realPt_snd (w : OrdReal E) : (realPt p hc M w).1.2 = Bundle.height p.fh w := rfl

lemma realHomeo_realPt (w : OrdReal E) : realHomeo p hc M (realPt p hc M w) = w :=
  (realHomeo p hc M).apply_symm_apply w

lemma realPt_realHomeo (z : (realStage p hc M).total) : realPt p hc M (realHomeo p hc M z) = z :=
  (realHomeo p hc M).symm_apply_apply z

lemma φ_fst (z : (realStage p hc M).total) :
    M.φ z.1.1 = OrdReal.map p.proj (realHomeo p hc M z) := by
  conv_lhs => rw [← realPt_realHomeo z]
  exact realPt_fst _

lemma snd_eq (z : (realStage p hc M).total) : z.1.2 = Bundle.height p.fh (realHomeo p hc M z) := by
  conv_lhs => rw [← realPt_realHomeo z]
  exact realPt_snd _

variable {X' : Type u} [TopologicalSpace X'] {S' : Type v} {τ' : X' → S'}
  {B' E' : Type w} [PartialOrder B'] [PartialOrder E'] [Fintype B'] [DecidableEq B'] [Fintype E']
  [DecidableEq E'] {p' : Bundle B' E'} {hc' : ∀ y, (p'.fibre y).IsClosed} {M' : CellModel τ' B'}
  {α : B →o B'} {f : StratMap τ τ'}

omit [Fintype B] [DecidableEq B] [Fintype E] [Fintype B'] [DecidableEq B'] [Fintype E']
  [DecidableEq E'] in
lemma isFrameMono_fh_comp (c : p.HomOver p' α) : IsFrameMono p (p'.fh ∘ c.toFun) := by
  intro y s t hst
  have := c.frame_mono y hst
  rw [← fpos_le_fpos_iff] at this
  change (p'.fpos (c.toFun s.1) : ℝ) ≤ p'.fpos (c.toFun t.1)
  exact_mod_cast this

omit [Fintype B] [Fintype E] [Fintype B'] [Fintype E'] in
lemma map_proj_map (c : p.HomOver p' α) (w : OrdReal E) :
    OrdReal.map p'.proj (OrdReal.map c.toFun w) = OrdReal.map α (OrdReal.map p.proj w) := by
  rw [← ContinuousMap.comp_apply, ← OrdReal.map_comp, ← ContinuousMap.comp_apply,
    ← OrdReal.map_comp]
  congr 2
  exact OrderHom.ext _ _ (funext c.proj_toFun)

variable (p hc M p' hc' M') in
/-- **The realization of a map of closed 1-truss bundles** (DD Def 4.106, one stage): the
realized poset map of total posets, read through the homeomorphisms of the realizations with
`|Δ E|` and `|Δ E'|`. -/
def realStageHom (c : p.HomOver p' α) (hM : M.Compat M' f α) :
    MeshFamily.Hom (realStage p hc M) (realStage p' hc' M') f where
  toFun z := realPt p' hc' M' (OrdReal.map c.toFun (realHomeo p hc M z))
  continuous := continuous_realPt.comp
    ((OrdReal.map c.toFun).continuous.comp (realHomeo p hc M).continuous)
  lab s := (realCellModel p hc M).lift (fun e ↦ realLabel p' M' (c.toFun e)) (f.lab s.1, 0) s
  comm z := by
    rw [(realCellModel p hc M).label z, CellModel.lift_ι, (realCellModel p' hc' M').label]
    change realLabel p' M' (OrdReal.leastVertex (realHomeo p' hc' M' (realPt p' hc' M' _))) = _
    rw [realHomeo_realPt, OrdReal.leastVertex_map]
    rfl
  fst z := by
    change M'.φ.symm _ = _
    rw [Homeomorph.symm_apply_eq, hM.φ_apply, φ_fst, map_proj_map]
  mono z z' hzz hle := by
    change Bundle.height p'.fh _ ≤ Bundle.height p'.fh _
    rw [height_map, height_map]
    rw [snd_eq, snd_eq] at hle
    refine height_le_height_of_mono (isFrameMono_fh_comp c) ?_ hle
    rw [← φ_fst, ← φ_fst, hzz]

/-- The realized map is compatible with the cellular models of the realizations. -/
theorem compat_realStageHom (c : p.HomOver p' α) (hM : M.Compat M' f α) :
    (realCellModel p hc M).Compat (realCellModel p' hc' M')
      (realStageHom p hc M p' hc' M' c hM).toStratMap c.toFun where
  φ_apply z := realHomeo_realPt _
  lab_ι e := by
    change (realCellModel p hc M).lift (fun e ↦ realLabel p' M' (c.toFun e)) _ _ = _
    exact CellModel.lift_ι _ _ _ e

end MeshFamily

/-! ### Realizations of maps of closed truss towers -/

/-- **The classifying mesh of a map of closed truss towers** (DD Def 4.106, extended to
a cellular base) over compatible cellular models of the bases: the tower of realized stage
maps. -/
def CMshAux.map : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} → {T' : Truss.Tower n B'} →
    (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} → T.Hom T' α →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} → {M : CellModel τ B} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : CellModel τ' B'} → {f : StratMap τ τ'} → M.Compat M' f α →
    (CMshAux T hT M).Hom (CMshAux T' hT' M') f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨c, h⟩, _, _, _,
    _, M, _, _, _, _, M', _, hM =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    letI := p'.fintypeTotal
    letI : DecidableEq E' := Classical.decEq _
    ⟨MeshFamily.realStageHom p hc M p' hc' M' c hM,
      CMshAux.map ht ht' h (MeshFamily.compat_realStageHom c hM)⟩

/-- The point model is compatible with the identity. -/
lemma CellModel.compat_pointModel :
    pointModel.{0, 0, 0}.Compat pointModel.{0, 0, 0} (StratMap.id pointStrat) OrderHom.id where
  φ_apply x := by rw [OrdReal.map_id]; rfl
  lab_ι _ := rfl

/-- **The classifying mesh of a map of closed `n`-trusses** (DD Def 4.106). -/
def CMsh.map {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})} (hT : T.IsClosed)
    (hT' : T'.IsClosed) (c : T.Hom T' OrderHom.id) :
    (CMsh T hT).Hom (CMsh T' hT') (StratMap.id pointStrat) :=
  CMshAux.map hT hT' c CellModel.compat_pointModel

/-- **The entrance path truss functor on maps of closed towers** (DD Def 4.77). -/
def ETrs.map : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    (hT : T.IsClosedTower) → (hT' : T'.IsClosedTower) → {f : StratMap σ σ'} → T.Hom T' f →
    (ETrs T hT).Hom (ETrs T' hT') f.fpos
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ =>
    ⟨c.entrMap (MeshFamily.isEntrBundle_of_isClosedBundle hF) (MeshFamily.isEntrBundle_of_isClosedBundle hF'),
      ETrs.map hT hT' h⟩

/-! ### Naturality of `ETrs (CMsh T) ≅ T` -/

/-- **`ETrs (CMsh T) ≅ T` is natural** (DD Obs 4.108) over compatible cellular
models: the entrance path truss map of the realization of `c` is `c`, through the isomorphisms. -/
theorem isNatSq_etrsCMshAuxIso : {n : ℕ} → {B B' : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    [Fintype B'] → [DecidableEq B'] → {T : Truss.Tower n B} → {T' : Truss.Tower n B'} →
    (hT : T.IsClosed) → (hT' : T'.IsClosed) → {α : B →o B'} → (c : T.Hom T' α) →
    {X : Type u} → [TopologicalSpace X] → {S : Type w} → {τ : X → S} → {M : CellModel τ B} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type w} → {τ' : X' → S'} →
    {M' : CellModel τ' B'} → {f : StratMap τ τ'} → (hM : M.Compat M' f α) →
    [Fact (IsEntrAntisymm τ)] → [Fact (IsEntrAntisymm τ')] →
    (h₁ : (CMshAux T hT M).IsClosedTower) → (h₂ : (CMshAux T' hT' M').IsClosedTower) →
    Tower.Hom.IsNatSq (ETrs.map h₁ h₂ (CMshAux.map hT hT' c hM)) (etrsCMshAuxIso T hT M)
      (etrsCMshAuxIso T' hT' M') c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    trivial
  | _ + 1, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨hc, ht⟩, ⟨hc', ht'⟩, _, ⟨c, h⟩, _, _, _,
    _, M, _, _, _, _, M', _, hM, _, _, ⟨_, h₁⟩, ⟨_, h₂⟩ => by
    let := p.fintypeTotal
    let : DecidableEq E := Classical.decEq _
    let := p'.fintypeTotal
    let : DecidableEq E' := Classical.decEq _
    refine ⟨fun e ↦ ?_, isNatSq_etrsCMshAuxIso ht ht' h (MeshFamily.compat_realStageHom c hM)
      h₁ h₂⟩
    change (MeshFamily.realCellModel p' hc' M').cell _ =
      c.toFun ((MeshFamily.realCellModel p hc M).cell e)
    refine (MeshFamily.realCellModel p' hc' M').cell_eq ?_
    change _ = (MeshFamily.realStageHom p hc M p' hc' M' c hM).lab e.1
    conv_rhs => rw [← (MeshFamily.realCellModel p hc M).ι_cell e]
    exact ((MeshFamily.compat_realStageHom c hM).lab_ι _).symm

/-- **`ETrs (CMsh T) ≅ T` is natural** for maps of closed `n`-trusses (DD Obs 4.108). -/
theorem isNatSq_etrsCMshIso {n : ℕ} {T T' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (hT : T.IsClosed) (hT' : T'.IsClosed) (c : T.Hom T' OrderHom.id) :
    Tower.Hom.IsNatSq (ETrs.map (isClosedTower_CMsh T hT) (isClosedTower_CMsh T' hT')
      (CMsh.map hT hT' c)) (etrsCMshIso T hT) (etrsCMshIso T' hT') c :=
  isNatSq_etrsCMshAuxIso hT hT' c CellModel.compat_pointModel _ _

/-! ### Functoriality of the realization, on maps -/

/-- **`ETrs` respects agreement of maps**, closed towers. -/
theorem ETrs.map_congr : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.IsClosedTower) → (hT' : T'.IsClosedTower) →
    {f g : StratMap σ σ'} → {h : T.Hom T' f} → {k : T.Hom T' g} → h.Eqv k →
    (ETrs.map hT hT' h).Eqv (ETrs.map hT hT' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨he, hk⟩ =>
    ⟨fun t ↦ Subtype.ext (MeshFamily.Hom.lab_eq_of_toFun he t.2), ETrs.map_congr hT hT' hk⟩

/-- **The realization preserves identities**, as maps (functoriality of the classifying mesh functor, DD Notn 4.107). -/
theorem CMshAux.map_id : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    {T : Truss.Tower n B} → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → {M : CellModel τ B} → {f : StratMap τ τ} →
    (hM : M.Compat M f OrderHom.id) →
    (CMshAux.map hT hT (Tower.Hom.id T) hM).Eqv (MeshTower.Hom.id (CMshAux T hT M))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨E, p, _⟩, ⟨hc, ht⟩, _, _, _, _, M, _, hM => by
    let := p.fintypeTotal
    let : DecidableEq E := Classical.decEq _
    refine ⟨fun z ↦ ?_, CMshAux.map_id ht (MeshFamily.compat_realStageHom _ hM)⟩
    change MeshFamily.realPt p hc _ (OrdReal.map OrderHom.id _) = z
    rw [OrdReal.map_id]
    exact MeshFamily.realPt_realHomeo z

/-- **The realization preserves composition**, as maps (functoriality of the classifying mesh functor, DD Notn 4.107). -/
theorem CMshAux.map_comp : {n : ℕ} → {B B' B'' : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    [Fintype B'] → [DecidableEq B'] → [Fintype B''] → [DecidableEq B''] →
    {T : Truss.Tower n B} → {T' : Truss.Tower n B'} → {T'' : Truss.Tower n B''} →
    (hT : T.IsClosed) → (hT' : T'.IsClosed) → (hT'' : T''.IsClosed) → {α : B →o B'} →
    {β : B' →o B''} → (c : T.Hom T' α) → (d : T'.Hom T'' β) →
    {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} → {M : CellModel τ B} →
    {X' : Type u} → [TopologicalSpace X'] → {S' : Type v} → {τ' : X' → S'} →
    {M' : CellModel τ' B'} → {X'' : Type u} → [TopologicalSpace X''] → {S'' : Type v} →
    {τ'' : X'' → S''} → {M'' : CellModel τ'' B''} → {f : StratMap τ τ'} → {g : StratMap τ' τ''} →
    {e : StratMap τ τ''} → (hM : M.Compat M' f α) → (hM' : M'.Compat M'' g β) →
    (hM'' : M.Compat M'' e (β.comp α)) →
    (CMshAux.map hT hT'' (c.comp d) hM'').Eqv
      ((CMshAux.map hT hT' c hM).comp (CMshAux.map hT' hT'' d hM'))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, ⟨E, p, _⟩, ⟨E', p', _⟩, ⟨E'', p'', _⟩, ⟨hc, ht⟩,
    ⟨hc', ht'⟩, ⟨hc'', ht''⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, _, _, _, _, M, _, _, _, _, M', _, _, _, _,
    M'', _, _, _, hM, hM', hM'' => by
    let := p.fintypeTotal
    let : DecidableEq E := Classical.decEq _
    let := p'.fintypeTotal
    let : DecidableEq E' := Classical.decEq _
    let := p''.fintypeTotal
    let : DecidableEq E'' := Classical.decEq _
    refine ⟨fun z ↦ ?_, CMshAux.map_comp ht ht' ht'' h k (MeshFamily.compat_realStageHom c hM)
      (MeshFamily.compat_realStageHom d hM') (MeshFamily.compat_realStageHom (c.comp d) hM'')⟩
    change MeshFamily.realPt p'' hc'' M'' (OrdReal.map (d.toFun.comp c.toFun) _) =
      MeshFamily.realPt p'' hc'' M'' (OrdReal.map d.toFun (MeshFamily.realHomeo p' hc' M'
        (MeshFamily.realPt p' hc' M' (OrdReal.map c.toFun _))))
    rw [MeshFamily.realHomeo_realPt, OrdReal.map_comp]
    rfl

/-- **`CMsh` preserves identities**, as maps. -/
theorem CMsh.map_id {n : ℕ} {T : Truss.Tower n (PartOrd.of PUnit.{1})} (hT : T.IsClosed) :
    (CMsh.map hT hT (Tower.Hom.id T)).Eqv (MeshTower.Hom.id (CMsh T hT)) :=
  CMshAux.map_id hT CellModel.compat_pointModel

/-- **`CMsh` preserves composition**, as maps. -/
theorem CMsh.map_comp {n : ℕ} {T T' T'' : Truss.Tower n (PartOrd.of PUnit.{1})}
    (hT : T.IsClosed) (hT' : T'.IsClosed) (hT'' : T''.IsClosed) (c : T.Hom T' OrderHom.id)
    (d : T'.Hom T'' OrderHom.id) :
    (CMsh.map hT hT'' (c.comp d)).Eqv ((CMsh.map hT hT' c).comp (CMsh.map hT' hT'' d)) :=
  CMshAux.map_comp hT hT' hT'' c d CellModel.compat_pointModel CellModel.compat_pointModel
    CellModel.compat_pointModel

end FCT.Mesh
