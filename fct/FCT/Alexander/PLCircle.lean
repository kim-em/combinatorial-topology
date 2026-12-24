module

public import FCT.Alexander.Meisters
public import FCT.Alexander.Prism

/-!
# PL circles in the plane are simple polygons; the planar PL Schoenflies theorem

A subset `P` of `ℝ²` bi-PL homeomorphic to the boundary of the square (`diskBoundary 2`, the
sup-norm unit circle) is the polygon of a vertex cycle `l` with `IsSimplePolygon l`
(`PLHomeo.exists_isSimplePolygon`). With the ear induction of `FCT.Alexander.Meisters` this gives
the **planar PL Schoenflies theorem** in the ball-filling form, `BallFilling 2` (`ballFilling_two`),
and in the ambient form: every PL circle in the plane is PL-standard (`PLHomeo.isPLStandard`).
This is step 5 of the native Alexander theorem (PLAN §5.2 W3).

The extraction goes through a parameter interval.

* **Breakpoints.** A piecewise affine map of `[a, b]` (Tau Ceti `IsPiecewiseAffineOn`, finitely
  many convex polyhedra) is affine between consecutive points of a strictly increasing list
  `a, t₁, …, tₖ, b` (`IsPiecewiseAffineOn.exists_breakpoints`). The list contains the ends of the
  pieces, and two more points so that `k ≥ 2`. Consecutive pairs of a sorted list
  (`pathEdges`) have disjoint interiors and cover the interval
  (`Icc_inter_Icc_subset_of_mem_pathEdges`, `iUnion_Icc_pathEdges`).
* **Loops.** A piecewise affine loop `f : [a, b] → E`, injective on `[a, b)` with `f a = f b`,
  traces the simple polygon with vertices `f a, f t₁, …, f tₖ` (`exists_isSimplePolygon_of_loop`).
  Collinear consecutive edges are allowed in `IsSimplePolygon`, so the breakpoints need not be
  corners.
* **The square loop.** `squareLoop` runs once around the square `[-1, 1]²` on `[0, 8]`, affinely
  on each quarter. For a chart `φ : PLHomeo P (diskBoundary 2)`, the loop `φ⁻¹ ∘ squareLoop` is
  piecewise linear on the compact interval `[0, 8]`, hence piecewise affine there (Tau Ceti
  `IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional`), and the loop lemma applies.

References: the planar PL Schoenflies theorem is classical (E. E. Moise, *Geometric Topology in
Dimensions 2 and 3*, Springer (1977), §3; C. P. Rourke and B. J. Sanderson, *Introduction to
Piecewise-Linear Topology*, Springer (1972), Chapter 3).

Only Mathlib and `TauCeti` are imported (with the siblings `FCT.Alexander.Meisters` and
`FCT.Alexander.Prism`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Consecutive points of a sorted list -/

section Sorted

/-- Consecutive points of a strictly increasing list increase. -/
theorem fst_lt_snd_of_mem_pathEdges : ∀ {L : List ℝ}, L.Pairwise (· < ·) →
    ∀ {e : ℝ × ℝ}, e ∈ pathEdges L → e.1 < e.2
  | [], _, _, he => by simp at he
  | [_], _, _, he => by simp at he
  | p :: q :: l, hL, e, he => by
    rw [pathEdges_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact List.rel_of_pairwise_cons hL List.mem_cons_self
    · exact fst_lt_snd_of_mem_pathEdges hL.of_cons he

/-- No point of a strictly increasing list lies strictly between two consecutive ones. -/
theorem le_fst_or_snd_le_of_mem_pathEdges : ∀ {L : List ℝ}, L.Pairwise (· < ·) →
    ∀ {e : ℝ × ℝ}, e ∈ pathEdges L → ∀ {z : ℝ}, z ∈ L → z ≤ e.1 ∨ e.2 ≤ z
  | [], _, _, he, _, _ => by simp at he
  | [_], _, _, he, _, _ => by simp at he
  | p :: q :: l, hL, e, he, z, hz => by
    rw [pathEdges_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl le_rfl
      · right
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hL.of_cons hz).le
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl (List.rel_of_pairwise_cons hL (fst_mem_of_mem_pathEdges he)).le
      · exact le_fst_or_snd_le_of_mem_pathEdges hL.of_cons he hz

/-- The intervals between two different pairs of consecutive points of a strictly increasing list
meet at most in a common end. -/
theorem Icc_inter_Icc_subset_of_mem_pathEdges {L : List ℝ} (hL : L.Pairwise (· < ·))
    {e e' : ℝ × ℝ} (he : e ∈ pathEdges L) (he' : e' ∈ pathEdges L) (hne : e ≠ e') :
    Icc e.1 e.2 ∩ Icc e'.1 e'.2 ⊆ {e.1, e.2} ∩ {e'.1, e'.2} := by
  obtain ⟨s, t⟩ := e
  obtain ⟨s', t'⟩ := e'
  rintro y ⟨⟨h1, h2⟩, h3, h4⟩
  have hnd : ((pathEdges L).map Prod.fst).Nodup := by
    rw [map_fst_pathEdges]
    exact (hL.imp ne_of_lt).sublist (List.dropLast_sublist _)
  rcases le_fst_or_snd_le_of_mem_pathEdges hL he (fst_mem_of_mem_pathEdges he') with h5 | h5 <;>
    rcases le_fst_or_snd_le_of_mem_pathEdges hL he' (fst_mem_of_mem_pathEdges he) with h6 | h6
  · have hs : s = s' := le_antisymm h6 h5
    subst hs
    exact (hne (by rw [snd_eq_of_mem_of_nodup_map_fst hnd he he'])).elim
  · exact ⟨Or.inl (le_antisymm (h4.trans h6) h1), Or.inr (le_antisymm h4 (h6.trans h1))⟩
  · exact ⟨Or.inr (le_antisymm h2 (h5.trans h3)), Or.inl (le_antisymm (h2.trans h5) h3)⟩
  · exact ⟨Or.inr (le_antisymm h2 (h5.trans h3)), Or.inl (le_antisymm (h2.trans h5) h3)⟩

/-- The intervals between consecutive points of a sorted list from `a` to `b` cover `[a, b]`. -/
theorem iUnion_Icc_pathEdges : ∀ (a b : ℝ) (m : List ℝ), (a :: (m ++ [b])).Pairwise (· ≤ ·) →
    ⋃ e ∈ pathEdges (a :: (m ++ [b])), Icc e.1 e.2 = Icc a b
  | a, b, [], _ => by simp
  | a, b, c :: m, h => by
    rw [List.cons_append, pathEdges_cons_cons]
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    rw [iUnion_Icc_pathEdges c b m h.of_cons,
      Icc_union_Icc_eq_Icc (List.rel_of_pairwise_cons h List.mem_cons_self)
        (List.rel_of_pairwise_cons h.of_cons (by simp))]

end Sorted

/-! ### Breakpoints of a piecewise affine map of an interval -/

section Breakpoints

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Breakpoints.** A piecewise affine map of `[a, b]` is affine between consecutive points of a
strictly increasing list `a, t₁, …, tₖ, b` with `k ≥ 2`. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.exists_breakpoints {f : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : IsPiecewiseAffineOn f (Icc a b)) :
    ∃ m : List ℝ, (∀ t ∈ m, t ∈ Ioo a b) ∧ (a :: (m ++ [b])).Pairwise (· < ·) ∧
      2 ≤ m.length ∧
        ∀ e ∈ pathEdges (a :: (m ++ [b])), ∃ A : ℝ →ᴬ[ℝ] F, EqOn f A (Icc e.1 e.2) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := isPiecewiseAffineOn_iff.1 hf
  set I : Fin n → Set ℝ := fun i => Icc a b ∩ C i with hI
  set B : Finset ℝ := ((Finset.univ.image fun i => sInf (I i)) ∪
      (Finset.univ.image fun i => sSup (I i)) ∪ {(2 * a + b) / 3, (a + 2 * b) / 3}).filter
      (· ∈ Ioo a b) with hB
  set m := B.sort (· ≤ ·) with hm
  have hm1 : ∀ t ∈ m, t ∈ Ioo a b := fun t ht => (Finset.mem_filter.1 (Finset.mem_sort _ |>.1 ht)).2
  have hM : (a :: (m ++ [b])).Pairwise (· < ·) := by
    refine List.pairwise_cons.2 ⟨fun t ht => ?_, List.pairwise_append.2
      ⟨(Finset.sortedLT_sort B).pairwise, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.1 ht with ht | ht
      · exact (hm1 t ht).1
      · rw [List.mem_singleton.1 ht]
        exact hab
    · rw [List.mem_singleton.1 hy]
      exact (hm1 x hx).2
  have hMIcc : ∀ t ∈ a :: (m ++ [b]), t ∈ Icc a b := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨le_rfl, hab.le⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact Ioo_subset_Icc_self (hm1 t ht)
    · rw [List.mem_singleton.1 ht]
      exact ⟨hab.le, le_rfl⟩
  have hlist : ∀ x ∈ Icc a b, (x ∈ Ioo a b → x ∈ B) → x ∈ a :: (m ++ [b]) := by
    intro x hx hxB
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact List.mem_cons_self
    rcases eq_or_lt_of_le hx.2 with rfl | h2
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((Finset.mem_sort _).2 (hxB ⟨h1, h2⟩)))
  have hlen : 2 ≤ m.length := by
    rw [hm, Finset.length_sort]
    have h1 : (2 * a + b) / 3 ∈ B :=
      Finset.mem_filter.2 ⟨by simp, by constructor <;> linarith⟩
    have h2 : (a + 2 * b) / 3 ∈ B :=
      Finset.mem_filter.2 ⟨by simp, by constructor <;> linarith⟩
    have hne : (2 * a + b) / 3 ≠ (a + 2 * b) / 3 := by intro h; linarith
    calc 2 = ({(2 * a + b) / 3, (a + 2 * b) / 3} : Finset ℝ).card := (Finset.card_pair hne).symm
      _ ≤ B.card := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
  refine ⟨m, hm1, hM, hlen, ?_⟩
  rintro ⟨s, t⟩ he
  have hst : s < t := fst_lt_snd_of_mem_pathEdges hM he
  have hs := hMIcc s (fst_mem_of_mem_pathEdges he)
  have ht := hMIcc t (snd_mem_of_mem_pathEdges he)
  have hc : (s + t) / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [ht.2]⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hc)
  have hIc : (s + t) / 2 ∈ I i := ⟨hc, hi⟩
  have hbdd : BddBelow (I i) := ⟨a, fun x hx => hx.1.1⟩
  have hbdd' : BddAbove (I i) := ⟨b, fun x hx => hx.1.2⟩
  have hclosed : IsClosed (I i) := isClosed_Icc.inter (hC i).isClosed
  have hp : sInf (I i) ∈ I i := hclosed.csInf_mem ⟨_, hIc⟩ hbdd
  have hq : sSup (I i) ∈ I i := hclosed.csSup_mem ⟨_, hIc⟩ hbdd'
  have hpL : sInf (I i) ∈ a :: (m ++ [b]) := hlist _ hp.1 fun h => Finset.mem_filter.2
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))), h⟩
  have hqL : sSup (I i) ∈ a :: (m ++ [b]) := hlist _ hq.1 fun h => Finset.mem_filter.2
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))), h⟩
  have hps : sInf (I i) ≤ s := (le_fst_or_snd_le_of_mem_pathEdges hM he hpL).resolve_right
    fun h => by have := csInf_le hbdd hIc; simp only at h; linarith
  have hqt : t ≤ sSup (I i) := (le_fst_or_snd_le_of_mem_pathEdges hM he hqL).resolve_left
    fun h => by have := le_csSup hbdd' hIc; simp only at h; linarith
  have hsub : Icc s t ⊆ I i := (Icc_subset_Icc hps hqt).trans
    ((convex_iff_ordConnected.1 ((convex_Icc a b).inter (hC i).convex)).out hp hq)
  exact ⟨A i, (heq i).mono hsub⟩

end Breakpoints

/-! ### Piecewise affine loops trace simple polygons -/

section Loop

/-- A loop injective on `[a, b)` with `f a = f b` identifies two points of `[a, b]` only when they
are equal or the two ends. -/
theorem eq_or_of_loop {E : Type*} {f : ℝ → E} {a b : ℝ} (hab : a < b) (hinj : InjOn f (Ico a b))
    (hfab : f a = f b) {y y' : ℝ} (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) (h : f y = f y') :
    y = y' ∨ (y = a ∧ y' = b) ∨ (y = b ∧ y' = a) := by
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  rcases eq_or_lt_of_le hy.2 with hyb | hyb <;> rcases eq_or_lt_of_le hy'.2 with hyb' | hyb'
  · exact Or.inl (hyb.trans hyb'.symm)
  · subst hyb
    exact Or.inr (Or.inr ⟨rfl, hinj ⟨hy'.1, hyb'⟩ ha (by rw [← h, hfab])⟩)
  · subst hyb'
    exact Or.inr (Or.inl ⟨hinj ⟨hy.1, hyb⟩ ha (by rw [h, hfab]), rfl⟩)
  · exact Or.inl (hinj ⟨hy.1, hyb⟩ ⟨hy'.1, hyb'⟩ h)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **A piecewise affine loop traces a simple polygon.** If `f` is piecewise affine on `[a, b]`,
injective on `[a, b)` and `f a = f b`, then `f '' [a, b]` is the polygon of a simple vertex
cycle. -/
theorem exists_isSimplePolygon_of_loop {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : IsPiecewiseAffineOn f (Icc a b)) (hinj : InjOn f (Ico a b)) (hfab : f a = f b) :
    ∃ l, IsSimplePolygon l ∧ polygonSet l = f '' Icc a b := by
  obtain ⟨m, hm, hM, hlen, hA⟩ := hf.exists_breakpoints hab
  have hMIcc : ∀ t ∈ a :: (m ++ [b]), t ∈ Icc a b := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨le_rfl, hab.le⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact Ioo_subset_Icc_self (hm t ht)
    · rw [List.mem_singleton.1 ht]
      exact ⟨hab.le, le_rfl⟩
  have hseg : ∀ e ∈ pathEdges (a :: (m ++ [b])),
      f '' Icc e.1 e.2 = segment ℝ (f e.1) (f e.2) := fun e he => by
    obtain ⟨A, hA⟩ := hA e he
    exact hA.image_Icc_eq_segment (fst_lt_snd_of_mem_pathEdges hM he).le
  have hcyc : cycleEdges (f a :: m.map f) = (pathEdges (a :: (m ++ [b]))).map (Prod.map f f) := by
    rw [cycleEdges_cons, ← pathEdges_map, List.map_cons, List.map_append, List.map_singleton, hfab]
  have hIco : ∀ x ∈ a :: m, x ∈ Ico a b := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨le_rfl, hab⟩
    · exact Ioo_subset_Ico_self (hm x hx)
  refine ⟨f a :: m.map f, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [List.length_cons, List.length_map]
    omega
  · rw [← List.map_cons]
    refine List.Nodup.map_on (fun x hx y hy hxy => hinj (hIco x hx) (hIco y hy) hxy) ?_
    exact ((hM.sublist ((List.sublist_append_left m [b]).cons_cons a)).imp ne_of_lt)
  · intro e he e' he' hne
    rw [hcyc, List.mem_map] at he he'
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := he
    obtain ⟨⟨s', t'⟩, hst', rfl⟩ := he'
    have hne' : (s, t) ≠ (s', t') := fun h => hne (by rw [h])
    rintro x ⟨hx, hx'⟩
    simp only [Prod.map] at hx hx' ⊢
    rw [← hseg _ hst] at hx
    rw [← hseg _ hst'] at hx'
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', hyy⟩ := hx'
    have hs := hMIcc s (fst_mem_of_mem_pathEdges hst)
    have ht := hMIcc t (snd_mem_of_mem_pathEdges hst)
    have hs' := hMIcc s' (fst_mem_of_mem_pathEdges hst')
    have ht' := hMIcc t' (snd_mem_of_mem_pathEdges hst')
    have hyab : y ∈ Icc a b := ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩
    have hy'ab : y' ∈ Icc a b := ⟨hs'.1.trans hy'.1, hy'.2.trans ht'.2⟩
    rcases eq_or_of_loop hab hinj hfab hyab hy'ab hyy.symm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h
      obtain ⟨h1, h2⟩ := Icc_inter_Icc_subset_of_mem_pathEdges hM hst hst' hne' ⟨hy, hy'⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 ⊢
      exact ⟨h1.imp (congrArg f) (congrArg f), h2.imp (congrArg f) (congrArg f)⟩
    · have hsa : s = a := le_antisymm (h1 ▸ hy.1) hs.1
      have htb : t' = b := le_antisymm ht'.2 (h2 ▸ hy'.2)
      exact ⟨Or.inl (by rw [h1, hsa]), Or.inr (mem_singleton_iff.2 (by rw [h1, hfab, htb]))⟩
    · have htb : t = b := le_antisymm ht.2 (h1 ▸ hy.2)
      have hsa : s' = a := le_antisymm (h2 ▸ hy'.1) hs'.1
      exact ⟨Or.inr (mem_singleton_iff.2 (by rw [h1, htb])), Or.inl (by rw [h1, ← hfab, hsa])⟩
  · rw [polygonSet_eq_biUnion (List.cons_ne_nil _ _), hcyc,
      ← iUnion_Icc_pathEdges a b m (hM.imp le_of_lt), image_iUnion₂]
    ext x
    simp only [mem_iUnion₂, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
      exact ⟨e, he, by rw [hseg e he]; exact hx⟩
    · rintro ⟨e, he, hx⟩
      exact ⟨_, ⟨e, he, rfl⟩, by rw [hseg e he] at hx; exact hx⟩

end Loop

/-! ### The square loop -/

section Square

theorem mem_diskBoundary_two_iff (y : Fin 2 → ℝ) :
    y ∈ diskBoundary 2 ↔ (|y 0| ≤ 1 ∧ |y 1| ≤ 1) ∧ (1 ≤ |y 0| ∨ 1 ≤ |y 1|) := by
  have h1 : ‖y‖ ≤ 1 ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    simp [pi_norm_le_iff_of_nonneg, Fin.forall_fin_two, Real.norm_eq_abs]
  have h2 : ‖y‖ < 1 ↔ |y 0| < 1 ∧ |y 1| < 1 := by
    simp [pi_norm_lt_iff, Fin.forall_fin_two, Real.norm_eq_abs]
  have h3 : 1 ≤ ‖y‖ ↔ 1 ≤ |y 0| ∨ 1 ≤ |y 1| := by
    rw [← not_iff_not, not_le, h2, not_or, not_le, not_le]
  rw [diskBoundary, mem_sphere_zero_iff_norm, le_antisymm_iff, h1, h3]

/-- The **square loop**: once around the boundary of `[-1, 1]²` on `[0, 8]`, anticlockwise from the
corner `(1, -1)`, affinely on each quarter `[2k, 2k + 2]`. -/
noncomputable def squareLoop (t : ℝ) : Fin 2 → ℝ :=
  ![max (-1) (min 1 (|t - 5| - 2)), max (-1) (min 1 (2 - |t - 3|))]

theorem clamp_eq_one {u : ℝ} (h : 1 ≤ u) : max (-1) (min 1 u) = 1 := by
  rw [min_eq_left h, max_eq_right (by norm_num)]

theorem clamp_eq_neg_one {u : ℝ} (h : u ≤ -1) : max (-1) (min 1 u) = -1 := by
  rw [min_eq_right (by linarith), max_eq_left h]

theorem clamp_eq_self {u : ℝ} (h₁ : -1 ≤ u) (h₂ : u ≤ 1) : max (-1) (min 1 u) = u := by
  rw [min_eq_right h₂, max_eq_right h₁]

theorem squareLoop_apply_zero (t : ℝ) : squareLoop t 0 = max (-1) (min 1 (|t - 5| - 2)) := rfl

theorem squareLoop_apply_one (t : ℝ) : squareLoop t 1 = max (-1) (min 1 (2 - |t - 3|)) := rfl

theorem squareLoop_of_mem_Icc_zero_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    squareLoop t = ![1, t - 1] := by
  obtain ⟨h1, h2⟩ := ht
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, squareLoop_apply_zero, Matrix.cons_val_zero]
    rw [abs_of_nonpos (by linarith), clamp_eq_one (by linarith)]
  · simp only [Fin.mk_one, squareLoop_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_nonpos (by linarith), clamp_eq_self (by linarith) (by linarith)]
    ring

theorem squareLoop_of_mem_Icc_two_four {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 4) :
    squareLoop t = ![3 - t, 1] := by
  obtain ⟨h1, h2⟩ := ht
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, squareLoop_apply_zero, Matrix.cons_val_zero]
    rw [abs_of_nonpos (by linarith), clamp_eq_self (by linarith) (by linarith)]
    ring
  · simp only [Fin.mk_one, squareLoop_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rcases le_total t 3 with h | h
    · rw [abs_of_nonpos (by linarith), clamp_eq_one (by linarith)]
    · rw [abs_of_nonneg (by linarith), clamp_eq_one (by linarith)]

theorem squareLoop_of_mem_Icc_four_six {t : ℝ} (ht : t ∈ Icc (4 : ℝ) 6) :
    squareLoop t = ![-1, 5 - t] := by
  obtain ⟨h1, h2⟩ := ht
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, squareLoop_apply_zero, Matrix.cons_val_zero]
    rcases le_total t 5 with h | h
    · rw [abs_of_nonpos (by linarith), clamp_eq_neg_one (by linarith)]
    · rw [abs_of_nonneg (by linarith), clamp_eq_neg_one (by linarith)]
  · simp only [Fin.mk_one, squareLoop_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_nonneg (by linarith), clamp_eq_self (by linarith) (by linarith)]
    ring

theorem squareLoop_of_mem_Icc_six_eight {t : ℝ} (ht : t ∈ Icc (6 : ℝ) 8) :
    squareLoop t = ![t - 7, -1] := by
  obtain ⟨h1, h2⟩ := ht
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, squareLoop_apply_zero, Matrix.cons_val_zero]
    rw [abs_of_nonneg (by linarith), clamp_eq_self (by linarith) (by linarith)]
    ring
  · simp only [Fin.mk_one, squareLoop_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_nonneg (by linarith), clamp_eq_neg_one (by linarith)]

theorem squareLoop_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) :
    (t ≤ 2 ∧ squareLoop t = ![1, t - 1]) ∨ (2 ≤ t ∧ t ≤ 4 ∧ squareLoop t = ![3 - t, 1]) ∨
      (4 ≤ t ∧ t ≤ 6 ∧ squareLoop t = ![-1, 5 - t]) ∨ (6 ≤ t ∧ squareLoop t = ![t - 7, -1]) := by
  obtain ⟨h0, h8⟩ := ht
  rcases le_total t 2 with h2 | h2
  · exact Or.inl ⟨h2, squareLoop_of_mem_Icc_zero_two ⟨h0, h2⟩⟩
  rcases le_total t 4 with h4 | h4
  · exact Or.inr (Or.inl ⟨h2, h4, squareLoop_of_mem_Icc_two_four ⟨h2, h4⟩⟩)
  rcases le_total t 6 with h6 | h6
  · exact Or.inr (Or.inr (Or.inl ⟨h4, h6, squareLoop_of_mem_Icc_four_six ⟨h4, h6⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h6, squareLoop_of_mem_Icc_six_eight ⟨h6, h8⟩⟩))

theorem squareLoop_zero : squareLoop 0 = ![1, -1] := by
  rw [squareLoop_of_mem_Icc_zero_two ⟨le_rfl, by norm_num⟩]
  norm_num

theorem squareLoop_eight : squareLoop 8 = ![1, -1] := by
  rw [squareLoop_of_mem_Icc_six_eight ⟨by norm_num, le_rfl⟩]
  norm_num

/-- The square loop runs once around the square boundary. -/
theorem image_squareLoop : squareLoop '' Icc 0 8 = diskBoundary 2 := by
  ext y
  rw [mem_diskBoundary_two_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have := ht.1
    have := ht.2
    rcases squareLoop_cases ht with ⟨h2, e⟩ | ⟨h2, h4, e⟩ | ⟨h4, h6, e⟩ | ⟨h6, e⟩ <;>
      rw [e] <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_neg]
    · exact ⟨⟨le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩, Or.inl le_rfl⟩
    · exact ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, le_rfl⟩, Or.inr le_rfl⟩
    · exact ⟨⟨le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩, Or.inl le_rfl⟩
    · exact ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, le_rfl⟩, Or.inr le_rfl⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    rw [abs_le] at h0 h1
    have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    rcases h with h | h <;> rcases le_abs'.1 h with h' | h'
    · -- y 0 = -1
      refine ⟨5 - y 1, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_of_mem_Icc_four_six ⟨by linarith, by linarith⟩, hy]
      congr 1
      · linarith
      · simp
    · refine ⟨y 1 + 1, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_of_mem_Icc_zero_two ⟨by linarith, by linarith⟩, hy]
      congr 1
      · linarith
      · simp
    · refine ⟨y 0 + 7, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_of_mem_Icc_six_eight ⟨by linarith, by linarith⟩, hy]
      congr 1
      · simp
      · simp; linarith
    · refine ⟨3 - y 0, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_of_mem_Icc_two_four ⟨by linarith, by linarith⟩, hy]
      congr 1
      · simp
      · simp; linarith

theorem mapsTo_squareLoop : MapsTo squareLoop (Icc 0 8) (diskBoundary 2) := fun _ ht =>
  image_squareLoop ▸ mem_image_of_mem _ ht

/-- The square loop is injective on `[0, 8)`. -/
theorem injOn_squareLoop : InjOn squareLoop (Ico 0 8) := by
  intro s hs t ht hst
  have h := hst
  rcases squareLoop_cases (Ico_subset_Icc_self hs) with
    ⟨a1, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, e⟩ <;>
    rcases squareLoop_cases (Ico_subset_Icc_self ht) with ⟨b1, e'⟩ | ⟨b1, b2, e'⟩ | ⟨b1, b2, e'⟩ |
      ⟨b1, e'⟩ <;>
    · rw [e, e'] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have := hs.1; have := hs.2; have := ht.1; have := ht.2
      linarith

/-- The four quarters `[2k, 2k + 2]` of the parameter interval of the square loop. -/
def squareInterval : Fin 4 → Set ℝ := ![Icc 0 2, Icc 2 4, Icc 4 6, Icc 6 8]

/-- The affine maps parametrising the four sides of the square. -/
noncomputable def squarePiece : Fin 4 → ℝ →ᴬ[ℝ] (Fin 2 → ℝ) :=
  ![ContinuousAffineMap.lineMap ![1, -1] ![1, 0], ContinuousAffineMap.lineMap ![3, 1] ![2, 1],
    ContinuousAffineMap.lineMap ![-1, 5] ![-1, 4], ContinuousAffineMap.lineMap ![-7, -1] ![-6, -1]]

/-- The square loop is affine on each quarter. -/
theorem eqOn_squarePiece (k : Fin 4) : EqOn squareLoop (squarePiece k) (squareInterval k) := by
  intro t ht
  fin_cases k <;> simp only [squareInterval, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht ⊢
  · rw [squareLoop_of_mem_Icc_zero_two ht]
    ext i
    fin_cases i <;>
      simp [squarePiece, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
  · rw [squareLoop_of_mem_Icc_two_four ht]
    ext i
    fin_cases i <;>
      simp [squarePiece, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
    ring
  · rw [squareLoop_of_mem_Icc_four_six ht]
    ext i
    fin_cases i <;>
      simp [squarePiece, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module] <;>
      ring
  · rw [squareLoop_of_mem_Icc_six_eight ht]
    ext i
    fin_cases i <;>
      simp [squarePiece, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module] <;>
      ring

theorem isConvexPolyhedron_squareInterval (k : Fin 4) : IsConvexPolyhedron (squareInterval k) := by
  fin_cases k <;> exact isConvexPolyhedron_Icc _ _

theorem Icc_zero_eight_eq_iUnion : Icc (0 : ℝ) 8 = ⋃ k, squareInterval k := by
  ext t
  simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, squareInterval]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, mem_Icc, or_false]
  constructor
  · rintro ⟨h0, h8⟩
    rcases le_total t 2 with h2 | h2
    · exact Or.inl ⟨h0, h2⟩
    rcases le_total t 4 with h4 | h4
    · exact Or.inr (Or.inl ⟨h2, h4⟩)
    rcases le_total t 6 with h6 | h6
    · exact Or.inr (Or.inr (Or.inl ⟨h4, h6⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h6, h8⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- The square loop is piecewise affine on `[0, 8]`. -/
theorem isPiecewiseAffineOn_squareLoop : IsPiecewiseAffineOn squareLoop (Icc 0 8) :=
  isPiecewiseAffineOn_of_finite isConvexPolyhedron_squareInterval Icc_zero_eight_eq_iUnion.subset
    fun k => (eqOn_squarePiece k).mono inter_subset_right

end Square

/-! ### PL circles and the planar PL Schoenflies theorem -/

/-- **A PL circle in the plane is a simple polygon.** A subset of `ℝ²` bi-PL homeomorphic to the
square boundary is the polygon of a simple vertex cycle. -/
theorem PLHomeo.exists_isSimplePolygon {P : Set (Fin 2 → ℝ)} (φ : PLHomeo P (diskBoundary 2)) :
    ∃ l, IsSimplePolygon l ∧ polygonSet l = P := by
  obtain ⟨g, hg, hgφ⟩ := φ.isPLEquiv.pl_symm
  have hgP : ∀ y (hy : y ∈ diskBoundary 2), g y = φ.homeo.symm ⟨y, hy⟩ := fun y hy => hgφ ⟨y, hy⟩
  have hf : IsPiecewiseAffineOn (g ∘ squareLoop) (Icc 0 8) :=
    (hg.comp isPiecewiseAffineOn_squareLoop.isPLOn
      mapsTo_squareLoop).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional isCompact_Icc
  have hinj : InjOn (g ∘ squareLoop) (Ico 0 8) := by
    intro s hs t ht hst
    have hs' := mapsTo_squareLoop (Ico_subset_Icc_self hs)
    have ht' := mapsTo_squareLoop (Ico_subset_Icc_self ht)
    simp only [Function.comp_apply, hgP _ hs', hgP _ ht'] at hst
    exact injOn_squareLoop hs ht (congrArg Subtype.val (φ.homeo.symm.injective (Subtype.ext hst)))
  obtain ⟨l, hl, hlP⟩ := exists_isSimplePolygon_of_loop (by norm_num : (0 : ℝ) < 8) hf hinj
    (by simp only [Function.comp_apply, squareLoop_zero, squareLoop_eight])
  refine ⟨l, hl, hlP.trans ?_⟩
  rw [image_comp, image_squareLoop]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hgP y hy]
    exact Subtype.prop _
  · intro hx
    refine ⟨φ.homeo ⟨x, hx⟩, (φ.homeo ⟨x, hx⟩).2, ?_⟩
    rw [hgP _ (φ.homeo ⟨x, hx⟩).2]
    simp

/-- **PL circles in the plane are PL-standard**: carried onto the frontier of a solid polygon by
an ambient bi-PL automorphism supported in any given convex open neighbourhood. -/
theorem PLHomeo.isPLStandard {P : Set (Fin 2 → ℝ)} (φ : PLHomeo P (diskBoundary 2)) :
    IsPLStandard 2 P := by
  obtain ⟨l, hl, rfl⟩ := φ.exists_isSimplePolygon
  exact hl.isPLStandard

/-- **The planar PL Schoenflies theorem** (ball-filling form of `BallFilling 2`): every PL circle in
`ℝ²` bounds a PL disk, with a bi-PL chart onto the closed square carrying exactly the circle onto
the square boundary. -/
theorem ballFilling_two : BallFilling 2 := fun _ ⟨φ⟩ => φ.isPLStandard.exists_isPLBallFilling

end FCT.Geometry
