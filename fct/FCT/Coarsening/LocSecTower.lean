module

public import FCT.Coarsening.PLCyl

/-!
# Section towers with open or closed fibre ends

Towards the flat framed Hauptvermutung for locally closed supports
(`NMesh.FlatFramedHauptvermutungLocClosed`; Dorn–Douglas, *Framed combinatorial topology*,
arXiv:2112.14700, Cor 5.6): the source side of the compact proof (FCT/Coarsening/PLCyl.lean)
without compactness.

* **`PLTower.SecTowerOC`**: section towers whose stages need not be compact.  The sections are
  piecewise linear on the whole stage; each end of a fibre, on the lowest or highest section, is
  open or closed (`loC`, `hiC`); each stage is a union of open simplices of a finite complex whose
  polyhedron is its closure.
* **`PLCyl.exists_levelOC`** (one level): as `PLCyl.exists_level`, with `lo` and `hi` continuous on
  the projection `X` of a union `Y` of open simplices only.  The subdivision of the projection of
  the closure has `X` as a union of open simplices (`PLCyl.IsOpenCells`), because points of one open
  simplex have the zeros of the inequalities in the same order, so positions match
  (`PLCyl.exists_forall_lt_iff`); `lo` and `hi` are one zero on each open simplex in `X`
  (`PLCyl.exists_eqOn_of_select_intrinsicInterior`); the sections are continuous on `X`
  (`PLCyl.continuousOn_ost`), hence piecewise linear on `X`, with the closed simplices meeting `X`
  as pieces.
* **`PLCyl.IsCylOC`**, **`PLCyl.exists_secTowerOC`**: supports with fibres between continuous
  bounds, open or closed at the ends, carry such towers, with sections in the same order over
  points of the same position, positions determining the end types and the closed simplices of the
  top triangulation.
* **`PLCyl.isCylOC_of_mesh`** and **`PLCyl.exists_secTowerOC_of_isPLStrat`**: supports of bundle
  meshes are of this kind, so a piecewise linear stratification with a refining bundle mesh carries
  a section tower with open or closed fibre ends whose positions determine the labels.  Neither
  compactness nor local closedness is used.
-/

@[expose] public section

noncomputable section

open Set Function Finset Topology Filter

namespace FCT.Mesh.PLTower

/-- **A section tower with open or closed fibre ends** on stagewise supports `Z k ⊆ ℝᵏ`: as
`SecTower`, at each level `k < n` finitely many sections `σ k 0 ≤ ⋯ ≤ σ k (M k)`, piecewise linear
on the whole stage `Z k`, such that `Z (k + 1)` lies between the lowest and the highest; it contains
the region strictly between them, and over `x` contains the point on the lowest (highest) section
exactly when `loC k x` (`hiC k x`) holds.  Each stage is a union of open simplices of a finite
complex whose polyhedron is the closure of the stage; it need not be compact. -/
structure SecTowerOC (n : ℕ) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (M : ℕ → ℕ) where
  /-- The sections over `ℝᵏ`. -/
  σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ
  /-- The lower end of the fibre over a point is closed. -/
  loC : (k : ℕ) → (Fin k → ℝ) → Prop
  /-- The upper end of the fibre over a point is closed. -/
  hiC : (k : ℕ) → (Fin k → ℝ) → Prop
  zero : ∀ x, x ∈ Z ⟨0, Nat.zero_lt_succ n⟩
  pl : ∀ k (hk : k < n), ∀ j ≤ M k, TauCeti.IsPLOn (σ k j) (Z ⟨k, by omega⟩)
  mono : ∀ k (hk : k < n), ∀ j < M k, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ →
    σ k j x ≤ σ k (j + 1) x
  supp : ∀ k (hk : k < n) (v : Fin (k + 1) → ℝ), v ∈ Z ⟨k + 1, by omega⟩ ↔
    Fin.init v ∈ Z ⟨k, by omega⟩ ∧ σ k 0 (Fin.init v) ≤ v (Fin.last k) ∧
      v (Fin.last k) ≤ σ k (M k) (Fin.init v) ∧
      (v (Fin.last k) = σ k 0 (Fin.init v) → loC k (Fin.init v)) ∧
      (v (Fin.last k) = σ k (M k) (Fin.init v) → hiC k (Fin.init v))
  cells : ∀ k : Fin (n + 1), ∃ K : Geometry.SimplicialComplex ℝ (Fin k → ℝ), K.faces.Finite ∧
    K.space = closure (Z k) ∧ ∀ x ∈ Z k, ∀ s ∈ K.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) →
      intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) ⊆ Z k

end FCT.Mesh.PLTower

namespace FCT.Mesh.PLCyl

open PLTower

/-! ### Order statistics vary continuously -/

lemma cle_le_cle_add {f g : ℕ → ℝ} {N : ℕ} {ε : ℝ} (h : ∀ l ≤ N, g l ≤ f l + ε) (t : ℝ) :
    cle f N t ≤ cle g N (t + ε) :=
  card_le_card fun i hi ↦ by
    rw [mem_filter_range] at hi ⊢
    exact ⟨hi.1, (h i hi.1).trans (by linarith [hi.2])⟩

lemma ost_le_ost_add {f g : ℕ → ℝ} {N j : ℕ} (hj : j ≤ N) {ε : ℝ}
    (h : ∀ l ≤ N, g l ≤ f l + ε) : ost g N j ≤ ost f N j + ε :=
  (ost_le_iff hj).2 (((ost_le_iff hj).1 le_rfl).trans_le (cle_le_cle_add h _))

/-- **Order statistics of continuous functions are continuous.** -/
lemma continuousOn_ost {E : Type*} [TopologicalSpace E] {X : Set E} {f : ℕ → E → ℝ} {N j : ℕ}
    (hj : j ≤ N) (hf : ∀ l ≤ N, ContinuousOn (f l) X) :
    ContinuousOn (fun x ↦ ost (fun l ↦ f l x) N j) X := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ y in 𝓝[X] x, ∀ l ∈ range (N + 1), dist (f l y) (f l x) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro l hl
    exact Metric.tendsto_nhds.1 (hf l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) x hx) _
      (half_pos hε)
  filter_upwards [hev] with y hy
  have hy' : ∀ l ≤ N, |f l y - f l x| < ε / 2 := fun l hl ↦ by
    have := hy l (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    rwa [Real.dist_eq] at this
  have h1 := ost_le_ost_add (f := fun l ↦ f l x) (g := fun l ↦ f l y) hj (ε := ε / 2)
    fun l hl ↦ by linarith [(abs_lt.1 (hy' l hl)).2]
  have h2 := ost_le_ost_add (f := fun l ↦ f l y) (g := fun l ↦ f l x) hj (ε := ε / 2)
    fun l hl ↦ by linarith [(abs_lt.1 (hy' l hl)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Matching positions -/

/-- A value strictly between two finite families of reals, each value of the first below each of
the second. -/
lemma exists_between_finite {ι : Type*} [Finite ι] {p : ι → Prop} {g : ι → ℝ}
    (h : ∀ a b, p a → ¬ p b → g a < g b) : ∃ c, ∀ i, (p i → g i < c) ∧ (¬ p i → c < g i) := by
  set S := {i | p i}
  set T := {i | ¬ p i}
  rcases S.eq_empty_or_nonempty with hS | hS <;> rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨0, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · exact absurd (show i ∈ S from hi) (hS ▸ notMem_empty i)
    · exact absurd (show i ∈ T from hi) (hT ▸ notMem_empty i)
  · obtain ⟨b, hb, hbm⟩ := Set.exists_min_image T g (Set.toFinite T) hT
    refine ⟨g b - 1, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by linarith [hbm i hi]⟩⟩
    exact absurd (show i ∈ S from hi) (hS ▸ notMem_empty i)
  · obtain ⟨a, ha, ham⟩ := Set.exists_max_image S g (Set.toFinite S) hS
    refine ⟨g a + 1, fun i ↦ ⟨fun hi ↦ by linarith [ham i hi], fun hi ↦ ?_⟩⟩
    exact absurd (show i ∈ T from hi) (hT ▸ notMem_empty i)
  · obtain ⟨a, ha, ham⟩ := Set.exists_max_image S g (Set.toFinite S) hS
    obtain ⟨b, hb, hbm⟩ := Set.exists_min_image T g (Set.toFinite T) hT
    have hab := h a b ha hb
    refine ⟨(g a + g b) / 2, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · linarith [ham i hi]
    · linarith [hbm i hi]

/-- **Matching positions**: for two finite families of reals in the same order, every position
relative to the first is a position relative to the second. -/
lemma exists_forall_lt_iff {ι : Type*} [Finite ι] {f g : ι → ℝ}
    (hfg : ∀ a b, (f a ≤ f b ↔ g a ≤ g b)) (t : ℝ) :
    ∃ t', ∀ i, (f i < t ↔ g i < t') ∧ (f i ≤ t ↔ g i ≤ t') := by
  by_cases ht : ∃ i, f i = t
  · obtain ⟨i, rfl⟩ := ht
    refine ⟨g i, fun a ↦ ⟨?_, hfg a i⟩⟩
    simpa only [not_le] using not_congr (hfg i a)
  · push Not at ht
    obtain ⟨c, hc⟩ := exists_between_finite (p := fun i ↦ f i < t) (g := g) fun a b ha hb ↦ by
      have hab : f a < f b := ha.trans_le (not_lt.1 hb)
      simpa only [not_le] using (not_congr (hfg b a)).1 (not_le.2 hab)
    refine ⟨c, fun i ↦ ?_⟩
    by_cases hi : f i < t
    · exact ⟨⟨fun _ ↦ (hc i).1 hi, fun _ ↦ hi⟩, ⟨fun _ ↦ ((hc i).1 hi).le, fun _ ↦ hi.le⟩⟩
    · have hti : t < f i := lt_of_le_of_ne (not_lt.1 hi) (ht i).symm
      have hci := (hc i).2 hi
      exact ⟨⟨fun h ↦ absurd h hi, fun h ↦ absurd h (not_lt.2 hci.le)⟩,
        ⟨fun h ↦ absurd h (not_le.2 hti), fun h ↦ absurd h (not_le.2 hci)⟩⟩

/-! ### Continuous selections on open simplices -/

section Select

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A continuous selection of comparable affine functions on an open simplex**: the form of
`exists_eqOn_of_select` with continuity and the selection on the intrinsic interior only. -/
lemma exists_eqOn_of_select_intrinsicInterior {ι : Type*} [Finite ι] {Δ : Finset E}
    (hΔ : Δ.Nonempty) {a : ι → E →ᴬ[ℝ] ℝ}
    (hcmp : ∀ i j, Cmp (convexHull ℝ (Δ : Set E)) (a i) (a j)) {u : E → ℝ}
    (hu : ContinuousOn u (intrinsicInterior ℝ (convexHull ℝ (Δ : Set E))))
    (hsel : ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set E)), ∃ i, u z = a i z) :
    ∃ i, EqOn u (a i) (intrinsicInterior ℝ (convexHull ℝ (Δ : Set E))) := by
  set C := convexHull ℝ (Δ : Set E)
  set R := intrinsicInterior ℝ C
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
    (hΔ.to_set.mono (subset_convexHull ℝ _))
  obtain ⟨i₀, hi₀⟩ := hsel x₀ hx₀
  let A : ι → Set E := fun i ↦ {z | z ∈ R ∧ u z = a i z}
  have hA : ∀ i, R ∩ closure (A i) ⊆ A i := by
    rintro i z ⟨hzR, hzc⟩
    refine ⟨hzR, ?_⟩
    have hc : ContinuousWithinAt (fun w ↦ u w - a i w) (A i) z :=
      ((hu z hzR).sub (a i).continuous.continuousWithinAt).mono fun w hw ↦ hw.1
    have h1 := hc.closure_le hzc (continuousWithinAt_const (b := (0 : ℝ)))
      fun w hw ↦ (sub_eq_zero.2 hw.2).le
    have h2 := (continuousWithinAt_const (b := (0 : ℝ))).closure_le hzc hc
      fun w hw ↦ (sub_eq_zero.2 hw.2).ge
    exact sub_eq_zero.1 (le_antisymm h1 h2)
  set U := closure (A i₀)
  set V := ⋃ i ∈ {i | ¬ EqOn (a i) (a i₀) C}, closure (A i)
  have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun i _ ↦ isClosed_closure
  have hR := (convex_intrinsicInterior (convex_convexHull ℝ (Δ : Set E))).isPreconnected
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.1 hR U V isClosed_closure hV
    (fun z hz ↦ by
      obtain ⟨i, hi⟩ := hsel z hz
      by_cases he : EqOn (a i) (a i₀) C
      · exact Or.inl (subset_closure ⟨hz, by rw [hi, he (intrinsicInterior_subset hz)]⟩)
      · exact Or.inr (mem_biUnion he (subset_closure ⟨hz, hi⟩)))
    (by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hzU hzV
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzV
      have h1 : u z = a i₀ z := (hA i₀ ⟨hz, hzU⟩).2
      have h2 : u z = a i z := (hA i ⟨hz, hzi⟩).2
      exact hi ((hcmp i i₀).eqOn hz (h2.symm.trans h1)))
  have hRU : R ⊆ U := by
    rcases hsplit with h | h
    · exact h
    · exfalso
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (h hx₀)
      exact hi ((hcmp i i₀).eqOn hx₀ ((hA i ⟨hx₀, hzi⟩).2.symm.trans hi₀))
  exact ⟨i₀, fun z hz ↦ (hA i₀ ⟨hz, hRU hz⟩).2⟩

end Select

/-! ### One level with open or closed fibre ends -/

section LevelOC

variable {k : ℕ}

/-- The open simplices of a complex `L` meeting a set `Y` lie in `Y`: `Y` is a union of open
simplices of `L`. -/
def IsOpenCells (L : Geometry.SimplicialComplex ℝ (Fin k → ℝ)) (Y : Set (Fin k → ℝ)) : Prop :=
  ∀ v ∈ Y, ∀ s ∈ L.faces, v ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) →
    intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin k → ℝ))) ⊆ Y

lemma IsOpenCells.mem_iff {L : Geometry.SimplicialComplex ℝ (Fin k → ℝ)} {Y : Set (Fin k → ℝ)}
    (hY : IsOpenCells L Y) {v w : Fin k → ℝ} (hv : v ∈ L.space) (hvw : SamePat L v w) :
    v ∈ Y ↔ w ∈ Y := by
  obtain ⟨s, ⟨hs, hvs⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior hv
  have hws := mem_intrinsicInterior_of_forall hs hvs hvw
  have hwv := mem_intrinsicInterior_of_forall hs hws fun s hs ↦ (hvw s hs).symm
  constructor
  · exact fun h ↦ hY v h s hs hvs hws
  · intro h
    exact hY w h s hs hws hvs

lemma continuous_init : Continuous fun v : Fin (k + 1) → ℝ ↦ Fin.init v :=
  continuous_pi fun _ ↦ continuous_apply _

/-- **One level with open or closed fibre ends.** Let `Y ⊆ ℝᵏ⁺¹` be a union of open simplices of a
finite complex `L` with `|L|` its closure, `X ⊆ ℝᵏ` its projection, and let the fibres of `Y` over
`X` lie between two functions `lo ≤ hi`, continuous on `X`, whose graphs lie in the closure of `Y`.
Then there are a finite complex `K'` with `|K'|` the closure of `X`, of which `X` is a union of open
simplices, and finitely many sections `σ 0 ≤ ⋯ ≤ σ N`, piecewise linear on `X`, with `σ 0 = lo` and
`σ N = hi`, such that over points of `X` in the same closed simplices of `K'`
* the sections are in the same order, and
* points of the closure of `Y` in the same position relative to the sections lie in the same closed
  simplices of `L`.

This is `exists_level` without compactness: `lo` and `hi` are continuous on `X` only, and agree with
one of the zeros of the inequalities of `L` on each open simplex of `K'` in `X`
(`exists_eqOn_of_select_intrinsicInterior`).  That `X` is a union of open simplices of `K'` comes
from the order of the zeros, which is the same over points of one open simplex
(`exists_forall_lt_iff`). -/
theorem exists_levelOC {L : Geometry.SimplicialComplex ℝ (Fin (k + 1) → ℝ)} (hL : L.faces.Finite)
    {Y : Set (Fin (k + 1) → ℝ)} (hLY : L.space = closure Y) (hYL : IsOpenCells L Y)
    {X : Set (Fin k → ℝ)} (hXY : ∀ x, x ∈ X ↔ ∃ t, (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Y)
    {lo hi : (Fin k → ℝ) → ℝ} (hlo : ContinuousOn lo X) (hhi : ContinuousOn hi X)
    (hbd : ∀ v ∈ Y, lo (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ hi (Fin.init v))
    (hloY : ∀ x ∈ X, (Fin.snoc x (lo x) : Fin (k + 1) → ℝ) ∈ closure Y)
    (hhiY : ∀ x ∈ X, (Fin.snoc x (hi x) : Fin (k + 1) → ℝ) ∈ closure Y) :
    ∃ (K' : Geometry.SimplicialComplex ℝ (Fin k → ℝ)) (N : ℕ) (σ : ℕ → (Fin k → ℝ) → ℝ),
      K'.faces.Finite ∧ K'.space = closure X ∧ IsOpenCells K' X ∧
      (∀ j ≤ N, TauCeti.IsPLOn (σ j) X) ∧
      (∀ j < N, ∀ x ∈ X, σ j x ≤ σ (j + 1) x) ∧
      (∀ x ∈ X, σ 0 x = lo x ∧ σ N x = hi x) ∧
      (∀ x ∈ X, ∀ y, SamePat K' x y →
        ∀ i ≤ N, ∀ j ≤ N, (σ i x ≤ σ j x ↔ σ i y ≤ σ j y)) ∧
      (∀ x ∈ X, ∀ y, SamePat K' x y → ∀ t t', Fin.snoc x t ∈ closure Y →
        Fin.snoc y t' ∈ closure Y → cnt (fun j ↦ σ j x) N t = cnt (fun j ↦ σ j y) N t' →
        SamePat L (Fin.snoc x t) (Fin.snoc y t')) := by
  classical
  have hle : ∀ x ∈ X, lo x ≤ hi x := fun x hx ↦ by
    obtain ⟨t, ht⟩ := (hXY x).1 hx
    have := hbd _ ht
    simp only [Fin.init_snoc, Fin.snoc_last] at this
    exact this.1.trans this.2
  have hYX : ∀ v ∈ Y, Fin.init v ∈ X := fun v hv ↦
    (hXY _).2 ⟨v (Fin.last k), by rwa [Fin.snoc_init_self]⟩
  -- the fibres of the closure over `X` lie between `lo` and `hi`
  have hbdc : ∀ v ∈ closure Y, Fin.init v ∈ X →
      lo (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ hi (Fin.init v) := by
    intro v hv hx
    have hlo' : ContinuousWithinAt (fun w : Fin (k + 1) → ℝ ↦ lo (Fin.init w)) Y v :=
      (hlo _ hx).comp continuous_init.continuousWithinAt fun w hw ↦ hYX w hw
    have hhi' : ContinuousWithinAt (fun w : Fin (k + 1) → ℝ ↦ hi (Fin.init w)) Y v :=
      (hhi _ hx).comp continuous_init.continuousWithinAt fun w hw ↦ hYX w hw
    have hl : ContinuousWithinAt (fun w : Fin (k + 1) → ℝ ↦ w (Fin.last k)) Y v :=
      (continuous_apply _).continuousWithinAt
    exact ⟨hlo'.closure_le hv hl fun w hw ↦ (hbd w hw).1,
      hl.closure_le hv hhi' fun w hw ↦ (hbd w hw).2⟩
  -- the affine inequalities cutting out the closed simplices of `L`
  choose nn gg hgg using fun s : L.faces ↦
    TauCeti.isConvexPolyhedron_iff.1 (L.indep s.2).isConvexPolyhedron_convexHull
  have : Finite L.faces := hL.to_subtype
  let G : (Σ s : L.faces, Fin (nn s)) → (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ := fun i ↦ gg i.1 i.2
  have hG : ∀ (s : L.faces) (v : Fin (k + 1) → ℝ),
      v ∈ convexHull ℝ (s.1 : Set (Fin (k + 1) → ℝ)) ↔ ∀ m, G ⟨s, m⟩ v ≤ 0 := fun s v ↦ by
    rw [hgg s]; rfl
  -- the projection of `|L|`, subdivided along the vertical inequalities and the differences of the
  -- zeros
  obtain ⟨K₀, hK₀, hK₀s⟩ := exists_space_eq_image hL (initL k)
  have hK₀X : K₀.space = closure X := by
    rw [hK₀s, hLY]
    have hY : initL k '' Y ⊆ X := by
      rintro _ ⟨v, hv, rfl⟩; exact hYX v hv
    apply Set.Subset.antisymm
    · exact (image_closure_subset_closure_image (initL k).continuous_of_finiteDimensional).trans
        (closure_mono hY)
    · have hc : IsCompact (closure Y) :=
        hLY ▸ Geometry.SimplicialComplex.isCompact_space_of_finite hL
      refine closure_minimal (fun x hx ↦ ?_)
        (hc.image (initL k).continuous_of_finiteDimensional).isClosed
      obtain ⟨t, ht⟩ := (hXY x).1 hx
      exact ⟨_, subset_closure ht, by simp [initL_apply]⟩
  obtain ⟨K₁, hK₁K, hK₁f, hsign⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_forall_nonneg_or_forall_nonpos hK₀
      (Sum.elim (fun i ↦ base (G i)) (fun p ↦ root (G p.1) - root (G p.2)) :
        (Σ s : L.faces, Fin (nn s)) ⊕ ((Σ s : L.faces, Fin (nn s)) × (Σ s : L.faces, Fin (nn s))) →
          (Fin k → ℝ) →ᴬ[ℝ] ℝ)
  have hK₁X : K₁.space = closure X := hK₁K.space_eq.trans hK₀X
  have hcmp : ∀ Δ ∈ K₁.faces, ∀ i j,
      Cmp (convexHull ℝ (Δ : Set (Fin k → ℝ))) (root (G i)) (root (G j)) := by
    intro Δ hΔ i j
    rcases hsign Δ hΔ (Sum.inr (i, j)) with h | h
    · exact Or.inr fun z hz ↦ by
        have := h z hz
        simp only [Sum.elim_inr, ContinuousAffineMap.coe_sub, Pi.sub_apply] at this
        linarith
    · exact Or.inl fun z hz ↦ by
        have := h z hz
        simp only [Sum.elim_inr, ContinuousAffineMap.coe_sub, Pi.sub_apply] at this
        linarith
  have hcmp0 : ∀ Δ ∈ K₁.faces, ∀ i,
      Cmp (convexHull ℝ (Δ : Set (Fin k → ℝ))) (base (G i)) (0 : (Fin k → ℝ) →ᴬ[ℝ] ℝ) := by
    intro Δ hΔ i
    rcases hsign Δ hΔ (Sum.inl i) with h | h
    · exact Or.inr fun z hz ↦ by simpa using h z hz
    · exact Or.inl fun z hz ↦ by simpa using h z hz
  -- over one open simplex, points in the same position relative to the zeros lie in the same
  -- closed simplices of `L`
  have hraw : ∀ Δ ∈ K₁.faces, ∀ x y, x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) →
      y ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) → ∀ t t',
      (∀ i, (root (G i) x < t ↔ root (G i) y < t') ∧ (root (G i) x ≤ t ↔ root (G i) y ≤ t')) →
      SamePat L (Fin.snoc x t) (Fin.snoc y t') := by
    intro Δ hΔ x y hx hy t t' h s hs
    rw [hG ⟨s, hs⟩, hG ⟨s, hs⟩]
    refine forall_congr' fun mm ↦ ?_
    set i : Σ s : L.faces, Fin (nn s) := ⟨⟨s, hs⟩, mm⟩
    rcases lt_trichotomy (slope (G i)) 0 with hneg | hzero | hpos
    · rw [apply_snoc_le_zero_iff_of_neg _ hneg, apply_snoc_le_zero_iff_of_neg _ hneg]
      exact (h i).2
    · simp only [apply_snoc, hzero, zero_mul, add_zero]
      exact (hcmp0 Δ hΔ i).le_iff hx hy
    · rw [apply_snoc_le_zero_iff_of_pos _ hpos, apply_snoc_le_zero_iff_of_pos _ hpos, ← not_lt,
        ← not_lt, (h i).1]
  -- `X` is a union of open simplices of `K₁`
  have hXc : IsOpenCells K₁ X := by
    intro x hx Δ hΔ hxΔ y hyΔ
    obtain ⟨t, ht⟩ := (hXY x).1 hx
    obtain ⟨t', ht'⟩ := exists_forall_lt_iff (f := fun i ↦ root (G i) x)
      (g := fun i ↦ root (G i) y) (fun a b ↦ (hcmp Δ hΔ a b).le_iff hxΔ hyΔ) t
    have hpat := hraw Δ hΔ x y hxΔ hyΔ t t' ht'
    have hvL : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ L.space := hLY ▸ subset_closure ht
    exact (hXY y).2 ⟨t', (hYL.mem_iff hvL hpat).1 ht⟩
  have carrier : ∀ x ∈ X, ∃ Δ ∈ K₁.faces,
      x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) := fun x hx ↦ by
    obtain ⟨Δ, ⟨hΔ, hxΔ⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior (hK₁X ▸ subset_closure hx)
    exact ⟨Δ, hΔ, hxΔ⟩
  -- the bounds are among the zeros
  have hsel : ∀ (d : ℝ) (b : (Fin k → ℝ) → ℝ), (d = -1 ∧ b = lo) ∨ (d = 1 ∧ b = hi) →
      ∀ x ∈ X, ∃ i, b x = root (G i) x := by
    intro d b hdb x hx
    have hv : (Fin.snoc x (b x) : Fin (k + 1) → ℝ) ∈ L.space := by
      rw [hLY]
      rcases hdb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hloY x hx
      · exact hhiY x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hv
    obtain ⟨m, hm0, hmc⟩ := exists_tight (fun m ↦ G ⟨⟨s, hs⟩, m⟩) (d := d)
      ((hG ⟨s, hs⟩ _).1 hxs) (fun ε hε ↦ by
        by_contra hno
        push Not at hno
        have hin := (hLY ▸ Geometry.SimplicialComplex.mem_space_iff.2
          ⟨s, hs, (hG ⟨s, hs⟩ _).2 hno⟩ : _ ∈ closure Y)
        have hb := hbdc _ hin (by simpa only [Fin.init_snoc] using hx)
        simp only [Fin.init_snoc, Fin.snoc_last] at hb
        rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [hb.1]
        · linarith [hb.2])
    exact ⟨⟨⟨s, hs⟩, m⟩, eq_root_of_apply_snoc _ (fun h ↦ by simp [h] at hmc) hm0⟩
  have hbΔ : ∀ (d : ℝ) (b : (Fin k → ℝ) → ℝ), (d = -1 ∧ b = lo) ∨ (d = 1 ∧ b = hi) →
      ∀ Δ ∈ K₁.faces, intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X →
      ∃ p, EqOn b (root (G p)) (intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ)))) := by
    intro d b hdb Δ hΔ hΔX
    have hbc : ContinuousOn b X := by
      rcases hdb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hlo
      · exact hhi
    exact exists_eqOn_of_select_intrinsicInterior (K₁.nonempty_of_mem_faces hΔ) (hcmp Δ hΔ)
      (hbc.mono hΔX) fun z hz ↦ hsel d b hdb z (hΔX hz)
  have hloΔ := hbΔ (-1) lo (Or.inl ⟨rfl, rfl⟩)
  have hhiΔ := hbΔ 1 hi (Or.inr ⟨rfl, rfl⟩)
  -- the family: `lo`, the clamped zeros, `hi`
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ s : L.faces, Fin (nn s))
  let fam : ℕ → (Fin k → ℝ) → ℝ := fun l x ↦
    if l = 0 then lo x else
      if h : l - 1 < m then max (lo x) (min (hi x) (root (G (e.symm ⟨l - 1, h⟩)) x)) else hi x
  have fam0 : ∀ x, fam 0 x = lo x := fun x ↦ by simp [fam]
  have famN : ∀ x, fam (m + 1) x = hi x := fun x ↦ by simp [fam]
  have famb : ∀ i x, fam ((e i : ℕ) + 1) x = max (lo x) (min (hi x) (root (G i) x)) := by
    intro i x
    simp only [fam, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, (e i).isLt, ↓reduceDIte,
      Fin.eta, Equiv.symm_apply_apply]
  have fam_ge : ∀ x ∈ X, ∀ l, lo x ≤ fam l x := by
    intro x hx l
    simp only [fam]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · exact hle x hx
  have fam_le : ∀ x ∈ X, ∀ l, fam l x ≤ hi x := by
    intro x hx l
    simp only [fam]
    split_ifs
    · exact hle x hx
    · exact max_min_le (hle x hx)
    · exact le_rfl
  have famC : ∀ l, ContinuousOn (fam l) X := by
    intro l
    by_cases hl0 : l = 0
    · have : fam l = lo := funext fun x ↦ by simp only [fam, hl0, ↓reduceIte]
      rw [this]; exact hlo
    by_cases hl : l - 1 < m
    · have : fam l = fun x ↦ max (lo x) (min (hi x) (root (G (e.symm ⟨l - 1, hl⟩)) x)) :=
        funext fun x ↦ by simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte]
      rw [this]
      exact hlo.sup (hhi.inf (root (G _)).continuous.continuousOn)
    · have : fam l = hi := funext fun x ↦ by simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte]
      rw [this]; exact hhi
  have famΔ : ∀ Δ ∈ K₁.faces, intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X →
      ∀ l, ∃ i, EqOn (fam l) (root (G i)) (intrinsicInterior ℝ (convexHull ℝ (Δ : Set _))) := by
    intro Δ hΔ hΔX l
    obtain ⟨p, hp⟩ := hloΔ Δ hΔ hΔX
    obtain ⟨q, hq⟩ := hhiΔ Δ hΔ hΔX
    by_cases hl0 : l = 0
    · exact ⟨p, fun z hz ↦ by simp only [fam, hl0, ↓reduceIte]; exact hp hz⟩
    by_cases hl : l - 1 < m
    · set i := e.symm ⟨l - 1, hl⟩
      have hfam : EqOn (fam l) (fun z ↦ max (root (G p) z) (min (root (G q) z) (root (G i) z)))
          (intrinsicInterior ℝ (convexHull ℝ (Δ : Set _))) := fun z hz ↦ by
        simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte, hp hz, hq hz, i]
      have hmax : ∀ r, EqOn (fun z ↦ min (root (G q) z) (root (G i) z)) (root (G r))
          (convexHull ℝ (Δ : Set (Fin k → ℝ))) → ∃ i', EqOn (fam l) (root (G i'))
            (intrinsicInterior ℝ (convexHull ℝ (Δ : Set _))) := by
        intro r hr
        rcases (hcmp Δ hΔ p r).eqOn_max_or with h | h
        · refine ⟨p, fun z hz ↦ ?_⟩
          have hzC := intrinsicInterior_subset hz
          have h1 := hfam hz; have h2 := h hzC; have h3 := hr hzC
          simp only at h1 h2 h3
          rw [h1, h3, h2]
        · refine ⟨r, fun z hz ↦ ?_⟩
          have hzC := intrinsicInterior_subset hz
          have h1 := hfam hz; have h2 := h hzC; have h3 := hr hzC
          simp only at h1 h2 h3
          rw [h1, h3, h2]
      rcases (hcmp Δ hΔ q i).eqOn_min_or with h | h
      · exact hmax q h
      · exact hmax i h
    · exact ⟨q, fun z hz ↦ by simp only [fam, hl0, hl, ↓reduceIte, ↓reduceDIte]; exact hq hz⟩
  -- on the open simplices the family is in a fixed order
  have famPat : ∀ Δ ∈ K₁.faces, intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X →
      ∀ x y, x ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) →
      y ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set _)) →
      ∀ l l', (fam l x ≤ fam l' x ↔ fam l y ≤ fam l' y) := by
    intro Δ hΔ hΔX x y hx hy l l'
    obtain ⟨u, hu⟩ := famΔ Δ hΔ hΔX l
    obtain ⟨u', hu'⟩ := famΔ Δ hΔ hΔX l'
    rw [hu hx, hu' hx, hu hy, hu' hy]
    exact (hcmp Δ hΔ u u').le_iff hx hy
  refine ⟨K₁, m + 1, fun j x ↦ ost (fun l ↦ fam l x) (m + 1) j, hK₁f, hK₁X, hXc,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- piecewise linear
    intro j hj
    have hσc : ContinuousOn (fun x ↦ ost (fun l ↦ fam l x) (m + 1) j) X :=
      continuousOn_ost hj fun l _ ↦ famC l
    have haff : ∀ Δ : {Δ // Δ ∈ K₁.faces ∧
        intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X},
        ∃ A : (Fin k → ℝ) →ᴬ[ℝ] ℝ, EqOn (fun x ↦ ost (fun l ↦ fam l x) (m + 1) j) A
          (X ∩ convexHull ℝ (Δ.1 : Set (Fin k → ℝ))) := by
      rintro ⟨Δ, hΔ, hΔX⟩
      obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
        ((K₁.nonempty_of_mem_faces hΔ).to_set.mono (subset_convexHull ℝ _))
      obtain ⟨i, hi, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x₀) hj
      obtain ⟨r, hr⟩ := famΔ Δ hΔ hΔX i
      have hri : EqOn (fun x ↦ ost (fun l ↦ fam l x) (m + 1) j) (root (G r))
          (intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ)))) := by
        intro z hz
        have himp : ∀ l ≤ m + 1, ∀ l' ≤ m + 1, fam l x₀ ≤ fam l' x₀ → fam l z ≤ fam l' z := by
          intro l _ l' _ h
          obtain ⟨u, hu⟩ := famΔ Δ hΔ hΔX l
          obtain ⟨u', hu'⟩ := famΔ Δ hΔ hΔX l'
          rw [hu hz, hu' hz]
          rw [hu hx₀, hu' hx₀] at h
          exact (hcmp Δ hΔ u u').le_of_le hx₀ h (intrinsicInterior_subset hz)
        show ost (fun l ↦ fam l z) (m + 1) j = root (G r) z
        rw [ost_eq_of_imp (g := fun l ↦ fam l z) himp hi hj hfi, hr hz]
      refine ⟨root (G r), fun z hz ↦ ?_⟩
      have hzc : z ∈ closure (intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ)))) :=
        convexHull_subset_closure_intrinsicInterior (K₁.nonempty_of_mem_faces hΔ) hz.2
      have h1 : ContinuousWithinAt (fun x ↦ ost (fun l ↦ fam l x) (m + 1) j)
          (intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ)))) z :=
        (hσc z hz.1).mono hΔX
      have h2 : ContinuousWithinAt (root (G r))
          (intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ)))) z :=
        (root (G r)).continuous.continuousWithinAt
      exact le_antisymm (h1.closure_le hzc h2 fun w hw ↦ (hri hw).le)
        (h2.closure_le hzc h1 fun w hw ↦ (hri hw).ge)
    choose A hA using haff
    have : Finite {Δ // Δ ∈ K₁.faces ∧
        intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X} :=
      Set.Finite.to_subtype (hK₁f.subset (t := {Δ : Finset (Fin k → ℝ) | Δ ∈ K₁.faces ∧
        intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X}) fun _ h ↦ h.1)
    refine (TauCeti.isPiecewiseAffineOn_of_finite
      (C := fun Δ : {Δ // Δ ∈ K₁.faces ∧
        intrinsicInterior ℝ (convexHull ℝ (Δ : Set (Fin k → ℝ))) ⊆ X} ↦
          convexHull ℝ (Δ.1 : Set (Fin k → ℝ))) (A := A)
      (fun Δ ↦ (K₁.indep Δ.2.1).isConvexPolyhedron_convexHull) (fun x hx ↦ ?_)
      (fun Δ ↦ hA Δ)).isPLOn
    obtain ⟨Δ, hΔ, hxΔ⟩ := carrier x hx
    exact mem_iUnion.2 ⟨⟨Δ, hΔ, hXc x hx Δ hΔ hxΔ⟩, intrinsicInterior_subset hxΔ⟩
  · -- monotone
    intro j hj x _
    exact ost_mono hj
  · -- the ends
    intro x hx
    constructor
    · obtain ⟨i, -, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x) (N := m + 1) (Nat.zero_le _)
      show ost (fun l ↦ fam l x) (m + 1) 0 = lo x
      refine le_antisymm ((ost_le_iff (Nat.zero_le _)).2 ?_) (by rw [hfi]; exact fam_ge x hx i)
      exact card_pos.2 ⟨0, mem_filter_range.2 ⟨Nat.zero_le _, (fam0 x).le⟩⟩
    · obtain ⟨i, -, hfi, -⟩ := ost_spec (f := fun l ↦ fam l x) (N := m + 1) le_rfl
      show ost (fun l ↦ fam l x) (m + 1) (m + 1) = hi x
      refine le_antisymm (by rw [hfi]; exact fam_le x hx i) (not_lt.1 fun h ↦ ?_)
      rw [ost_lt_iff le_rfl] at h
      have : clt (fun l ↦ fam l x) (m + 1) (hi x) ≤ m + 1 := by
        unfold clt
        calc _ ≤ ((range (m + 1 + 1)).erase (m + 1)).card := card_le_card fun l hl ↦ by
                rw [mem_filter_range] at hl
                refine mem_erase.2 ⟨fun h' ↦ ?_, Finset.mem_range.2 (Nat.lt_succ_of_le hl.1)⟩
                subst h'
                exact lt_irrefl _ (famN x ▸ hl.2)
          _ = m + 1 := by rw [card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_self _)),
                card_range]; rfl
      omega
  · -- the order of the sections over points in the same open simplex
    intro x hx y hxy i hi j hj
    obtain ⟨Δ, hΔ, hxΔ⟩ := carrier x hx
    have hyΔ := mem_intrinsicInterior_of_forall hΔ hxΔ hxy
    exact ost_le_ost_iff (fun l _ l' _ ↦ famPat Δ hΔ (hXc x hx Δ hΔ hxΔ) x y hxΔ hyΔ l l') hi hj
  · -- the simplices of `L` over points in the same open simplex
    intro x hx y hxy t t' hxt hyt hc
    obtain ⟨Δ, hΔ, hxΔ⟩ := carrier x hx
    have hyΔ := mem_intrinsicInterior_of_forall hΔ hxΔ hxy
    have hΔX := hXc x hx Δ hΔ hxΔ
    have hxt' := hbdc _ hxt (by simpa only [Fin.init_snoc] using hx)
    have hyt' := hbdc _ hyt (by simpa only [Fin.init_snoc] using hΔX hyΔ)
    simp only [Fin.init_snoc, Fin.snoc_last] at hxt' hyt'
    have hcf : cnt (fun l ↦ fam l x) (m + 1) t = cnt (fun l ↦ fam l y) (m + 1) t' :=
      (cnt_ost (f := fun l ↦ fam l x) t).symm.trans (hc.trans (cnt_ost t'))
    rw [cnt_eq, cnt_eq, Prod.mk.injEq] at hcf
    have hpat : ∀ a ≤ m + 1, ∀ b ≤ m + 1, (fam a x ≤ fam b x ↔ fam a y ≤ fam b y) :=
      fun a _ b _ ↦ famPat Δ hΔ hΔX x y hxΔ hyΔ a b
    have hlt := filter_eq_of_card (f := fun l ↦ fam l x) (g := fun l ↦ fam l y)
      (p := (· < t)) (q := (· < t')) (fun _ _ h h' ↦ h.trans_lt h') (fun _ _ h h' ↦ h.trans_lt h')
      hpat hcf.1
    have hle' := filter_eq_of_card (f := fun l ↦ fam l x) (g := fun l ↦ fam l y)
      (p := (· ≤ t)) (q := (· ≤ t')) (fun _ _ h h' ↦ h.trans h') (fun _ _ h h' ↦ h.trans h')
      hpat hcf.2
    obtain ⟨p, hp⟩ := hloΔ Δ hΔ hΔX
    obtain ⟨q, hq⟩ := hhiΔ Δ hΔ hΔX
    refine hraw Δ hΔ x y hxΔ hyΔ t t' fun i ↦ ?_
    have hlo' : root (G i) x < lo x ↔ root (G i) y < lo y := by
      rw [hp hxΔ, hp hyΔ]; exact (hcmp Δ hΔ i p).lt_iff hxΔ hyΔ
    have hhi' : hi x < root (G i) x ↔ hi y < root (G i) y := by
      rw [hq hxΔ, hq hyΔ]; exact (hcmp Δ hΔ q i).lt_iff hxΔ hyΔ
    by_cases h1 : root (G i) x < lo x
    · have h1' := hlo'.1 h1
      exact ⟨iff_of_true (h1.trans_le hxt'.1) (h1'.trans_le hyt'.1),
        iff_of_true (h1.le.trans hxt'.1) (h1'.le.trans hyt'.1)⟩
    by_cases h2 : hi x < root (G i) x
    · have h2' := hhi'.1 h2
      exact ⟨iff_of_false (fun h ↦ by linarith [hxt'.2]) (fun h ↦ by linarith [hyt'.2]),
        iff_of_false (fun h ↦ by linarith [hxt'.2]) (fun h ↦ by linarith [hyt'.2])⟩
    have h1' : ¬ root (G i) y < lo y := fun h ↦ h1 (hlo'.2 h)
    have h2' : ¬ hi y < root (G i) y := fun h ↦ h2 (hhi'.2 h)
    have ex : fam ((e i : ℕ) + 1) x = root (G i) x := by
      rw [famb, min_eq_right (not_lt.1 h2), max_eq_right (not_lt.1 h1)]
    have ey : fam ((e i : ℕ) + 1) y = root (G i) y := by
      rw [famb, min_eq_right (not_lt.1 h2'), max_eq_right (not_lt.1 h1')]
    have hb1 := hlt _ (show (e i : ℕ) + 1 ≤ m + 1 by omega)
    have hb2 := hle' _ (show (e i : ℕ) + 1 ≤ m + 1 by omega)
    simp only [ex, ey] at hb1 hb2
    exact ⟨hb1, hb2⟩

end LevelOC

/-! ### Section towers with open or closed fibre ends -/

section TowerOC

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ}

/-- **Supports with open or closed fibre ends**: `Z 0` is the point, `Z k` is the projection of
`Z (k + 1)`, whose fibres over `Z k` lie between two functions `lo k ≤ hi k` continuous on `Z k`,
contain the region strictly between them, and have the graphs of `lo k` and `hi k` in their
closure.  The ends of the fibres may be open or closed. -/
structure IsCylOC (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    Prop where
  zero : ∀ x, x ∈ Z ⟨0, Nat.zero_lt_succ n⟩
  proj : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ ↔
    ∃ t, (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩
  bd : ∀ k (hk : k < n) (v : Fin (k + 1) → ℝ), v ∈ Z ⟨k + 1, by omega⟩ →
    lo k (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ hi k (Fin.init v)
  mid : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ → ∀ t, lo k x < t → t < hi k x →
    (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩
  loMem : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ →
    (Fin.snoc x (lo k x) : Fin (k + 1) → ℝ) ∈ closure (Z ⟨k + 1, by omega⟩)
  hiMem : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ →
    (Fin.snoc x (hi k x) : Fin (k + 1) → ℝ) ∈ closure (Z ⟨k + 1, by omega⟩)
  contLo : ∀ k (hk : k < n), ContinuousOn (lo k) (Z ⟨k, by omega⟩)
  contHi : ∀ k (hk : k < n), ContinuousOn (hi k) (Z ⟨k, by omega⟩)

lemma St_eq_mk {k : ℕ} (hk : k < n + 1) : St Z k = Z ⟨k, hk⟩ := Set.ext fun _ ↦ mem_St hk

namespace IsCylOC

variable (hZ : IsCylOC Z lo hi)
include hZ

lemma mem_St_iff {k : ℕ} (hk : k < n) (x : Fin k → ℝ) :
    x ∈ St Z k ↔ ∃ t, (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ St Z (k + 1) := by
  rw [mem_St (by omega), hZ.proj k hk x]
  exact exists_congr fun t ↦ (mem_St (by omega)).symm

lemma init_mem {k : ℕ} (hk : k < n) {v : Fin (k + 1) → ℝ} (hv : v ∈ St Z (k + 1)) :
    Fin.init v ∈ St Z k :=
  (hZ.mem_St_iff hk _).2 ⟨v (Fin.last k), by rwa [Fin.snoc_init_self]⟩

lemma bd' {k : ℕ} (hk : k < n) {v : Fin (k + 1) → ℝ} (hv : v ∈ St Z (k + 1)) :
    lo k (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ hi k (Fin.init v) :=
  hZ.bd k hk v ((mem_St (by omega)).1 hv)

lemma mid' {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ St Z k) {t : ℝ} (h1 : lo k x < t)
    (h2 : t < hi k x) : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ St Z (k + 1) :=
  (mem_St (by omega)).2 (hZ.mid k hk x ((mem_St (by omega)).1 hx) t h1 h2)

lemma loMem' {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ St Z k) :
    (Fin.snoc x (lo k x) : Fin (k + 1) → ℝ) ∈ closure (St Z (k + 1)) := by
  rw [St_eq_mk (show k + 1 < n + 1 by omega)]
  exact hZ.loMem k hk x ((mem_St (by omega)).1 hx)

lemma hiMem' {k : ℕ} (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ St Z k) :
    (Fin.snoc x (hi k x) : Fin (k + 1) → ℝ) ∈ closure (St Z (k + 1)) := by
  rw [St_eq_mk (show k + 1 < n + 1 by omega)]
  exact hZ.hiMem k hk x ((mem_St (by omega)).1 hx)

lemma contLo' {k : ℕ} (hk : k < n) : ContinuousOn (lo k) (St Z k) := by
  rw [St_eq_mk (show k < n + 1 by omega)]
  exact hZ.contLo k hk

lemma contHi' {k : ℕ} (hk : k < n) : ContinuousOn (hi k) (St Z k) := by
  rw [St_eq_mk (show k < n + 1 by omega)]
  exact hZ.contHi k hk

end IsCylOC

/-- The properties of the sections at the level `j`, with open or closed fibre ends. -/
def LevOC (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (lo hi : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ) (M : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ i ≤ M j, TauCeti.IsPLOn (σ j i) (St Z j)) ∧
  (∀ i < M j, ∀ x ∈ St Z j, σ j i x ≤ σ j (i + 1) x) ∧
  (∀ x ∈ St Z j, σ j 0 x = lo j x ∧ σ j (M j) x = hi j x) ∧
  (∃ K : Geometry.SimplicialComplex ℝ (Fin j → ℝ), K.faces.Finite ∧
    K.space = closure (St Z j) ∧ IsOpenCells K (St Z j)) ∧
  (∀ x ∈ St Z j, ∀ y ∈ St Z j, pc σ M j x = pc σ M j y →
    ∀ i ≤ M j, ∀ i' ≤ M j, (σ j i x ≤ σ j i' x ↔ σ j i y ≤ σ j i' y)) ∧
  (∀ x ∈ St Z j, ∀ y ∈ St Z j, pc σ M j x = pc σ M j y →
    ((Fin.snoc x (σ j 0 x) : Fin (j + 1) → ℝ) ∈ St Z (j + 1) ↔
      (Fin.snoc y (σ j 0 y) : Fin (j + 1) → ℝ) ∈ St Z (j + 1)) ∧
    ((Fin.snoc x (σ j (M j) x) : Fin (j + 1) → ℝ) ∈ St Z (j + 1) ↔
      (Fin.snoc y (σ j (M j) y) : Fin (j + 1) → ℝ) ∈ St Z (j + 1)))

lemma LevOC.congr {σ σ' : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ} {M M' : ℕ → ℕ} {j : ℕ}
    (h : ∀ i ≤ j, M i = M' i ∧ σ i = σ' i) (hL : LevOC Z lo hi σ M j) :
    LevOC Z lo hi σ' M' j := by
  have hpc := pc_congr (σ := σ) (σ' := σ') (M := M) (M' := M') j fun i hi ↦ h i hi.le
  obtain ⟨hM, hs⟩ := h j le_rfl
  rw [LevOC, ← hM, ← hs, ← hpc]
  exact hL

/-- The tower with open or closed fibre ends up to the level `k`, refining a given triangulation
of the closure of `Z k` of which `Z k` is a union of open simplices. -/
lemma exists_towerOC_aux (hZ : IsCylOC Z lo hi) : ∀ k ≤ n,
    ∀ L : Geometry.SimplicialComplex ℝ (Fin k → ℝ), L.faces.Finite →
      L.space = closure (St Z k) → IsOpenCells L (St Z k) →
      ∃ (M : ℕ → ℕ) (σ : (j : ℕ) → ℕ → (Fin j → ℝ) → ℝ), (∀ j < k, LevOC Z lo hi σ M j) ∧
        ∀ x ∈ St Z k, ∀ y ∈ St Z k, pc σ M k x = pc σ M k y → SamePat L x y
  | 0, _, L, _, _, _ => ⟨fun _ ↦ 0, fun _ _ _ ↦ 0, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun x _ y _ _ ↦ by
        have : x = y := funext fun i ↦ Fin.elim0 i
        subst this
        exact fun _ _ ↦ Iff.rfl⟩
  | k + 1, hk, L, hL, hLs, hLc => by
    have hkn : k < n := by omega
    obtain ⟨K', N, τ, hK'f, hK's, hK'c, hpl, hmono, hends, hord, hcar⟩ :=
      exists_levelOC (Y := St Z (k + 1)) (X := St Z k) hL hLs hLc (hZ.mem_St_iff hkn)
        (hZ.contLo' hkn) (hZ.contHi' hkn) (fun v hv ↦ hZ.bd' hkn hv)
        (fun x hx ↦ hZ.loMem' hkn hx) (fun x hx ↦ hZ.hiMem' hkn hx)
    obtain ⟨M, σ, hlev, htop⟩ := exists_towerOC_aux hZ k (by omega) K' hK'f hK's hK'c
    have hpc : pc (Function.update σ k τ) (Function.update M k N) k = pc σ M k :=
      pc_congr k fun i hi ↦ ⟨Function.update_of_ne hi.ne _ _, Function.update_of_ne hi.ne _ _⟩
    refine ⟨Function.update M k N, Function.update σ k τ, fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (hlev j hj).congr fun i hi ↦
          ⟨(Function.update_of_ne (by omega) _ _).symm, (Function.update_of_ne (by omega) _ _).symm⟩
      · refine ⟨?_, ?_, ?_, ⟨K', hK'f, hK's, hK'c⟩, ?_, ?_⟩ <;>
          simp only [Function.update_self, hpc]
        · exact hpl
        · exact hmono
        · exact hends
        · intro x hx y hy hxy
          exact hord x hx y (htop x hx y hy hxy)
        · intro x hx y hy hxy
          have hpat := htop x hx y hy hxy
          have hflag : ∀ i ≤ N, (Fin.snoc x (τ i x) : Fin (j + 1) → ℝ) ∈ closure (St Z (j + 1)) →
              (Fin.snoc y (τ i y) : Fin (j + 1) → ℝ) ∈ closure (St Z (j + 1)) →
              ((Fin.snoc x (τ i x) : Fin (j + 1) → ℝ) ∈ St Z (j + 1) ↔
                (Fin.snoc y (τ i y) : Fin (j + 1) → ℝ) ∈ St Z (j + 1)) := by
            intro i hi h1 h2
            refine hLc.mem_iff (hLs ▸ h1) (hcar x hx y hpat _ _ h1 h2 (cnt_congr fun l hl ↦ ?_))
            refine ⟨?_, hord x hx y hpat l hl i hi⟩
            simpa only [not_le] using not_congr (hord x hx y hpat i hi l hl)
          refine ⟨hflag 0 (Nat.zero_le _) ?_ ?_, hflag N le_rfl ?_ ?_⟩
          · rw [(hends x hx).1]; exact hZ.loMem' hkn hx
          · rw [(hends y hy).1]; exact hZ.loMem' hkn hy
          · rw [(hends x hx).2]; exact hZ.hiMem' hkn hx
          · rw [(hends y hy).2]; exact hZ.hiMem' hkn hy
    · intro x hx y hy hxy
      rw [pc_succ, pc_succ, List.cons.injEq] at hxy
      rw [hpc, Function.update_self, Function.update_self] at hxy
      have hx' := hZ.init_mem hkn hx
      have hy' := hZ.init_mem hkn hy
      have h := hcar _ hx' _ (htop _ hx' _ hy' hxy.2) (x (Fin.last k)) (y (Fin.last k))
        (by rw [Fin.snoc_init_self]; exact subset_closure hx)
        (by rw [Fin.snoc_init_self]; exact subset_closure hy) hxy.1
      rwa [Fin.snoc_init_self, Fin.snoc_init_self] at h

/-- **A section tower with open or closed fibre ends refining a triangulation** (a building block
for DD arXiv:2112.14700, Cor 5.6, locally closed supports).  On supports `Z` with open or closed
fibre ends whose top stage is a union of open simplices of a finite complex `L` with polyhedron its
closure, there is a section tower with open or closed fibre ends whose sections are, over points of
the same position, in the same order, whose positions determine the end types of the fibres, and
whose positions determine the closed simplices of `L` containing a point of the top stage.  The
analogue of `exists_secTower` without compactness. -/
theorem exists_secTowerOC (hZ : IsCylOC Z lo hi) {L : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}
    (hL : L.faces.Finite) (hLZ : L.space = closure (Z (Fin.last n)))
    (hLc : IsOpenCells L (Z (Fin.last n))) :
    ∃ (M : ℕ → ℕ) (T : SecTowerOC n Z M),
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ M k x = pc T.σ M k y →
          ∀ i ≤ M k, ∀ j ≤ M k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)) ∧
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ M k x = pc T.σ M k y →
          (T.loC k x ↔ T.loC k y) ∧ (T.hiC k x ↔ T.hiC k y)) ∧
      ∀ z w : Fin n → ℝ, z ∈ Z (Fin.last n) → w ∈ Z (Fin.last n) → pc T.σ M n z = pc T.σ M n w →
        SamePat L z w := by
  have hn : St Z n = Z (Fin.last n) := St_eq (Fin.last n)
  obtain ⟨M, σ, hlev, htop⟩ := exists_towerOC_aux hZ n le_rfl L hL (by rw [hn]; exact hLZ)
    (by rw [hn]; exact hLc)
  let T : SecTowerOC n Z M :=
    { σ := σ
      loC := fun k x ↦ (Fin.snoc x (σ k 0 x) : Fin (k + 1) → ℝ) ∈ St Z (k + 1)
      hiC := fun k x ↦ (Fin.snoc x (σ k (M k) x) : Fin (k + 1) → ℝ) ∈ St Z (k + 1)
      zero := hZ.zero
      pl := fun k hk j hj ↦ by
        rw [← St_eq_mk (Z := Z) (show k < n + 1 by omega)]; exact (hlev k hk).1 j hj
      mono := fun k hk j hj x hx ↦
        (hlev k hk).2.1 j hj x ((St_eq_mk (show k < n + 1 by omega)).symm ▸ hx)
      supp := fun k hk v ↦ by
        rw [← St_eq_mk (Z := Z) (show k < n + 1 by omega),
          ← St_eq_mk (Z := Z) (show k + 1 < n + 1 by omega)]
        constructor
        · intro hv
          have hi := hZ.init_mem hk hv
          obtain ⟨e0, eM⟩ := (hlev k hk).2.2.1 _ hi
          obtain ⟨b1, b2⟩ := hZ.bd' hk hv
          refine ⟨hi, by rw [e0]; exact b1, by rw [eM]; exact b2, fun h ↦ ?_, fun h ↦ ?_⟩
          · show (Fin.snoc (Fin.init v) (σ k 0 (Fin.init v)) : Fin (k + 1) → ℝ) ∈ St Z (k + 1)
            rw [← h, Fin.snoc_init_self]; exact hv
          · show (Fin.snoc (Fin.init v) (σ k (M k) (Fin.init v)) : Fin (k + 1) → ℝ) ∈
              St Z (k + 1)
            rw [← h, Fin.snoc_init_self]; exact hv
        · rintro ⟨hi, h1, h2, h3, h4⟩
          obtain ⟨e0, eM⟩ := (hlev k hk).2.2.1 _ hi
          rcases h1.lt_or_eq with h1 | h1
          · rcases h2.lt_or_eq with h2 | h2
            · have := hZ.mid' hk hi (by rw [← e0]; exact h1) (by rw [← eM]; exact h2)
              rwa [Fin.snoc_init_self] at this
            · have : (Fin.snoc (Fin.init v) (σ k (M k) (Fin.init v)) : Fin (k + 1) → ℝ) ∈
                  St Z (k + 1) := h4 h2
              rwa [← h2, Fin.snoc_init_self] at this
          · have : (Fin.snoc (Fin.init v) (σ k 0 (Fin.init v)) : Fin (k + 1) → ℝ) ∈
                St Z (k + 1) := h3 h1.symm
            rwa [h1, Fin.snoc_init_self] at this
      cells := fun k ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 k.2 with hk | hk
        · obtain ⟨K, hK, hKs, hKc⟩ := (hlev k hk).2.2.2.1
          rw [St_eq] at hKs hKc
          exact ⟨K, hK, hKs, hKc⟩
        · obtain rfl : k = Fin.last n := Fin.ext hk
          exact ⟨L, hL, hLZ, hLc⟩ }
  refine ⟨M, T, fun k hk x hx y hy ↦ ?_, fun k hk x hx y hy ↦ ?_, fun z w hz hw ↦
    htop z (hn ▸ hz) w (hn ▸ hw)⟩
  · exact (hlev k hk).2.2.2.2.1 x ((St_eq_mk (show k < n + 1 by omega)).symm ▸ hx) y
      ((St_eq_mk (show k < n + 1 by omega)).symm ▸ hy)
  · exact (hlev k hk).2.2.2.2.2 x ((St_eq_mk (show k < n + 1 by omega)).symm ▸ hx) y
      ((St_eq_mk (show k < n + 1 by omega)).symm ▸ hy)

end TowerOC

/-! ### Supports of meshes with open or closed fibre ends -/

section MeshOC

variable {n : ℕ} {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Supports of meshes have open or closed fibre ends**: the fibres are intervals between their
infimum and supremum, which are continuous; no compactness is needed. -/
theorem isCylOC_of_mesh {M : NMesh n} (hM : M.IsBundleTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    IsCylOC Z (loZ Z) (hiZ Z) := by
  have hb := NMesh.fibBdd_of_mem hM hMZ
  have hne : ∀ k (hk : k < n) (x : Fin k → ℝ), x ∈ Z ⟨k, by omega⟩ →
      (NMesh.wfib Z k hk x).Nonempty := by
    intro k hk x hx
    obtain ⟨a, ha⟩ := (M.mem_iff_exists_snoc hk () x).1 ((hMZ ⟨k, by omega⟩ x).2 hx)
    exact ⟨a, (hMZ ⟨k + 1, by omega⟩ _).1 ha⟩
  have hoc : ∀ k (hk : k < n) (x : Fin k → ℝ), (NMesh.wfib Z k hk x).OrdConnected := by
    intro k hk x
    have hset : NMesh.wfib Z k hk x = M.flatFib k ((), x) := by
      ext a; exact (hMZ ⟨k + 1, by omega⟩ _).symm
    rw [hset]; exact M.ordConnected_flatFib k _
  have hlo : ∀ k (hk : k < n) x, loZ Z k x = sInf (NMesh.wfib Z k hk x) := fun k hk x ↦ by
    simp [loZ, hk]
  have hhi : ∀ k (hk : k < n) x, hiZ Z k x = sSup (NMesh.wfib Z k hk x) := fun k hk x ↦ by
    simp [hiZ, hk]
  refine ⟨fun x ↦ (hMZ _ x).1 (M.mem_zero _), fun k hk x ↦ ⟨fun hx ↦ ?_, ?_⟩,
    fun k hk v hv ↦ ?_, fun k hk x hx t h1 h2 ↦ ?_, fun k hk x hx ↦ ?_, fun k hk x hx ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hne k hk x hx
    exact ⟨a, ha⟩
  · rintro ⟨t, ht⟩
    have := NMesh.projClosed_of_mem hMZ k hk _ ht
    rwa [Fin.init_snoc] at this
  · have hi := NMesh.projClosed_of_mem hMZ k hk v hv
    have hl : v (Fin.last k) ∈ NMesh.wfib Z k hk (Fin.init v) := by
      show (Fin.snoc (Fin.init v) (v (Fin.last k)) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩
      rw [Fin.snoc_init_self]; exact hv
    obtain ⟨hbb, hba⟩ := (hb k hk).1 _ hi
    rw [hlo k hk, hhi k hk]
    exact ⟨csInf_le hbb hl, le_csSup hba hl⟩
  · rw [hlo k hk] at h1
    rw [hhi k hk] at h2
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt (hne k hk x hx) h1
    obtain ⟨b, hb', htb⟩ := exists_lt_of_lt_csSup (hne k hk x hx) h2
    exact (hoc k hk x).out ha hb' ⟨hat.le, htb.le⟩
  · rw [hlo k hk]
    obtain ⟨hbb, -⟩ := (hb k hk).1 x hx
    exact map_mem_closure (continuous_const.finSnoc continuous_id)
      (csInf_mem_closure (hne k hk x hx) hbb) fun a ha ↦ ha
  · rw [hhi k hk]
    obtain ⟨-, hba⟩ := (hb k hk).1 x hx
    exact map_mem_closure (continuous_const.finSnoc continuous_id)
      (csSup_mem_closure (hne k hk x hx) hba) fun a ha ↦ ha
  · rw [show loZ Z k = fun x ↦ sInf (NMesh.wfib Z k hk x) from funext (hlo k hk)]
    exact (hb k hk).2.1
  · rw [show hiZ Z k = fun x ↦ sSup (NMesh.wfib Z k hk x) from funext (hhi k hk)]
    exact (hb k hk).2.2

/-- **A section tower with open or closed fibre ends for a piecewise linear stratification** (a
building block for DD arXiv:2112.14700, Cor 5.6, locally closed supports): a piecewise linear
stratification `f` of a support with a refining mesh carries a section tower with open or closed
fibre ends, with sections piecewise linear on the whole stages, in the same order over points of the
same position, and positions determining the end types of the fibres and the labels of `f`.  The
analogue of `exists_secTower_of_isPLStrat` without compactness (and without local closedness). -/
theorem exists_secTowerOC_of_isPLStrat {I : Type*} {f : Z (Fin.last n) → I} (hf : IsPLStrat f)
    {M : NMesh n} (hM : M.IsBundleTower) (hR : M.Refines Z f) :
    ∃ (N : ℕ → ℕ) (T : SecTowerOC n Z N),
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
          ∀ i ≤ N k, ∀ j ≤ N k, (T.σ k i x ≤ T.σ k j x ↔ T.σ k i y ≤ T.σ k j y)) ∧
      (∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
        y ∈ Z ⟨k, by omega⟩ → pc T.σ N k x = pc T.σ N k y →
          (T.loC k x ↔ T.loC k y) ∧ (T.hiC k x ↔ T.hiC k y)) ∧
      ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w := by
  obtain ⟨K, hK, hKf⟩ := hf
  set L := K.restrictConvexHull (closure (Z (Fin.last n)))
  -- the simplex carrying a point of the support lies in the support
  have hcar : ∀ z : Z (Fin.last n), ∃ s ∈ L.faces,
      z.1 ∈ intrinsicInterior ℝ (convexHull ℝ (↑s)) ∧
      ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (↑s)),
        ∃ hv : v ∈ Z (Fin.last n), f ⟨v, hv⟩ = f z := by
    intro z
    obtain ⟨s, hs, hzs, hv⟩ := hKf z
    refine ⟨s, Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 ⟨hs, ?_⟩, hzs, hv⟩
    exact (convexHull_subset_closure_intrinsicInterior (K.nonempty_of_mem_faces hs)).trans
      (closure_mono fun v hv' ↦ (hv v hv').1)
  have hL : L.faces.Finite := hK.subset fun _ hs ↦
    (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).1
  have hLZ : L.space = closure (Z (Fin.last n)) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
      exact (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).2 hzs
    · refine closure_minimal (fun z hz ↦ ?_)
        (Geometry.SimplicialComplex.isCompact_space_of_finite hL).isClosed
      obtain ⟨s, hs, hzs, -⟩ := hcar ⟨z, hz⟩
      exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, intrinsicInterior_subset hzs⟩
  have hLc : IsOpenCells L (Z (Fin.last n)) := by
    intro v hv s hs hvs w hw
    obtain ⟨s', hs', hvs', hv'⟩ := hcar ⟨v, hv⟩
    obtain rfl := Geometry.SimplicialComplex.eq_of_mem_intrinsicInterior hs hs' hvs hvs'
    exact (hv' w hw).1
  obtain ⟨N, T, hord, hflag, htop⟩ := exists_secTowerOC (isCylOC_of_mesh hM hR.supp) hL hLZ hLc
  refine ⟨N, T, hord, hflag, fun z w hzw ↦ ?_⟩
  obtain ⟨s, hs, hzs, hv⟩ := hcar z
  have hws := mem_intrinsicInterior_of_forall hs hzs (htop z.1 w.1 z.2 w.2 hzw)
  obtain ⟨hw, hfw⟩ := hv w.1 hws
  exact hfw.symm

end MeshOC

end FCT.Mesh.PLCyl
