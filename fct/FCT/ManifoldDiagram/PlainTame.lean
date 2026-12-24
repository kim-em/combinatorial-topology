module

public import FCT.ManifoldDiagram.TameCone

/-!
# Plain framed conicality is tame

MD arXiv:2208.13758, Rmk. 2.1.9, for open meshes: a framed conical neighbourhood (MD Defn. 2.1.3,
`FramedConicalAt`) of a point of a posetal stratification with an open refining mesh `M` can be
replaced by a tame one (`TameFramedConicalAt`, with refining meshes and a cell-tracking lower
embedding of entrance path trusses into `ETrs M`).  With `IsNormalizedOf.isCombMDiag_iff` this gives
MD Thm. 2.3.3 (open case) for MD's own notion of framed conicality.

* Regularity of framed embeddings, for supports with open top stage: every stage map is continuous
  (`FramedEmb.continuous_val`), open (`FramedEmb.isOpenMap_val`) and injective
  (`FramedEmb.injective_val`, from `injective_of_isOpenMap`: continuous open maps `ℝ → ℝ` are
  injective), so every fibre map is strictly monotone, and on each level all fibre maps have the
  same orientation (`FramedEmb.fib_orient`).  After a reflection of the cube the embedding is
  increasing (`FramedEmb.exists_isIncr_reflect`).
* `IsRadialChart f h U`: `f` is constant along the open rays of the cone coordinates, and the cone
  point section carries no label of a point off it.  Framed conical charts are radial
  (`isRadialChart_of_cone`), and so are their reflections.
* `FramedEmb.preHomeo`: an increasing framed embedding is a framed homeomorphism from the
  stagewise preimage of supports in its image; for a box whose closure lies in the image the
  preimage has bounded fibres with continuous bounds (`FramedEmb.fibBdd_pre`).
* **`NMesh.exists_radialBoxChart`**: an increasing radial chart through `z` shrinks to a radial box
  chart with an open refining mesh on the cube and a cell-tracking lower embedding into `ETrs M`:
  pull a box star of `M` (`exists_boxStar`) back along the chart, and take a box chart of the
  pulled back mesh (`exists_boxChart`).
* **`NMesh.tameFramedConicalAt_of_radial`**: such data is a tame framed conical chart, with the ray
  stratification of `f` along the chart as model.
* **`NMesh.tameFramedConicalAt_of_framedConicalAt`**, **`framedConicalAt_iff_isTameFramedConicalAt`**:
  for posetal `f` and an open mesh `M` refining it, `FramedConicalAt Z f z ↔
  IsTameFramedConicalAt Z f z`.
* **`IsNormalizedOf.isCombMDiag_iff_framedConicalAt`**: MD Thm. 2.3.3, open case, with plain framed
  conicality: `N.IsCombMDiag ↔ ∀ z, FramedConicalAt Z f z`.
-/

universe u

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss Set.Notation

namespace FCT.Mesh

/-! ### Continuous open maps of the line -/

/-- **A continuous open map `ℝ → ℝ` is injective**: an interior extremum on a segment between two
points with equal values contradicts openness. -/
theorem injective_of_isOpenMap {f : ℝ → ℝ} (hc : Continuous f) (ho : IsOpenMap f) :
    Function.Injective f := by
  intro s t hst
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hO := ho (Ioo s t) isOpen_Ioo
  have key : ∀ e ∈ Ioo s t, (∀ u ∈ Icc s t, f u ≤ f e) ∨ (∀ u ∈ Icc s t, f e ≤ f u) → False := by
    intro e he hext
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO (f e) ⟨e, he, rfl⟩
    rcases hext with h | h
    · obtain ⟨u, hu, hu'⟩ := hball (show f e + δ / 2 ∈ Metric.ball (f e) δ by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)
      have := h u (Ioo_subset_Icc_self hu)
      linarith
    · obtain ⟨u, hu, hu'⟩ := hball (show f e - δ / 2 ∈ Metric.ball (f e) δ by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
        linarith)
      have := h u (Ioo_subset_Icc_self hu)
      linarith
  have hcI : ContinuousOn f (Icc s t) := hc.continuousOn
  obtain ⟨c, hc₁, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hcI
  obtain ⟨d, hd₁, hdmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hcI
  have hmax : ∀ u ∈ Icc s t, f u ≤ f c := fun u hu => hcmax hu
  have hmin : ∀ u ∈ Icc s t, f d ≤ f u := fun u hu => hdmin hu
  have hcs : f c = f s := by
    by_cases hc' : c ∈ Ioo s t
    · exact (key c hc' (Or.inl hmax)).elim
    · rcases eq_or_lt_of_le hc₁.1 with h | h
      · rw [h]
      · rcases eq_or_lt_of_le hc₁.2 with h' | h'
        · rw [h', hst]
        · exact (hc' ⟨h, h'⟩).elim
  have hds : f d = f s := by
    by_cases hd' : d ∈ Ioo s t
    · exact (key d hd' (Or.inr hmin)).elim
    · rcases eq_or_lt_of_le hd₁.1 with h | h
      · rw [h]
      · rcases eq_or_lt_of_le hd₁.2 with h' | h'
        · rw [h', hst]
        · exact (hd' ⟨h, h'⟩).elim
  have hm : (s + t) / 2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
  refine key _ hm (Or.inl fun u hu => ?_)
  have h₁ := hmax u hu
  have h₂ := hmin _ (Ioo_subset_Icc_self hm)
  linarith

/-- **`Fin.init` is an open map.** -/
theorem isOpenMap_init {j : ℕ} : IsOpenMap (Fin.init : (Fin (j + 1) → ℝ) → Fin j → ℝ) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  have hs : Continuous fun w : Fin j → ℝ => (Fin.snoc w (v (Fin.last j)) : Fin (j + 1) → ℝ) :=
    Continuous.finSnoc (A := fun _ => ℝ) continuous_id continuous_const
  have hmem : (Fin.snoc (Fin.init v) (v (Fin.last j)) : Fin (j + 1) → ℝ) ∈ O := by
    rwa [Fin.snoc_init_self]
  filter_upwards [(hO.preimage hs).mem_nhds hmem] with w hw
  exact ⟨_, hw, Fin.init_snoc _ _⟩

namespace NMesh

variable {n : ℕ}

lemma snoc_mem_openCube {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {v : Fin n → ℝ} (hv : v ∈ openCube n) :
    (Fin.snoc v a : Fin (n + 1) → ℝ) ∈ openCube (n + 1) := fun i => by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using ha
  · simpa only [Fin.snoc_castSucc] using hv j

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

namespace FramedEmb

variable (U : FramedEmb Z)

/-! ### Regularity of framed embeddings -/

/-- The `j`-th stage map of a framed embedding, as a map into `ℝʲ`. -/
def val (j : ℕ) (hj : j ≤ n) (q : openCube j) : Fin j → ℝ := (U.φ ⟨j, by omega⟩ q).1

lemma val_init (j : ℕ) (hj : j < n) (p : openCube (j + 1)) :
    U.val j hj.le ⟨Fin.init p.1, init_mem_openCube p.2⟩ = Fin.init (U.val (j + 1) hj p) :=
  (U.framed j hj p).symm

lemma val_eq_init_snoc (j : ℕ) (hj : j < n) (q : openCube j) :
    U.val j hj.le q = Fin.init (U.val (j + 1) hj
      ⟨Fin.snoc q.1 0, snoc_mem_openCube (by norm_num) q.2⟩) := by
  rw [← val_init]
  congr 1
  exact Subtype.ext (by simp only [Fin.init_snoc])

/-- **The stage maps of a framed embedding are continuous.** -/
theorem continuous_val : ∀ (d j : ℕ) (hj : j + d = n), Continuous (U.val j (by omega))
  | 0, j, hj => by
    subst hj
    exact continuous_subtypeVal.comp U.isOpenEmbedding.continuous
  | d + 1, j, hj => by
    have ih := continuous_val d (j + 1) (by omega)
    have e : U.val j (by omega) = fun q => Fin.init (U.val (j + 1) (by omega)
        ⟨Fin.snoc q.1 0, snoc_mem_openCube (by norm_num) q.2⟩) :=
      funext fun q => U.val_eq_init_snoc j (by omega) q
    rw [e]
    refine Continuous.finInit (ih.comp ?_)
    exact Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ)
      (continuous_subtypeVal (p := fun v => v ∈ openCube j)) continuous_const) _

/-- **The stage maps of a framed embedding into a support with open top stage are open maps.** -/
theorem isOpenMap_val (hZ : IsOpen (Z (Fin.last n))) :
    ∀ (d j : ℕ) (hj : j + d = n), IsOpenMap (U.val j (by omega))
  | 0, j, hj => by
    subst hj
    exact hZ.isOpenMap_subtypeVal.comp U.isOpenEmbedding.isOpenMap
  | d + 1, j, hj => by
    have ih := isOpenMap_val hZ d (j + 1) (by omega)
    intro S hS
    let π : openCube (j + 1) → openCube j := fun p => ⟨Fin.init p.1, init_mem_openCube p.2⟩
    have hπ : Continuous π :=
      Continuous.subtype_mk (Continuous.finInit continuous_subtypeVal) _
    have e : U.val j (by omega) '' S = Fin.init '' (U.val (j + 1) (by omega) '' (π ⁻¹' S)) := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨_, ⟨⟨Fin.snoc q.1 0, snoc_mem_openCube (by norm_num) q.2⟩, ?_, rfl⟩,
          (U.val_eq_init_snoc j (by omega) q).symm⟩
        change (⟨Fin.init (Fin.snoc q.1 0 : Fin (j + 1) → ℝ), _⟩ : openCube j) ∈ S
        simpa only [Fin.init_snoc] using hq
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨π p, hp, U.val_init j (by omega) p⟩
    rw [e]
    exact isOpenMap_init _ (ih _ (hS.preimage hπ))

/-- The homeomorphism `ℝ ≃ (-1, 1)` used to parametrize fibres. -/
def ioo : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

lemma strictMono_ioo : StrictMono ioo := (orderIsoIooNegOneOne ℝ).strictMono

lemma strictMono_ioo_symm : StrictMono ioo.symm := (orderIsoIooNegOneOne ℝ).symm.strictMono

/-- **The fibre map of a framed embedding over a point of the `j`-th cube**, reparametrized by
`ℝ`. -/
def fib (j : ℕ) (hj : j < n) (x : openCube j) (t : ℝ) : ℝ :=
  U.val (j + 1) hj ⟨Fin.snoc x.1 (ioo t).1, snoc_mem_openCube (ioo t).2 x.2⟩ (Fin.last j)

lemma val_last_eq_fib (j : ℕ) (hj : j < n) (p : openCube (j + 1)) :
    U.val (j + 1) hj p (Fin.last j) =
      U.fib j hj ⟨Fin.init p.1, init_mem_openCube p.2⟩ (ioo.symm ⟨p.1 (Fin.last j), p.2 _⟩) := by
  unfold fib
  exact congrArg (fun r => U.val (j + 1) hj r (Fin.last j))
    (Subtype.ext (by simp only [Homeomorph.apply_symm_apply, Fin.snoc_init_self]))

lemma continuous_fib (j : ℕ) (hj : j < n) (x : openCube j) : Continuous (U.fib j hj x) := by
  have hc := U.continuous_val (n - (j + 1)) (j + 1) (by omega)
  refine (continuous_apply _).comp (hc.comp (Continuous.subtype_mk ?_ _))
  exact Continuous.finSnoc (A := fun _ => ℝ) continuous_const
    (continuous_subtypeVal.comp ioo.continuous)

lemma continuous_fib_left (j : ℕ) (hj : j < n) (t : ℝ) : Continuous fun x => U.fib j hj x t := by
  have hc := U.continuous_val (n - (j + 1)) (j + 1) (by omega)
  refine (continuous_apply _).comp (hc.comp (Continuous.subtype_mk ?_ _))
  exact Continuous.finSnoc (A := fun _ => ℝ) continuous_subtypeVal continuous_const

lemma val_succ_snoc (j : ℕ) (hj : j < n) (x : openCube j) (t : ℝ) :
    U.val (j + 1) hj ⟨Fin.snoc x.1 (ioo t).1, snoc_mem_openCube (ioo t).2 x.2⟩ =
      Fin.snoc (U.val j hj.le x) (U.fib j hj x t) := by
  rw [← Fin.snoc_init_self (U.val (j + 1) hj _), ← U.val_init j hj]
  congr 2
  exact Subtype.ext (by simp only [Fin.init_snoc])

/-- **Fibre maps are open** once the stage below is injective. -/
theorem isOpenMap_fib (hZ : IsOpen (Z (Fin.last n))) (j : ℕ) (hj : j < n)
    (hinj : Function.Injective (U.val j hj.le)) (x : openCube j) : IsOpenMap (U.fib j hj x) := by
  intro S hS
  let T : Set (openCube (j + 1)) := {p | ioo.symm ⟨p.1 (Fin.last j), p.2 _⟩ ∈ S}
  have hT : IsOpen T := by
    refine hS.preimage (ioo.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact (continuous_apply _).comp continuous_subtypeVal
  have e : U.fib j hj x '' S =
      (fun y => (Fin.snoc (U.val j hj.le x) y : Fin (j + 1) → ℝ)) ⁻¹' (U.val (j + 1) hj '' T) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨Fin.snoc x.1 (ioo t).1, snoc_mem_openCube (ioo t).2 x.2⟩, ?_, U.val_succ_snoc j hj x t⟩
      change ioo.symm ⟨(Fin.snoc x.1 (ioo t).1 : Fin (j + 1) → ℝ) (Fin.last j), _⟩ ∈ S
      simp only [Fin.snoc_last, Subtype.coe_eta, Homeomorph.symm_apply_apply]
      exact ht
    · rintro ⟨p, hp, hpy⟩
      have hx : (⟨Fin.init p.1, init_mem_openCube p.2⟩ : openCube j) = x := by
        apply hinj
        rw [U.val_init j hj p, hpy, Fin.init_snoc]
      refine ⟨_, hp, ?_⟩
      have e₁ := U.val_last_eq_fib j hj p
      rw [hx, hpy] at e₁
      beta_reduce at e₁
      rw [Fin.snoc_last] at e₁
      exact e₁.symm
  rw [e]
  refine IsOpen.preimage (Continuous.finSnoc (A := fun _ => ℝ) continuous_const continuous_id) ?_
  exact U.isOpenMap_val hZ (n - (j + 1)) (j + 1) (by omega) _ hT

/-- **The stage maps of a framed embedding are injective** (supports with open top stage). -/
theorem injective_val (hZ : IsOpen (Z (Fin.last n))) :
    ∀ (j : ℕ) (hj : j ≤ n), Function.Injective (U.val j hj)
  | 0, _ => fun p q _ => Subtype.ext (funext fun i => i.elim0)
  | j + 1, hj => by
    have ih := injective_val hZ j (by omega)
    intro p p' hpp
    have hi : Fin.init p.1 = Fin.init p'.1 := by
      have e := congrArg Fin.init hpp
      rw [← U.val_init j hj p, ← U.val_init j hj p'] at e
      exact congrArg Subtype.val (ih e)
    set x : openCube j := ⟨Fin.init p.1, init_mem_openCube p.2⟩
    have hinj := injective_of_isOpenMap (U.continuous_fib j hj x) (U.isOpenMap_fib hZ j hj ih x)
    have e₁ := U.val_last_eq_fib j hj p
    have e₂ := U.val_last_eq_fib j hj p'
    have hx' : (⟨Fin.init p'.1, init_mem_openCube p'.2⟩ : openCube j) = x := Subtype.ext hi.symm
    rw [hx'] at e₂
    have hl := hinj (e₁.symm.trans ((congrFun hpp (Fin.last j)).trans e₂))
    have hl' : p.1 (Fin.last j) = p'.1 (Fin.last j) := congrArg Subtype.val (ioo.symm.injective hl)
    apply Subtype.ext
    rw [← Fin.snoc_init_self p.1, ← Fin.snoc_init_self p'.1, hi, hl']

lemma openCube_eq_pi (j : ℕ) : openCube j = Set.univ.pi fun _ => Ioo (-1 : ℝ) 1 := by
  ext v
  simp [openCube]

instance (j : ℕ) : PreconnectedSpace (openCube j) :=
  Subtype.preconnectedSpace (by
    rw [openCube_eq_pi]
    exact isPreconnected_univ_pi fun _ => isPreconnected_Ioo)

/-- **The fibre maps of each level of a framed embedding are all increasing or all decreasing**:
they are injective, and the cube below is connected. -/
theorem fib_orient (hZ : IsOpen (Z (Fin.last n))) (j : ℕ) (hj : j < n) :
    (∀ x, StrictMono (U.fib j hj x)) ∨ (∀ x, StrictAnti (U.fib j hj x)) := by
  have hmono : ∀ x, StrictMono (U.fib j hj x) ∨ StrictAnti (U.fib j hj x) := fun x =>
    Continuous.strictMono_of_inj (U.continuous_fib j hj x)
      (injective_of_isOpenMap (U.continuous_fib j hj x)
        (U.isOpenMap_fib hZ j hj (U.injective_val hZ j hj.le) x))
  let D : openCube j → ℝ := fun x => U.fib j hj x 1 - U.fib j hj x 0
  have hD : Continuous D := (U.continuous_fib_left j hj 1).sub (U.continuous_fib_left j hj 0)
  have hpos : ∀ x, StrictMono (U.fib j hj x) → 0 < D x := fun x h => sub_pos.2 (h one_pos)
  have hneg : ∀ x, StrictAnti (U.fib j hj x) → D x < 0 := fun x h => sub_neg.2 (h one_pos)
  have hcov : (univ : Set (openCube j)) ⊆ {x | 0 < D x} ∪ {x | D x < 0} := fun x _ =>
    (hmono x).imp (hpos x) (hneg x)
  have hdis : Disjoint {x | 0 < D x} {x | D x < 0} :=
    Set.disjoint_left.2 fun x (h₁ : 0 < D x) (h₂ : D x < 0) => lt_asymm h₁ h₂
  have ho₁ : IsOpen {x | 0 < D x} := isOpen_lt continuous_const hD
  have ho₂ : IsOpen {x | D x < 0} := isOpen_lt hD continuous_const
  let x₀ : openCube j := ⟨0, fun _ => by norm_num⟩
  rcases hmono x₀ with h | h
  · have hs := isPreconnected_univ.subset_left_of_subset_union ho₁ ho₂ hdis hcov
      ⟨x₀, trivial, hpos x₀ h⟩
    refine Or.inl fun x => (hmono x).resolve_right fun ha => ?_
    exact lt_asymm (hneg x ha) (hs trivial)
  · have hs := isPreconnected_univ.subset_right_of_subset_union ho₁ ho₂ hdis hcov
      ⟨x₀, trivial, hneg x₀ h⟩
    refine Or.inr fun x => (hmono x).resolve_left fun ha => ?_
    exact lt_asymm (hpos x ha) (hs trivial)

/-- **Increasing framed embeddings**: every fibre map is strictly increasing. -/
def IsIncr : Prop := ∀ (j : ℕ) (hj : j < n) (x : openCube j), StrictMono (U.fib j hj x)

/-- Increasing framed embeddings preserve the order of the last coordinate along fibres. -/
theorem IsIncr.val_last_lt {U : FramedEmb Z} (hI : U.IsIncr) (j : ℕ) (hj : j < n)
    (p p' : openCube (j + 1)) (hpp : Fin.init p.1 = Fin.init p'.1)
    (hlt : p.1 (Fin.last j) < p'.1 (Fin.last j)) :
    U.val (j + 1) hj p (Fin.last j) < U.val (j + 1) hj p' (Fin.last j) := by
  rw [U.val_last_eq_fib j hj p, U.val_last_eq_fib j hj p']
  have hx : (⟨Fin.init p'.1, init_mem_openCube p'.2⟩ : openCube j) =
      ⟨Fin.init p.1, init_mem_openCube p.2⟩ := Subtype.ext hpp.symm
  rw [hx]
  exact hI j hj _ (strictMono_ioo_symm hlt)

end FramedEmb

/-! ### Reflections -/

/-- Reflecting the coordinates of `ℝʲ` (`j ≤ n`) by signs `s`. -/
def refl (s : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) (v : Fin j → ℝ) : Fin j → ℝ :=
  fun i => s (Fin.castLE hj i) * v i

/-- Sign vectors. -/
def IsSign (s : Fin n → ℝ) : Prop := ∀ i, s i = 1 ∨ s i = -1

lemma IsSign.mul_self {s : Fin n → ℝ} (hs : IsSign s) (i : Fin n) : s i * s i = 1 := by
  rcases hs i with h | h <;> rw [h] <;> norm_num

lemma IsSign.abs {s : Fin n → ℝ} (hs : IsSign s) (i : Fin n) : |s i| = 1 := by
  rcases hs i with h | h <;> rw [h] <;> norm_num

lemma refl_refl {s : Fin n → ℝ} (hs : IsSign s) {j : ℕ} (hj : j ≤ n) (v : Fin j → ℝ) :
    refl s hj (refl s hj v) = v := funext fun i => by
  simp only [refl, ← mul_assoc, hs.mul_self, one_mul]

lemma refl_mem_openCube {s : Fin n → ℝ} (hs : IsSign s) {j : ℕ} (hj : j ≤ n) {v : Fin j → ℝ}
    (hv : v ∈ openCube j) : refl s hj v ∈ openCube j := fun i => by
  have h := hv i
  rw [mem_Ioo, ← abs_lt] at h ⊢
  rw [refl, abs_mul, hs.abs, one_mul]
  exact h

lemma init_refl (s : Fin n → ℝ) {j : ℕ} (hj : j + 1 ≤ n) (v : Fin (j + 1) → ℝ) :
    Fin.init (refl s hj v) = refl s (by omega) (Fin.init v) := rfl

lemma continuous_refl (s : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) : Continuous (refl s hj) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

/-- The reflection of the open cube, as a homeomorphism. -/
def reflHomeo {s : Fin n → ℝ} (hs : IsSign s) : openCube n ≃ₜ openCube n where
  toFun v := ⟨refl s le_rfl v.1, refl_mem_openCube hs le_rfl v.2⟩
  invFun v := ⟨refl s le_rfl v.1, refl_mem_openCube hs le_rfl v.2⟩
  left_inv _ := Subtype.ext (refl_refl hs _ _)
  right_inv _ := Subtype.ext (refl_refl hs _ _)
  continuous_toFun := ((continuous_refl s _).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_refl s _).comp continuous_subtypeVal).subtype_mk _

namespace FramedEmb

/-- **A framed embedding precomposed with a reflection of the cube.** -/
def reflect (U : FramedEmb Z) {s : Fin n → ℝ} (hs : IsSign s) : FramedEmb Z where
  φ k q := U.φ k ⟨refl s (Nat.lt_succ_iff.1 k.2) q.1, refl_mem_openCube hs _ q.2⟩
  framed k hk q := by
    rw [U.framed k hk]
    rfl
  isOpenEmbedding := U.isOpenEmbedding.comp (reflHomeo hs).isOpenEmbedding

lemma reflect_val (U : FramedEmb Z) {s : Fin n → ℝ} (hs : IsSign s) (j : ℕ) (hj : j ≤ n)
    (q : openCube j) :
    (U.reflect hs).val j hj q = U.val j hj ⟨refl s hj q.1, refl_mem_openCube hs _ q.2⟩ := rfl

/-- **Every framed embedding into a support with open top stage becomes increasing after a
reflection of the cube**, by the signs of the orientations of its levels (`fib_orient`). -/
theorem exists_isIncr_reflect (U : FramedEmb Z) (hZ : IsOpen (Z (Fin.last n))) :
    ∃ (s : Fin n → ℝ) (hs : IsSign s), (U.reflect hs).IsIncr := by
  classical
  let s : Fin n → ℝ := fun i => if ∀ x, StrictMono (U.fib i.1 i.2 x) then 1 else -1
  have hs : IsSign s := fun i => by
    by_cases h : ∀ x, StrictMono (U.fib i.1 i.2 x)
    · exact Or.inl (ite_eq_left_of_eq_true _ _ (eq_true h))
    · exact Or.inr (ite_eq_right_of_eq_false _ _ (eq_false h))
  refine ⟨s, hs, fun j hj x => ?_⟩
  set x' : openCube j := ⟨refl s hj.le x.1, refl_mem_openCube hs _ x.2⟩
  -- the reflected fibre map is the old one along a reparametrization
  let ρ : ℝ → ℝ := fun t => ioo.symm ⟨s ⟨j, hj⟩ * (ioo t).1, by
    have h := (ioo t).2
    rw [mem_Ioo, ← abs_lt] at h ⊢
    rw [abs_mul, hs.abs, one_mul]
    exact h⟩
  have e : (U.reflect hs).fib j hj x = U.fib j hj x' ∘ ρ := by
    funext t
    simp only [fib, Function.comp_apply, ρ, Homeomorph.apply_symm_apply]
    rw [reflect_val]
    congr 3
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [refl, Fin.snoc_last]
      rfl
    · simp only [refl, Fin.snoc_castSucc]
      rfl
  rw [e]
  by_cases h : ∀ x, StrictMono (U.fib j hj x)
  · have hs1 : s ⟨j, hj⟩ = 1 := ite_eq_left_of_eq_true _ _ (eq_true h)
    refine (h x').comp fun a b hab => strictMono_ioo_symm ?_
    change s ⟨j, hj⟩ * (ioo a).1 < s ⟨j, hj⟩ * (ioo b).1
    rw [hs1, one_mul, one_mul]
    exact strictMono_ioo hab
  · have hs1 : s ⟨j, hj⟩ = -1 := ite_eq_right_of_eq_false _ _ (eq_false h)
    have ha : ∀ x, StrictAnti (U.fib j hj x) := (U.fib_orient hZ j hj).resolve_left h
    refine StrictAnti.comp (ha x') fun a b hab => strictMono_ioo_symm ?_
    change s ⟨j, hj⟩ * (ioo b).1 < s ⟨j, hj⟩ * (ioo a).1
    rw [hs1, neg_one_mul, neg_one_mul, neg_lt_neg_iff]
    exact strictMono_ioo hab

end FramedEmb

/-! ### Radial charts -/

/-- The cone coordinates of a point of `ℝⁿ = ℝᵏ × ℝᵐ`. -/
def cc {k m : ℕ} (h : k + m = n) (p : Fin n → ℝ) : Fin m → ℝ := fun i => p ⟨k + i, by omega⟩

variable {I : Type*}

/-- **Radial charts**: framed embeddings `U` of `𝕀ᵏ × 𝕀ᵐ` along which `f` is constant on the open
rays of the cone coordinates, and the cone point section `𝕀ᵏ × 0` carries no label of a point off
it. -/
def IsRadialChart (f : Z (Fin.last n) → I) {k m : ℕ} (h : k + m = n) (U : FramedEmb Z) : Prop :=
  (∀ (p q : openCube n) (t : ℝ), 0 < t → cc h q.1 = t • cc h p.1 → f (U.φ _ q) = f (U.φ _ p)) ∧
    ∀ p q : openCube n, cc h q.1 = 0 → cc h p.1 ≠ 0 → f (U.φ _ p) ≠ f (U.φ _ q)

/-- **Framed conical charts are radial**: constancy on strata gives constancy on rays, and
conservativity, tested at the cone point section, which lies in the closure of every ray, keeps the
cone point section apart. -/
theorem isRadialChart_of_cone {f : Z (Fin.last n) → I} {k m : ℕ} (h : k + m = n) {J : Type*}
    {g : (Fin m → ℝ) → Option J} (hg : IsConeStrat g) (U : FramedEmb Z)
    (hs : ∀ p q, coneLabel k m h g p = coneLabel k m h g q → f (U.φ _ p) = f (U.φ _ q))
    (hcons : ∀ p q, p ∈ closure {r | coneLabel k m h g r = coneLabel k m h g q} →
      f (U.φ _ p) = f (U.φ _ q) → coneLabel k m h g p = coneLabel k m h g q) :
    IsRadialChart f h U := by
  have hcl : ∀ p : openCube n, coneLabel k m h g p = g (cc h p.1) := fun _ => rfl
  refine ⟨fun p q t ht e => hs q p (by rw [hcl, hcl, e, hg.smul _ _ ht]), fun p q hq hp hf => ?_⟩
  -- the points `(q', l • p'')`, `l = 1 / (j + 1)`, tend to `q` inside the stratum of `p`
  let r : ℕ → openCube n := fun j => ⟨fun i => if k ≤ i.1 then (1 / ((j : ℝ) + 1)) * p.1 i
      else q.1 i, fun i => by
    by_cases hi : k ≤ i.1
    · simp only [hi, ↓reduceIte]
      have h₁ : 0 < 1 / ((j : ℝ) + 1) := by positivity
      have h₂ : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hpi := p.2 i
      rw [mem_Ioo, ← abs_lt] at hpi ⊢
      rw [abs_mul, abs_of_pos h₁]
      nlinarith [abs_nonneg (p.1 i)]
    · simp only [hi, ↓reduceIte]
      exact q.2 i⟩
  have hrc : ∀ j, cc h (r j).1 = (1 / ((j : ℝ) + 1)) • cc h p.1 := fun j => funext fun i => by
    simp only [cc, r, show k ≤ k + i.1 by omega, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  have hmem : q ∈ closure {r | coneLabel k m h g r = coneLabel k m h g p} := by
    refine mem_closure_of_tendsto (f := r) (b := atTop) ?_
      (Eventually.of_forall fun j => ?_)
    · rw [tendsto_subtype_rng]
      refine tendsto_pi_nhds.2 fun i => ?_
      by_cases hi : k ≤ i.1
      · have hqi : q.1 i = 0 := by
          have := congrFun hq ⟨i.1 - k, by omega⟩
          simp only [cc, Pi.zero_apply] at this
          rw [← this]
          exact congrArg q.1 (Fin.ext (Nat.add_sub_cancel' hi).symm)
        simp only [r, hi, ↓reduceIte, hqi]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (p.1 i)
      · simp only [r, hi, ↓reduceIte]
        exact tendsto_const_nhds
    · change g (cc h (r j).1) = g (cc h p.1)
      rw [hrc, hg.smul _ _ (by positivity)]
  have e := hcons q p hmem hf.symm
  rw [hcl, hcl, hq, hg.zero] at e
  exact hg.ne_zero _ hp e.symm

/-- **Reflections of radial charts are radial.** -/
theorem IsRadialChart.reflect {f : Z (Fin.last n) → I} {k m : ℕ} {h : k + m = n} {U : FramedEmb Z}
    (hU : IsRadialChart f h U) {s : Fin n → ℝ} (hs : IsSign s) :
    IsRadialChart f h (U.reflect hs) := by
  have hcc : ∀ v : Fin n → ℝ, cc h (refl s le_rfl v) = fun i : Fin m => s ⟨k + i.1, by omega⟩ * cc h v i :=
    fun _ => rfl
  refine ⟨fun p q t ht e => hU.1 (reflHomeo hs p) (reflHomeo hs q) t ht ?_, fun p q hq hp =>
    hU.2 (reflHomeo hs p) (reflHomeo hs q) ?_ ?_⟩
  · change cc h (refl s le_rfl q.1) = t • cc h (refl s le_rfl p.1)
    rw [hcc, hcc, e]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · change cc h (refl s le_rfl q.1) = 0
    rw [hcc, hq]
    funext i
    simp
  · change cc h (refl s le_rfl p.1) ≠ 0
    intro h0
    apply hp
    funext i
    have := congrFun h0 i
    rw [hcc] at this
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · rcases hs ⟨k + i, by omega⟩ with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    · exact h1

/-! ### Preimages of boxes under increasing framed embeddings -/

namespace FramedEmb

/-- **Closed boxes inside the top image lie in the images of all stages.** -/
theorem closedBox_subset (U : FramedEmb Z) (c ε : Fin n → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (htop : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| ≤ ε i) → v ∈ range (U.val n le_rfl)) :
    ∀ (d j : ℕ) (hj : j + d = n) (v : Fin j → ℝ),
      (∀ i : Fin j, |v i - c (Fin.castLE (by omega) i)| ≤ ε (Fin.castLE (by omega) i)) →
      v ∈ range (U.val j (by omega))
  | 0, j, hj, v, hv => by
    subst hj
    exact htop v fun i => hv i
  | d + 1, j, hj, v, hv => by
    obtain ⟨q, hq⟩ := closedBox_subset U c ε hε htop d (j + 1) (by omega)
      (Fin.snoc v (c ⟨j, by omega⟩)) fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          rw [show Fin.castLE (by omega) (Fin.last j) = (⟨j, by omega⟩ : Fin n) from Fin.ext rfl,
            sub_self, abs_zero]
          exact hε _
        · simp only [Fin.snoc_castSucc]
          exact hv i
    refine ⟨⟨Fin.init q.1, init_mem_openCube q.2⟩, ?_⟩
    rw [U.val_init j (by omega) q, hq, Fin.init_snoc]

/-- The stage maps of a framed embedding are embeddings (supports with open top stage). -/
theorem isEmbedding_val (U : FramedEmb Z) (hZ : IsOpen (Z (Fin.last n))) (j : ℕ) (hj : j ≤ n) :
    IsEmbedding (U.val j hj) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (U.continuous_val (n - j) j (by omega))
    (U.injective_val hZ j hj) (U.isOpenMap_val hZ (n - j) j (by omega))).isEmbedding

/-- The stagewise preimage of supports `W` under a framed embedding. -/
def pre (U : FramedEmb Z) (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) :
    ∀ k : Fin (n + 1), Set (Fin k → ℝ) :=
  fun k => {v | ∃ hv : v ∈ openCube k, U.val k (Nat.lt_succ_iff.1 k.2) ⟨v, hv⟩ ∈ W k}

/-- **An increasing framed embedding is a framed homeomorphism from the preimage of supports
inside its image.** -/
def preHomeo (U : FramedEmb Z) (hZ : IsOpen (Z (Fin.last n))) (hI : U.IsIncr)
    (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ))
    (hW : ∀ k : Fin (n + 1), W k ⊆ range (U.val k (Nat.lt_succ_iff.1 k.2))) :
    FramedHomeo (U.pre W) W where
  e k :=
    let H := (U.isEmbedding_val hZ k (Nat.lt_succ_iff.1 k.2)).homeomorphOfSubsetRange (hW k)
    { toFun := fun v => H ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun w => ⟨(H.symm w).1.1, (H.symm w).1.2, (H.symm w).2⟩
      left_inv := fun v => by
        simp only [Homeomorph.symm_apply_apply]
      right_inv := fun w => by
        simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := H.continuous.comp
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtypeVal.comp continuous_subtypeVal).comp H.symm.continuous) _ }
  framed k hk v hv := (U.val_init k hk ⟨v.1, v.2.1⟩).symm
  mono k hk v v' hvv hlt := hI.val_last_lt k hk ⟨v.1, v.2.1⟩ ⟨v'.1, v'.2.1⟩ hvv hlt

lemma preHomeo_apply (U : FramedEmb Z) (hZ : IsOpen (Z (Fin.last n))) (hI : U.IsIncr)
    (W : ∀ k : Fin (n + 1), Set (Fin k → ℝ))
    (hW : ∀ k : Fin (n + 1), W k ⊆ range (U.val k (Nat.lt_succ_iff.1 k.2))) (k : Fin (n + 1))
    (v : U.pre W k) :
    ((U.preHomeo hZ hI W hW).e k v).1 = U.val k (Nat.lt_succ_iff.1 k.2) ⟨v.1, v.2.1⟩ := rfl

/-- Preimages of projection closed supports are projection closed. -/
theorem projClosed_pre (U : FramedEmb Z) {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hW : FramedHomeo.ProjClosed W) : FramedHomeo.ProjClosed (U.pre W) := by
  rintro k hk v ⟨hv, hvW⟩
  refine ⟨init_mem_openCube hv, ?_⟩
  rw [U.val_init k hk ⟨v, hv⟩]
  exact hW k hk _ hvW

/-- **Preimages of boxes have bounded fibres with continuous bounds**, if the closed box lies in
the image: the fibre bounds are the preimages of the faces of the box. -/
theorem fibBdd_pre (U : FramedEmb Z) (hZ : IsOpen (Z (Fin.last n))) (hI : U.IsIncr)
    {c ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    (hbox : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), v ∈ W k ↔
      ∀ i : Fin k, |v i - c (Fin.castLE (Nat.lt_succ_iff.1 k.2) i)| <
        ε (Fin.castLE (Nat.lt_succ_iff.1 k.2) i))
    (htop : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| ≤ ε i) → v ∈ range (U.val n le_rfl)) :
    FibBdd (U.pre W) := by
  intro k hk
  set R := U.pre W
  set T := (U.isEmbedding_val hZ (k + 1) hk).toHomeomorph
  let y : R ⟨k, by omega⟩ → Fin k → ℝ := fun v => U.val k hk.le ⟨v.1, v.2.1⟩
  have hyc : Continuous y :=
    (U.continuous_val (n - k) k (by omega)).comp (Continuous.subtype_mk continuous_subtypeVal _)
  have hyW : ∀ v i, |y v i - c (Fin.castLE hk.le i)| < ε (Fin.castLE hk.le i) := fun v =>
    (hbox ⟨k, by omega⟩ _).1 v.2.2
  have hend : ∀ (v : R ⟨k, by omega⟩) (σ : ℝ), |σ| ≤ 1 →
      (Fin.snoc (y v) (c ⟨k, hk⟩ + σ * ε ⟨k, hk⟩) : Fin (k + 1) → ℝ) ∈
        range (U.val (k + 1) hk) := by
    intro v σ hσ
    refine closedBox_subset U c ε (fun i => (hε i).le) htop (n - (k + 1)) (k + 1) (by omega) _
      fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      rw [show Fin.castLE (by omega) (Fin.last k) = (⟨k, hk⟩ : Fin n) from Fin.ext rfl,
        add_sub_cancel_left, abs_mul, abs_of_pos (hε _)]
      nlinarith [hε ⟨k, hk⟩]
    · simp only [Fin.snoc_castSucc]
      exact (hyW v i).le
  have hTv : ∀ w, U.val (k + 1) hk (T.symm w) = w.1 := fun w => by
    have := congrArg Subtype.val (T.apply_symm_apply w)
    rwa [IsEmbedding.toHomeomorph_apply_coe] at this
  let Pm : R ⟨k, by omega⟩ → openCube (k + 1) := fun v => T.symm ⟨_, hend v (-1) (by norm_num)⟩
  let Pp : R ⟨k, by omega⟩ → openCube (k + 1) := fun v => T.symm ⟨_, hend v 1 (by norm_num)⟩
  have hinit : ∀ (v : R ⟨k, by omega⟩) (P : openCube (k + 1)) (σ : ℝ),
      U.val (k + 1) hk P = Fin.snoc (y v) (c ⟨k, hk⟩ + σ * ε ⟨k, hk⟩) → Fin.init P.1 = v.1 := by
    intro v P σ hP
    have h := U.injective_val hZ k hk.le (a₁ := ⟨Fin.init P.1, init_mem_openCube P.2⟩)
      (a₂ := ⟨v.1, v.2.1⟩) (by rw [U.val_init k hk P, hP, Fin.init_snoc])
    exact congrArg Subtype.val h
  have hle : ∀ p p' : openCube (k + 1), Fin.init p.1 = Fin.init p'.1 →
      p.1 (Fin.last k) ≤ p'.1 (Fin.last k) →
      U.val (k + 1) hk p (Fin.last k) ≤ U.val (k + 1) hk p' (Fin.last k) := by
    intro p p' hpp hl
    rcases eq_or_lt_of_le hl with e | e
    · have : p = p' := Subtype.ext (by rw [← Fin.snoc_init_self p.1, ← Fin.snoc_init_self p'.1, hpp, e])
      rw [this]
    · exact (hI.val_last_lt k hk p p' hpp e).le
  have hPm := fun v => hTv ⟨_, hend v (-1) (by norm_num)⟩
  have hPp := fun v => hTv ⟨_, hend v 1 (by norm_num)⟩
  have hmid : ∀ (v : R ⟨k, by omega⟩) (a : ℝ),
      a ∈ wfib R k hk v.1 ↔ (Pm v).1 (Fin.last k) < a ∧ a < (Pp v).1 (Fin.last k) := by
    intro v a
    have hm := hinit v (Pm v) (-1) (hPm v)
    have hp := hinit v (Pp v) 1 (hPp v)
    have hlm : U.val (k + 1) hk (Pm v) (Fin.last k) = c ⟨k, hk⟩ + -1 * ε ⟨k, hk⟩ := by
      rw [hPm v]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
    have hlp : U.val (k + 1) hk (Pp v) (Fin.last k) = c ⟨k, hk⟩ + 1 * ε ⟨k, hk⟩ := by
      rw [hPp v]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
    have hcL : Fin.castLE (Nat.lt_succ_iff.1 (⟨k + 1, by omega⟩ : Fin (n + 1)).2) (Fin.last k) =
        (⟨k, hk⟩ : Fin n) := Fin.ext rfl
    constructor
    · rintro ⟨ha, haW⟩
      set p : openCube (k + 1) := ⟨_, ha⟩
      have hb := (hbox ⟨k + 1, by omega⟩ _).1 haW (Fin.last k)
      rw [hcL, abs_lt] at hb
      have hpi : Fin.init p.1 = v.1 := Fin.init_snoc _ _
      have hpl : p.1 (Fin.last k) = a := Fin.snoc_last (α := fun _ => ℝ) _ _
      constructor
      · by_contra hc
        have := hle p (Pm v) (hpi.trans hm.symm) (by rw [hpl]; exact not_lt.1 hc)
        change U.val (k + 1) hk p (Fin.last k) ≤ _ at this
        rw [hlm] at this
        linarith [hb.1]
      · by_contra hc
        have := hle (Pp v) p (hp.trans hpi.symm) (by rw [hpl]; exact not_lt.1 hc)
        change _ ≤ U.val (k + 1) hk p (Fin.last k) at this
        rw [hlp] at this
        linarith [hb.2]
    · rintro ⟨h₁, h₂⟩
      have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨((Pm v).2 (Fin.last k)).1.trans h₁, h₂.trans ((Pp v).2 _).2⟩
      have hmem := snoc_mem_openCube ha v.2.1
      refine ⟨hmem, (hbox ⟨k + 1, by omega⟩ _).2 fun i => ?_⟩
      set p : openCube (k + 1) := ⟨_, hmem⟩
      have hpi : Fin.init p.1 = v.1 := Fin.init_snoc _ _
      have hpl : p.1 (Fin.last k) = a := Fin.snoc_last (α := fun _ => ℝ) _ _
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hcL, abs_lt]
        have e₁ := hI.val_last_lt k hk (Pm v) p (hm.trans hpi.symm) (by rw [hpl]; exact h₁)
        have e₂ := hI.val_last_lt k hk p (Pp v) (hpi.trans hp.symm) (by rw [hpl]; exact h₂)
        rw [hlm] at e₁
        rw [hlp] at e₂
        constructor <;> linarith
      · have e : U.val (k + 1) hk p (Fin.castSucc i) = y v i := by
          have := congrFun (U.val_init k hk p) i
          change _ = U.val (k + 1) hk p (Fin.castSucc i) at this
          rw [← this]
          exact congrArg (fun w => U.val k hk.le w i) (Subtype.ext hpi)
        change |U.val (k + 1) hk p (Fin.castSucc i) - _| < _
        rw [e]
        exact hyW v i
  have hlt : ∀ v : R ⟨k, by omega⟩, (Pm v).1 (Fin.last k) < (Pp v).1 (Fin.last k) := by
    intro v
    by_contra hc
    have := hle (Pp v) (Pm v) ((hinit v _ 1 (hPp v)).trans (hinit v _ (-1) (hPm v)).symm)
      (not_lt.1 hc)
    rw [hPm v, hPp v] at this
    dsimp only at this
    rw [Fin.snoc_last, Fin.snoc_last] at this
    linarith [hε ⟨k, hk⟩]
  have hfib : ∀ v : R ⟨k, by omega⟩,
      wfib R k hk v.1 = Ioo ((Pm v).1 (Fin.last k)) ((Pp v).1 (Fin.last k)) := fun v => by
    ext a
    exact hmid v a
  have hcP : ∀ σ (hσ : |σ| ≤ 1), Continuous fun v : R ⟨k, by omega⟩ =>
      (T.symm ⟨_, hend v σ hσ⟩).1 (Fin.last k) := fun σ hσ =>
    (continuous_apply _).comp (continuous_subtypeVal.comp (T.symm.continuous.comp
      (Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ) hyc continuous_const) _)))
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [hfib ⟨v, hv⟩]
    exact ⟨bddBelow_Ioo, bddAbove_Ioo⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hcP (-1) (by norm_num)).congr fun v => ?_
    change _ = sInf (wfib R k hk v.1)
    rw [hfib v, csInf_Ioo (hlt v)]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hcP 1 (by norm_num)).congr fun v => ?_
    change _ = sSup (wfib R k hk v.1)
    rw [hfib v, csSup_Ioo (hlt v)]

end FramedEmb

/-! ### Box charts of radial charts -/

section BoxStep

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- **Radial charts shrink to radial box charts with refining meshes** (MD arXiv:2208.13758,
Rmk. 2.1.9, the descent of the chart to meshes).  Let `U` be an increasing radial chart through `z`
for an open mesh `M` refining `f`.  A box star `B` of `M` at `z` whose closed box lies in the image
of `U` pulls back along `U` (`FramedEmb.preHomeo`, `FramedEmb.fibBdd_pre`) to an open mesh on the
preimage of the box, and a box chart of it around the preimage of `z` (`exists_boxChart`), followed
by `U`, is again radial.  The box chart comes with an open mesh on the cube and a lower embedding of
entrance path trusses into `ETrs M` tracking cells along the composite chart. -/
theorem exists_radialBoxChart (M : NMesh n) (hO : M.IsOpenTower) (hR : M.Refines Z f)
    (z : M.TopSp) {k m : ℕ} (h : k + m = n) (U : FramedEmb Z) (hI : U.IsIncr)
    (hU : IsRadialChart f h U) (p₀ : openCube n) (hp₀ : cc h p₀.1 = 0)
    (hpz : U.φ _ p₀ = M.zHomeo hR.supp z) :
    ∃ U' : FramedEmb Z, IsRadialChart f h U' ∧
      U'.φ _ ⟨0, fun _ => by norm_num⟩ = M.zHomeo hR.supp z ∧
      ∃ (N : NMesh n) (hNO : N.IsOpenTower)
        (hNZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ cubes n k)
        (φ : (ETrsGen N (N.hasEntrBundlesOpen hNO)).top →o
          (ETrsGen M (M.hasEntrBundlesOpen hO)).top),
        (ETrsGen N (N.hasEntrBundlesOpen hNO)).toSnoc.IsLowerEmbOver
          (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ ∧
        ∀ p, φ (cellOf N _ ((N.zHomeo hNZ).symm p)) =
          cellOf M _ ((M.zHomeo hR.supp).symm (U'.φ _ p)) := by
  classical
  have hZo := isOpen_supp_last M hO hR.supp
  set c : Fin n → ℝ := (M.zHomeo hR.supp z).1
  have hc : U.val n le_rfl p₀ = c := by
    change (U.φ (Fin.last n) p₀).1 = _
    rw [hpz]
  have hV : IsOpen (range (U.val n le_rfl)) := (U.isOpenMap_val hZo 0 n rfl).isOpen_range
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV c ⟨p₀, hc⟩
  obtain ⟨ε, C, hε, hbox⟩ := M.exists_boxStar hO z (half_pos hr)
  let _ : StarChoice M hO z := C
  have hbox' : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), v ∈ M.starSupp hO z j ↔
      ∀ i : Fin j, |v i - c (Fin.castLE (Nat.lt_succ_iff.1 j.2) i)| <
        ε (Fin.castLE (Nat.lt_succ_iff.1 j.2) i) := hbox
  have hεp : ∀ i, 0 < ε i := fun i => (hε i).1
  have htop : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| ≤ ε i) → v ∈ range (U.val n le_rfl) := by
    intro v hv
    refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ((dist_pi_le_iff (half_pos hr).le).2
      fun i => ?_) (half_lt_self hr)))
    rw [Real.dist_eq]
    exact (hv i).trans (hε i).2
  have hWr : ∀ j : Fin (n + 1), M.starSupp hO z j ⊆ range (U.val j (Nat.lt_succ_iff.1 j.2)) :=
    fun j v hv => FramedEmb.closedBox_subset U c ε (fun i => (hεp i).le) htop (n - j) j
      (by omega) v fun i => ((hbox' j v).1 hv i).le
  set E := U.preHomeo hZo hI (M.starSupp hO z) hWr
  have hRp := U.projClosed_pre (M.projClosed_starSupp hO z)
  have hFib := U.fibBdd_pre hZo hI hεp hbox' htop
  have hBO := M.isOpenTower_starMesh hO z
  obtain ⟨N₂, -, hN₂O, hN₂Z, hN₂s⟩ := exists_pushTower hBO.isBundleTower (M.starSupp_mem hO z)
    (E.symm hRp) hFib
  have hN₂O := hN₂O hBO
  obtain ⟨φ₁, hφ₁, hc₁⟩ := exists_lowerEmb_of_stageSetoid hBO hN₂O (M.starSupp_mem hO z) hN₂Z
    (E.symm hRp) hN₂s
  obtain ⟨φ₂, hφ₂, hc₂⟩ := M.exists_lowerEmb_starMesh hO z hR
  have hp₀R : p₀.1 ∈ U.pre (M.starSupp hO z) (Fin.last n) := by
    refine ⟨p₀.2, (hbox' _ _).2 fun i => ?_⟩
    change |U.val n le_rfl p₀ i - _| < _
    rw [hc]
    simpa using hεp _
  obtain ⟨ε', U₂, hε', hU₂, N₃, hN₃O, hN₃Z, φ₃, hφ₃, hc₃⟩ :=
    exists_boxChart N₂ hN₂O hN₂Z ((N₂.zHomeo hN₂Z).symm ⟨p₀.1, hp₀R⟩) one_pos
  rw [Homeomorph.apply_symm_apply] at hU₂
  have hopen : IsOpen (Z (Fin.last n) ↓∩ M.starSupp hO z (Fin.last n)) :=
    (isOpen_supp_last _ hBO (M.starSupp_mem hO z)).preimage continuous_subtypeVal
  set U' : FramedEmb Z := (U₂.mapHomeo E).inclusion (M.starSupp_subset hO z hR) hopen
  let Q : openCube n → openCube n := fun p =>
    ⟨(U₂.φ (Fin.last n) p).1, (U₂.φ (Fin.last n) p).2.1⟩
  have hU'Q : ∀ p, U'.φ (Fin.last n) p = U.φ (Fin.last n) (Q p) := fun p => Subtype.ext rfl
  have hQ : ∀ p (i : Fin m), cc h (Q p).1 i = ε' ⟨k + i, by omega⟩ * cc h p.1 i := by
    intro p i
    change (U₂.φ (Fin.last n) p).1 ⟨k + i, by simp only [Fin.val_last]; omega⟩ = _
    rw [hU₂]
    have := congrFun hp₀ i
    simp only [cc, Pi.zero_apply] at this
    simp only [this, zero_add, cc]
  refine ⟨U', ⟨fun p q t ht e => ?_, fun p q hq hp => ?_⟩, ?_, N₃, hN₃O, hN₃Z,
    φ₂.comp (φ₁.comp φ₃), hφ₃.trans (hφ₁.trans hφ₂), fun p => ?_⟩
  · rw [hU'Q, hU'Q]
    refine hU.1 (Q p) (Q q) t ht (funext fun i => ?_)
    rw [Pi.smul_apply, hQ, hQ, congrFun e i, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rw [hU'Q, hU'Q]
    refine hU.2 (Q p) (Q q) (funext fun i => ?_) fun h0 => hp (funext fun i => ?_)
    · rw [hQ, congrFun hq i, Pi.zero_apply, mul_zero]
    · have := congrFun h0 i
      rw [hQ, Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left (hε' _).1.ne'
  · rw [hU'Q, ← hpz]
    congr 1
    apply Subtype.ext
    change (U₂.φ (Fin.last n) _).1 = p₀.1
    rw [hU₂]
    funext i
    simp
  · change φ₂ (φ₁ (φ₃ _)) = _
    rw [hc₃, hc₁, hc₂]
    rfl

end BoxStep

/-! ### Tame charts from radial box charts -/

section Assembly

variable {I : Type*} {f : Z (Fin.last n) → I}

/-- The section `𝕀ᵐ → 𝕀ⁿ = 𝕀ᵏ × 𝕀ᵐ` through `0` in the cube coordinates. -/
def coneSec {k m : ℕ} (h : k + m = n) (q : openCube m) : openCube n :=
  ⟨fun j => if hj : k ≤ j.1 then q.1 ⟨j.1 - k, by omega⟩ else 0, fun j => by
    by_cases hj : k ≤ j.1
    · simp only [hj, ↓reduceDIte]; exact q.2 _
    · simp only [hj, ↓reduceDIte]; norm_num⟩

lemma continuous_coneSec {k m : ℕ} (h : k + m = n) : Continuous (coneSec h) :=
  Continuous.subtype_mk (continuous_pi fun j => by
    by_cases hj : k ≤ j.1
    · simp only [hj, ↓reduceDIte]; exact (continuous_apply _).comp continuous_subtypeVal
    · simp only [hj, ↓reduceDIte]; exact continuous_const) _

lemma cc_coneSec {k m : ℕ} (h : k + m = n) (q : openCube m) : cc h (coneSec h q).1 = q.1 :=
  funext fun i => by
    simp only [cc, coneSec, show k ≤ k + i.1 by omega, ↓reduceDIte]
    exact congrArg q.1 (Fin.ext (by simp))

/-- **Radial box charts with refining meshes are tame framed conical charts.**  The model is the
ray stratification (`rayStrat`) of `f` along the section `coneSec`; it has the strata of `f` along
the chart (`rayStrat_eq_iff`), so constancy on strata and conservativity hold, the refining mesh
refines the model through the cell tracking, the link is posetal by pulling back `f` along the
section, and tame by `hasTameLinks`. -/
theorem tameFramedConicalAt_of_radial [Fact (IsEntrAntisymm f)] (M : NMesh n)
    (hO : M.IsOpenTower) (hR : M.Refines Z f) (z : M.TopSp) {k m : ℕ} (h : k + m = n)
    (U : FramedEmb Z) (hU : IsRadialChart f h U) (p₀ : openCube n)
    (hp₀ : ∀ j : Fin n, k ≤ j.val → p₀.1 j = 0) (hpz : U.φ _ p₀ = M.zHomeo hR.supp z)
    (N : NMesh n) (hNO : N.IsOpenTower)
    (hNZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ cubes n k)
    (φ : (ETrsGen N (N.hasEntrBundlesOpen hNO)).top →o (ETrsGen M (M.hasEntrBundlesOpen hO)).top)
    (hφ : (ETrsGen N (N.hasEntrBundlesOpen hNO)).toSnoc.IsLowerEmbOver
      (ETrsGen M (M.hasEntrBundlesOpen hO)).toSnoc OrderHom.id φ)
    (hc : ∀ p, φ (cellOf N _ ((N.zHomeo hNZ).symm p)) =
      cellOf M _ ((M.zHomeo hR.supp).symm (U.φ _ p))) :
    M.TameFramedConicalAt hO hR z := by
  classical
  let G : (Fin m → ℝ) → I := fun q =>
    if hq : q ∈ openCube m then f (U.φ _ (coneSec h ⟨q, hq⟩)) else f (U.φ _ p₀)
  let g := rayStrat 0 1 G
  have hGs : ∀ q : openCube m, G q.1 = f (U.φ _ (coneSec h q)) := fun q => by
    simp only [G, q.2, ↓reduceDIte]
  have hG : ∀ p : openCube n, G (cc h p.1) = f (U.φ _ p) := fun p => by
    have hp : cc h p.1 ∈ openCube m := fun i => p.2 _
    rw [hGs ⟨_, hp⟩]
    exact hU.1 p _ 1 one_pos (by rw [cc_coneSec, one_smul])
  have hmem : ∀ q : Fin m → ℝ, ‖q‖ < 1 → (0 : Fin m → ℝ) + (1 : ℝ) • q ∈ openCube m :=
    fun q hq => by rw [zero_add, one_smul]; exact mem_openCube_iff_norm.2 hq
  have hray : ∀ v ∈ openCube m, ∀ l : ℝ, 0 < l → l ≤ 1 →
      (0 : Fin m → ℝ) + l • (v - 0) ∈ openCube m ∧ G (0 + l • (v - 0)) = G v := by
    intro v hv l hl0 hl1
    rw [sub_zero, zero_add]
    have hlv : l • v ∈ openCube m := by
      refine mem_openCube_iff_norm.2 (lt_of_le_of_lt ?_ (mem_openCube_iff_norm.1 hv))
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hl1
    refine ⟨hlv, ?_⟩
    rw [hGs ⟨_, hlv⟩, hGs ⟨_, hv⟩]
    exact hU.1 _ _ l hl0 (by rw [cc_coneSec, cc_coneSec])
  have hown : ∀ v ∈ openCube m, G v = G 0 → v = 0 := by
    intro v hv hv0
    by_contra hne
    have h0 : (0 : Fin m → ℝ) ∈ openCube m := fun _ => by norm_num
    rw [hGs ⟨_, hv⟩, hGs ⟨_, h0⟩] at hv0
    exact hU.2 _ _ (cc_coneSec h ⟨_, h0⟩) (by rw [cc_coneSec]; exact hne) hv0
  have key : ∀ p q : openCube n,
      coneLabel k m h g p = coneLabel k m h g q ↔ f (U.φ _ p) = f (U.φ _ q) := by
    intro p q
    have e := rayStrat_eq_iff one_pos hmem hray hown (p := cc h p.1) (q := cc h q.1)
      (mem_openCube_iff_norm.1 fun i => p.2 _) (mem_openCube_iff_norm.1 fun i => q.2 _)
    rw [zero_add, one_smul, zero_add, one_smul, hG, hG] at e
    exact e
  have hNR : N.Refines (cubes n) (coneLabel k m h g) := by
    refine ⟨hNZ, fun x y hxy => ?_⟩
    have h₁ := (cellOf_eq_iff_rel N (N.hasEntrBundlesOpen hNO) hNZ x y).2 hxy
    have h₂ := congrArg φ h₁
    rw [hc, hc] at h₂
    exact (key x y).2 (hR.le ((cellOf_eq_iff_rel M (M.hasEntrBundlesOpen hO) hR.supp _ _).1 h₂))
  have hanti : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1) := by
    refine isEntrAntisymm_of_iff (h := f ∘ U.φ _ ∘ coneSec h) (fun a b => ?_)
      (isEntrAntisymm_comp Fact.out (U.isOpenEmbedding.continuous.comp (continuous_coneSec h)))
    have e := key (coneSec h a) (coneSec h b)
    change g (cc h (coneSec h a).1) = g (cc h (coneSec h b).1) ↔ _ at e
    rwa [cc_coneSec, cc_coneSec] at e
  exact ⟨k, m, h, Set (Fin m → ℝ), g, U, isConeStrat_rayStrat 0 1 G, fun p q e => (key p q).1 e,
    fun p q _ e => (key p q).2 e, ⟨p₀, hp₀, hpz⟩, hanti,
    hasTameLinks k m n h _ g (isConeStrat_rayStrat 0 1 G) ⟨N, hNO, hNR⟩, N, hNO, hNR, φ, hφ, hc⟩

/-- **Framed conicality is tame** (MD arXiv:2208.13758, Rmk. 2.1.9, for open meshes): at a point
of a posetal stratification `f` refined by an open mesh `M`, a framed conical neighbourhood (MD
Defn. 2.1.3) can be replaced by a tame one with respect to `M`.  The chart is radial
(`isRadialChart_of_cone`), becomes increasing after a reflection of the cube
(`FramedEmb.exists_isIncr_reflect`), shrinks to a radial box chart carrying a refining mesh
(`exists_radialBoxChart`), and is then tame (`tameFramedConicalAt_of_radial`). -/
theorem tameFramedConicalAt_of_framedConicalAt [Fact (IsEntrAntisymm f)] (M : NMesh n)
    (hO : M.IsOpenTower) (hR : M.Refines Z f) (z : M.TopSp)
    (hz : FramedConicalAt Z f (M.zHomeo hR.supp z)) : M.TameFramedConicalAt hO hR z := by
  obtain ⟨k, m, h, J, g, U, hg, hs, hcons, p₀, hp₀, hpz⟩ := hz
  have hZo := isOpen_supp_last M hO hR.supp
  have hU := isRadialChart_of_cone h hg U hs hcons
  obtain ⟨s, hsg, hI⟩ := U.exists_isIncr_reflect hZo
  set p₁ := reflHomeo hsg p₀
  have hp₁ : cc h p₁.1 = 0 := funext fun i => by
    change s _ * p₀.1 ⟨k + i, by omega⟩ = 0
    rw [hp₀ _ (by simp), mul_zero]
  have hpz' : (U.reflect hsg).φ _ p₁ = M.zHomeo hR.supp z := by
    have e : (⟨refl s le_rfl p₁.1, refl_mem_openCube hsg le_rfl p₁.2⟩ : openCube n) = p₀ :=
      Subtype.ext (refl_refl hsg _ _)
    change U.φ (Fin.last n) ⟨refl s le_rfl p₁.1, refl_mem_openCube hsg le_rfl p₁.2⟩ = _
    rw [e, hpz]
  obtain ⟨U', hU'r, hU'z, N, hNO, hNZ, φ, hφ, hc⟩ :=
    exists_radialBoxChart M hO hR z h _ hI (hU.reflect hsg) p₁ hp₁ hpz'
  exact tameFramedConicalAt_of_radial M hO hR z h U' hU'r _ (fun _ _ => rfl) hU'z N hNO hNZ φ hφ hc

/-- **Framed conical points are tame framed conical** with respect to every open refining mesh
(MD arXiv:2208.13758, Rmk. 2.1.9, open case). -/
theorem isTameFramedConicalAt_of_framedConicalAt [Fact (IsEntrAntisymm f)] (M : NMesh n)
    (hO : M.IsOpenTower) (hR : M.Refines Z f) (z : Z (Fin.last n))
    (hz : FramedConicalAt Z f z) : IsTameFramedConicalAt Z f z := by
  refine ⟨M, hO, hR, M.tameFramedConicalAt_of_framedConicalAt hO hR _ ?_⟩
  rwa [Homeomorph.apply_symm_apply]

/-- **Plain and tame framed conicality agree** for posetal stratifications with an open refining
mesh (MD arXiv:2208.13758, Rmk. 2.1.9, open case). -/
theorem framedConicalAt_iff_isTameFramedConicalAt [Fact (IsEntrAntisymm f)] (M : NMesh n)
    (hO : M.IsOpenTower) (hR : M.Refines Z f) (z : Z (Fin.last n)) :
    FramedConicalAt Z f z ↔ IsTameFramedConicalAt Z f z := by
  refine ⟨M.isTameFramedConicalAt_of_framedConicalAt hO hR z, fun ⟨M', hO', hR', h⟩ => ?_⟩
  have := h.framedConicalAt
  rwa [Homeomorph.apply_symm_apply] at this

/-- **Combinatorial manifold diagrams are exactly the framed conical stratifications** (MD
arXiv:2208.13758, Thm. 2.3.3, open case, with MD's framed conicality, Defn. 2.1.3): for a
normalized stratified truss `N` of a posetal `f` with respect to open meshes,
`N.IsCombMDiag ↔ ∀ z, FramedConicalAt Z f z`. -/
theorem IsNormalizedOf.isCombMDiag_iff_framedConicalAt {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I : Type u} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)} (hN : IsNormalizedOf True Z f N) :
    N.IsCombMDiag ↔ ∀ z, FramedConicalAt Z f z := by
  rw [hN.isCombMDiag_iff]
  obtain ⟨-, -, M, -, hR, -, hMo, -⟩ := hN
  exact forall_congr' fun z => (M.framedConicalAt_iff_isTameFramedConicalAt (hMo trivial) hR z).symm

end Assembly

end NMesh

end FCT.Mesh
