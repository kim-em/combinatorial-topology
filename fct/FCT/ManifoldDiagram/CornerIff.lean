module

public import FCT.ManifoldDiagram.CornerChart

/-!
# MD Thm. 2.3.8: compact combinatorial manifold diagrams are the compact framed conical ones

MD arXiv:2208.13758, Thm. 2.3.8, with MD's compact framed conicality (Defn. 2.1.11), for
normalized stratified trusses of posetal stratifications with respect to closed meshes.  The
remaining step is the compact form of Rmk. 2.1.9 for the increasing radial corner charts of
`CornerTame` (`RadialCornerTame`).

* `MeshFamily.not_closed_of_isOpen_supp`, `MeshTower.isOpenTower_of_isOpen_flatFib`,
  `NMesh.isOpenTower_of_cubes`: bundle meshes on open cubes are open; `NMesh.Refines.of_le`.
* **`NMesh.exists_fibre_cornerCubes`**: the fibre of a bundle mesh on a corner cube over `0` in
  the first coordinate (the corner form of `exists_fibre_cubes`), and
  **`NMesh.exists_link_of_cornerModel`**: a bundle mesh refining `𝕀^σ × cone(g)` slices to an open
  mesh refining `g` (the link is tame).
* `cornerConeSec` and **`NMesh.compactTameFramedConicalAt_of_radial`**: a radial corner box chart
  with a refining mesh (`exists_cornerBoxChart`) is compact tame, with the ray stratification as
  model (the corner form of `tameFramedConicalAt_of_radial`).
* **`IsClosedNormalizedOf.radialCornerTame`**, `IsClosedNormalizedOf.compactTameFramedConicalAt`,
  and **`IsClosedNormalizedOf.isCompactCombMDiag_iff_compactFramedConicalAt`**:
  `N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z`, with no added hypothesis.
-/

@[expose] public section

noncomputable section

open Set Topology Filter FCT.Truss Set.Notation

universe u v

namespace FCT.Mesh

/-! ### Open fibres give open towers -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- **A fibre with open support has open ends.** -/
lemma not_closed_of_isOpen_supp (F : MeshFamily σ) (b : B) (h : IsOpen (F.supp b)) :
    ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b) := by
  constructor
  · intro hc
    have hlo : F.lo b ∈ F.supp b := by
      refine ⟨Or.inr ⟨hc, rfl⟩, ?_⟩
      rcases (F.lo_le_hi b).lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨(F.closed_of_eq b h').2, h'⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h _ hlo
    have hm := (hball (show F.lo b - ε / 2 ∈ Metric.ball (F.lo b) ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    rcases hm with hm | ⟨-, hm⟩ <;> linarith
  · intro hc
    have hhi : F.hi b ∈ F.supp b := by
      refine ⟨?_, Or.inr ⟨hc, rfl⟩⟩
      rcases (F.lo_le_hi b).lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨(F.closed_of_eq b h').1, h'.symm⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h _ hhi
    have hm := (hball (show F.hi b + ε / 2 ∈ Metric.ball (F.hi b) ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).2
    rcases hm with hm | ⟨-, hm⟩ <;> linarith

end MeshFamily

namespace MeshTower

/-- **Bundle towers whose stages have open fibres are open.** -/
theorem isOpenTower_of_isOpen_flatFib : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → M.IsBundleTower →
    (∀ k, k < n → ∀ x, M.Mem k x → IsOpen (M.flatFib k x)) → M.IsOpenTower
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, h =>
    ⟨⟨hF, fun b => F.not_closed_of_isOpen_supp b (by
      have := h 0 (by omega) (b, Fin.elim0) (mem_zero _ _)
      rwa [flatFib_cons_zero] at this)⟩,
      isOpenTower_of_isOpen_flatFib T hT fun k hk x hx => by
        have := h (k + 1) (by omega) (x.1.1.1, Fin.cons x.1.1.2 x.2)
          ((mem_cons F T k _ _ _).2 ⟨x.1.2, hx⟩)
        rwa [flatFib_cons_succ] at this⟩

end MeshTower

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **Meshes on open cubes are open**: bundle meshes whose supports are the open cubes are open
towers. -/
theorem isOpenTower_of_cubes {N : NMesh n} (hB : N.IsBundleTower)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ cubes n k) :
    N.IsOpenTower := by
  refine isOpenTower_of_isOpen_flatFib N hB fun k hk x hx => ?_
  obtain ⟨⟨⟩, v⟩ := x
  have hv : v ∈ openCube k := (hN ⟨k, by omega⟩ v).1 hx
  have e : N.flatFib k ((), v) = Ioo (-1 : ℝ) 1 := by
    ext a
    change N.Mem (k + 1) ((), Fin.snoc v a) ↔ _
    rw [hN ⟨k + 1, by omega⟩]
    constructor
    · intro h
      simpa using h (Fin.last k)
    · intro ha i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simpa using ha
      · simpa using hv l
  rw [e]
  exact isOpen_Ioo

/-- Refinement of a relabelled stratification on the same supports. -/
theorem Refines.of_le {M : NMesh n} {Z Z' : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I I' : Type*}
    {f : Z (Fin.last n) → I} {f' : Z' (Fin.last n) → I'} (hR : M.Refines Z f)
    (hZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z' k)
    (hf : ∀ (x y : Z' (Fin.last n)) (hx : x.1 ∈ Z (Fin.last n)) (hy : y.1 ∈ Z (Fin.last n)),
      f ⟨x.1, hx⟩ = f ⟨y.1, hy⟩ → f' x = f' y) : M.Refines Z' f' := by
  refine ⟨hZ, fun x y hxy => ?_⟩
  rcases hxy with rfl | h
  · rfl
  have hx := (hR.supp _ _).1 ((hZ _ _).2 x.2)
  have hy := (hR.supp _ _).1 ((hZ _ _).2 y.2)
  exact hf x y hx hy (hR.le (Or.inr h))

/-! ### Fibres of corner meshes and tame links -/

lemma cons_zero_mem_cornerCube_iff {σ : Fin (n + 1) → Corner} {j : ℕ} (hj : j ≤ n)
    (w : Fin j → ℝ) :
    (Fin.cons 0 w : Fin (j + 1) → ℝ) ∈ cornerCube (Corner.restr σ ⟨j + 1, by omega⟩) ↔
      w ∈ cornerCube (Corner.restr (Fin.tail σ) ⟨j, by omega⟩) := by
  constructor
  · intro h i
    have := h i.succ
    change (Fin.cons 0 w : Fin (j + 1) → ℝ) i.succ ∈ _ at this
    rw [Fin.cons_succ] at this
    exact this
  · intro h i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.cons_zero]
      exact Corner.zero_mem_interval _
    · simp only [Fin.cons_succ]
      exact h l

/-- **The fibre of a bundle mesh on a corner cube over the centre of the first coordinate**: the
inductive pullback of the upper levels to the point `0` of the bottom corner interval is a bundle
mesh with singular limits on the corner cube of the remaining corner types, refining
`w ↦ f (0, w)` (the corner analogue of `exists_fibre_cubes`). -/
theorem exists_fibre_cornerCubes {σ : Fin (n + 1) → Corner} (N : NMesh (n + 1))
    (hB : N.IsBundleTower) (hL : N.HasSingularLimits) {J : Type*}
    {f : cornerCube (Corner.restr σ (Fin.last (n + 1))) → J}
    (hR : N.Refines (fun j => cornerCube (Corner.restr σ j)) f) :
    ∃ N' : NMesh n, N'.IsBundleTower ∧ N'.HasSingularLimits ∧
      N'.Refines (fun j => cornerCube (Corner.restr (Fin.tail σ) j))
        (fun w => f ⟨Fin.cons 0 w.1, (cons_zero_mem_cornerCube_iff le_rfl w.1).2 w.2⟩) := by
  obtain ⟨F, T⟩ := N
  have hm : ∀ (j : Fin (n + 1)) (w : Fin j → ℝ),
      (∃ h : ((), (0 : ℝ)) ∈ F.total, T.Mem j (⟨((), 0), h⟩, w)) ↔
        w ∈ cornerCube (Corner.restr (Fin.tail σ) j) := by
    intro j w
    have e := hR.supp j.succ (Fin.cons 0 w)
    simp only [Fin.val_succ] at e
    change (∃ h : ((), (Fin.cons 0 w : Fin (j + 1) → ℝ) 0) ∈ F.total,
      T.Mem j (⟨((), (Fin.cons 0 w : Fin (j + 1) → ℝ) 0), h⟩,
        (Fin.tail (Fin.cons 0 w : Fin (j + 1) → ℝ) : Fin j → ℝ))) ↔ _ at e
    simp only [Fin.cons_zero, Fin.tail_cons] at e
    exact e.trans (cons_zero_mem_cornerCube_iff (Nat.lt_succ_iff.1 j.2) w)
  obtain ⟨h0, -⟩ := (hm 0 Fin.elim0).2 (fun i => i.elim0)
  let G : PUnit.{1} → F.total := fun _ => ⟨((), 0), h0⟩
  have hG : Continuous G := continuous_const
  have hσ : ∀ b', F.tot (G b') = (fun _ : PUnit.{1} => F.tot (G PUnit.unit)) (pointStrat b') :=
    fun _ => rfl
  obtain ⟨hB', hL'⟩ := isBundleTower_pull T hB.2 hL.2 hG (g := fun _ => F.tot (G PUnit.unit)) hσ
  refine ⟨T.pull hG (g := fun _ => F.tot (G PUnit.unit)) hσ, hB', hL', ⟨fun j w => ?_,
    fun x y hxy => ?_⟩⟩
  · rw [mem_pull, ← hm]
    exact ⟨fun h => ⟨h0, h⟩, fun ⟨_, h⟩ => h⟩
  · rcases hxy with rfl | h
    · rfl
    refine hR.le (Or.inr ?_)
    change ∃ (hx : ((), (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) 0) ∈ F.total)
      (hy : ((), (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) 0) ∈ F.total),
      T.Rel n (⟨((), (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) 0), hx⟩,
          (Fin.tail (Fin.cons 0 x.1 : Fin (n + 1) → ℝ) : Fin n → ℝ))
        (⟨((), (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) 0), hy⟩,
          (Fin.tail (Fin.cons 0 y.1 : Fin (n + 1) → ℝ) : Fin n → ℝ))
    simp only [Fin.cons_zero, Fin.tail_cons]
    exact ⟨h0, h0, rel_pull T hG (g := fun _ => F.tot (G PUnit.unit)) hσ n _ _ h⟩

/-- **Links of corner models with refining bundle meshes are tame** (MD arXiv:2208.13758,
Lemma 2.3.1 (1), proof, compact case): a bundle mesh with singular limits refining
`𝕀^σ × cone(g)` on the corner cube restricts, fibre by fibre over `0` in the corner coordinates
(`exists_fibre_cornerCubes`), to a mesh on the open cube refining `g`, which is open since its
supports are. -/
theorem exists_link_of_cornerModel {m : ℕ} {J : Type*} (g : (Fin m → ℝ) → Option J) :
    ∀ (k n : ℕ) (σ : Fin n → Corner) (h : k + m = n), (∀ j : Fin n, k ≤ j.val → σ j = .mid) →
    ∀ P : NMesh n, P.IsBundleTower → P.HasSingularLimits →
      P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g) →
      ∃ N₀ : NMesh m, N₀.IsOpenTower ∧ N₀.Refines (cubes m) (fun v => g v.1)
  | 0, n, σ, h, hσ, P, hB, _, hR => by
    obtain rfl : n = m := by omega
    have hcube : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ),
        v ∈ cornerCube (Corner.restr σ j) ↔ v ∈ cubes n j := by
      intro j v
      refine forall_congr' fun i => ?_
      change v i ∈ (σ _).interval ↔ _
      rw [hσ _ (Nat.zero_le _)]
      rfl
    have hZ : ∀ (j : Fin (n + 1)) (v : Fin j → ℝ), P.Mem j ((), v) ↔ v ∈ cubes n j :=
      fun j v => (hR.supp j v).trans (hcube j v)
    refine ⟨P, isOpenTower_of_cubes hB hZ, hR.of_le hZ fun x y hx hy e => ?_⟩
    have e' : ∀ (w : Fin n → ℝ) (hw : w ∈ cornerCube (Corner.restr σ (Fin.last n))),
        cornerConeLabel (σ := σ) 0 n h g ⟨w, hw⟩ = g w := fun w hw =>
      congrArg g (funext fun i => congrArg w (Fin.ext (Nat.zero_add _)))
    rw [e', e'] at e
    exact e
  | k + 1, n, σ, h, hσ, P, hB, hL, hR => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨k + m, by omega⟩
    obtain ⟨P', hB', hL', hR'⟩ := exists_fibre_cornerCubes P hB hL hR
    refine exists_link_of_cornerModel g k n' (Fin.tail σ) (by omega)
      (fun j hj => hσ j.succ (by simp only [Fin.val_succ]; omega)) P' hB' hL' ?_
    refine hR'.of_le hR'.supp fun x y hx hy e => ?_
    have e' : ∀ w : cornerCube (Corner.restr (Fin.tail σ) (Fin.last n')),
        cornerConeLabel (σ := σ) (k + 1) m h g
          ⟨Fin.cons 0 w.1, (cons_zero_mem_cornerCube_iff le_rfl w.1).2 w.2⟩ =
        cornerConeLabel (σ := Fin.tail σ) k m (by omega) g w := fun w =>
      congrArg g (funext fun i => by
        change (Fin.cons 0 w.1 : Fin (n' + 1) → ℝ) ⟨k + 1 + i, _⟩ = _
        rw [show (⟨k + 1 + i, by omega⟩ : Fin (n' + 1)) = Fin.succ ⟨k + i, by omega⟩ from
          Fin.ext (by simp only [Fin.val_succ]; omega), Fin.cons_succ])
    have := e
    change cornerConeLabel (σ := σ) (k + 1) m h g _ = cornerConeLabel (σ := σ) (k + 1) m h g _
      at this
    rw [e', e'] at this
    exact this

/-! ### Tame charts from corner box charts -/

section Assembly

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*} {f : Z (Fin.last n) → I}

/-- The section `𝕀ᵐ → 𝕀^σ` through `p₀` in the corner coordinates. -/
def cornerConeSec {k m : ℕ} (h : k + m = n) {σ : Fin n → Corner}
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) (p₀ : cornerCube (Corner.restr σ (Fin.last n)))
    (q : openCube m) : cornerCube (Corner.restr σ (Fin.last n)) :=
  ⟨fun j => if hj : k ≤ j.1 then q.1 ⟨j.1 - k, by omega⟩ else p₀.1 j, fun j => by
    by_cases hj : k ≤ j.1
    · change (if hj : k ≤ j.1 then q.1 ⟨j.1 - k, by omega⟩ else p₀.1 j) ∈ (σ j).interval
      simp only [hj, ↓reduceDIte]
      rw [hσ j hj]
      exact q.2 _
    · change (if hj : k ≤ j.1 then q.1 ⟨j.1 - k, by omega⟩ else p₀.1 j) ∈ (σ j).interval
      simp only [hj, ↓reduceDIte]
      exact p₀.2 j⟩

lemma continuous_cornerConeSec {k m : ℕ} (h : k + m = n) {σ : Fin n → Corner}
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) (p₀ : cornerCube (Corner.restr σ (Fin.last n))) :
    Continuous (cornerConeSec h hσ p₀) :=
  Continuous.subtype_mk (continuous_pi fun j => by
    by_cases hj : k ≤ j.1
    · simp only [hj, ↓reduceDIte]; exact (continuous_apply _).comp continuous_subtypeVal
    · simp only [hj, ↓reduceDIte]; exact continuous_const) _

lemma cc_cornerConeSec {k m : ℕ} (h : k + m = n) {σ : Fin n → Corner}
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) (p₀ : cornerCube (Corner.restr σ (Fin.last n)))
    (q : openCube m) : cc h (cornerConeSec h hσ p₀ q).1 = q.1 :=
  funext fun i => by
    simp only [cc, cornerConeSec, show k ≤ k + i.1 by omega, ↓reduceDIte]
    exact congrArg q.1 (Fin.ext (by simp))

lemma cc_mem_openCube {k m : ℕ} (h : k + m = n) {σ : Fin n → Corner}
    (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid) (p : cornerCube (Corner.restr σ (Fin.last n))) :
    cc h p.1 ∈ openCube m := fun i => by
  have := p.2 ⟨k + i, by simp only [Fin.val_last]; omega⟩
  change p.1 _ ∈ (σ ⟨k + i, by omega⟩).interval at this
  rw [hσ _ (by simp)] at this
  exact this

/-- **Radial corner box charts with refining meshes are compact tame framed conical charts**
(the corner form of `tameFramedConicalAt_of_radial`).  The model is the ray stratification
(`rayStrat`) of `f` along the section `cornerConeSec`; it has the strata of `f` along the chart, so
constancy on strata and conservativity hold, the refining mesh refines the model through the cell
tracking, the link is posetal by pulling back `f` along the section, and tame by slicing the
refining mesh (`exists_link_of_cornerModel`). -/
theorem compactTameFramedConicalAt_of_radial [Fact (IsEntrAntisymm f)] (M : NMesh n)
    (hMB : M.IsBundleTower) (hM : M.HasEntrBundles) (hR : M.Refines Z f) {k m : ℕ}
    (h : k + m = n) (σ : Fin n → Corner) (hσ : ∀ j : Fin n, k ≤ j.val → σ j = .mid)
    (U : FramedCornerEmb Z σ) (hU : FramedCornerEmb.IsCornerRadialChart f h U)
    (p₀ : cornerCube (Corner.restr σ (Fin.last n))) (hp₀ : cc h p₀.1 = 0)
    (hpc : ∀ j : Fin n, σ j ≠ .mid → p₀.1 j ∉ Ioo (-1 : ℝ) 1) (z : Z (Fin.last n))
    (hpz : U.φ _ p₀ = z) (P : NMesh n) (hPB : P.IsBundleTower) (hPL : P.HasSingularLimits)
    (hP : P.HasEntrBundles)
    (hPZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), P.Mem k ((), v) ↔ v ∈ cornerCube (Corner.restr σ k))
    (φ : (ETrsGen P hP).top →o (ETrsGen M hM).top)
    (hφ : (ETrsGen P hP).toSnoc.IsLowerEmbOver (ETrsGen M hM).toSnoc OrderHom.id φ)
    (hc : ∀ v, φ (cellOf P hP ((P.zHomeo hPZ).symm v)) =
      cellOf M hM ((M.zHomeo hR.supp).symm (U.φ _ v))) :
    CompactTameFramedConicalAt Z f z := by
  classical
  set sec := cornerConeSec h hσ p₀
  let G : (Fin m → ℝ) → I := fun q =>
    if hq : q ∈ openCube m then f (U.φ _ (sec ⟨q, hq⟩)) else f (U.φ _ p₀)
  let g := rayStrat 0 1 G
  have hGs : ∀ q : openCube m, G q.1 = f (U.φ _ (sec q)) := fun q => by
    simp only [G, q.2, ↓reduceDIte]
  have hG : ∀ p : cornerCube (Corner.restr σ (Fin.last n)), G (cc h p.1) = f (U.φ _ p) :=
      fun p => by
    rw [hGs ⟨_, cc_mem_openCube h hσ p⟩]
    exact hU.1 p _ 1 one_pos (by rw [cc_cornerConeSec, one_smul])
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
    exact hU.1 _ _ l hl0 (by rw [cc_cornerConeSec, cc_cornerConeSec])
  have hown : ∀ v ∈ openCube m, G v = G 0 → v = 0 := by
    intro v hv hv0
    by_contra hne
    have h0 : (0 : Fin m → ℝ) ∈ openCube m := fun _ => by norm_num
    rw [hGs ⟨_, hv⟩, hGs ⟨_, h0⟩] at hv0
    exact hU.2 _ _ (cc_cornerConeSec h hσ p₀ ⟨_, h0⟩) (by rw [cc_cornerConeSec]; exact hne) hv0
  have key : ∀ p q : cornerCube (Corner.restr σ (Fin.last n)),
      cornerConeLabel k m h g p = cornerConeLabel k m h g q ↔ f (U.φ _ p) = f (U.φ _ q) := by
    intro p q
    have e := rayStrat_eq_iff one_pos hmem hray hown (p := cc h p.1) (q := cc h q.1)
      (mem_openCube_iff_norm.1 (cc_mem_openCube h hσ p))
      (mem_openCube_iff_norm.1 (cc_mem_openCube h hσ q))
    rw [zero_add, one_smul, zero_add, one_smul, hG, hG] at e
    exact e
  have hNR : P.Refines (fun j => cornerCube (Corner.restr σ j)) (cornerConeLabel k m h g) := by
    refine ⟨hPZ, fun x y hxy => ?_⟩
    have h₁ := (cellOf_eq_iff_rel P hP hPZ x y).2 hxy
    have h₂ := congrArg φ h₁
    rw [hc, hc] at h₂
    exact (key x y).2 (hR.le ((cellOf_eq_iff_rel M hM hR.supp _ _).1 h₂))
  have hanti : IsEntrAntisymm (fun v : cubes m (Fin.last m) => g v.1) := by
    refine isEntrAntisymm_of_iff (h := f ∘ U.φ _ ∘ sec) (fun a b => ?_)
      (isEntrAntisymm_comp Fact.out (U.isOpenEmbedding.continuous.comp
        (continuous_cornerConeSec h hσ p₀)))
    have e := key (sec a) (sec b)
    change g (cc h (sec a).1) = g (cc h (sec b).1) ↔ _ at e
    rwa [cc_cornerConeSec, cc_cornerConeSec] at e
  have hp₀' : ∀ j : Fin n, k ≤ j.val → p₀.1 j = 0 := fun j hj => by
    have := congrFun hp₀ ⟨j.val - k, by omega⟩
    simp only [cc, Pi.zero_apply] at this
    rw [← this]
    exact congrArg p₀.1 (Fin.ext (by simp only; omega))
  obtain ⟨N₀, hN₀O, hN₀R⟩ := exists_link_of_cornerModel g k n σ h hσ P hPB hPL hNR
  exact ⟨k, m, h, σ, Set (Fin m → ℝ), g, U, hσ, isConeStrat_rayStrat 0 1 G,
    fun p q e => (key p q).1 e, fun p q _ e => (key p q).2 e, ⟨p₀, hp₀', hpc, hpz⟩, hanti,
    ⟨N₀, hN₀O, hN₀R⟩, M, hMB, hM, hR, P, hPB, hPL, hP, hNR, φ, hφ, hc⟩

variable [Fact (IsEntrAntisymm f)]

/-- **Increasing radial corner charts at corner points are tame** for closed normalized
stratifications (MD arXiv:2208.13758, Rmk. 2.1.9, compact case): shrink the chart to a corner box
chart with a refining mesh (`exists_cornerBoxChart`) and take the ray model
(`compactTameFramedConicalAt_of_radial`). -/
theorem IsClosedNormalizedOf.radialCornerTame
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsClosedNormalizedOf Z f N) : RadialCornerTame Z f := by
  obtain ⟨-, -, M, hM, hR, hMB, hC, -⟩ := hN
  intro z k m h σ U hσ hU hI p hp0 hpc hpz
  obtain ⟨U', hU', p', hp'0, hp'c, hp'z, P, hPB, hPL, hP, hPZ, φ, hφ, hc⟩ :=
    exists_cornerBoxChart M hC hM hR h hσ U hU hI p hp0 hpc
  exact compactTameFramedConicalAt_of_radial M hMB hM hR h σ hσ U' hU' p' hp'0 hp'c z
    (hp'z.trans hpz) P hPB hPL hP hPZ φ hφ hc

/-- **Compact framed conical points are compact tame framed conical** for closed normalized
stratifications (MD arXiv:2208.13758, Rmk. 2.1.9, compact case). -/
theorem IsClosedNormalizedOf.compactTameFramedConicalAt
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsClosedNormalizedOf Z f N) {z : Z (Fin.last n)} (hz : CompactFramedConicalAt Z f z) :
    CompactTameFramedConicalAt Z f z :=
  compactTameFramedConicalAt_of_radialCornerTame hN.radialCornerTame hz

/-- **MD Thm. 2.3.8** (MD arXiv:2208.13758, Thm. 2.3.8): for a normalized stratified truss `N` of
a posetal stratification `f` with respect to closed meshes, `N` is a compact combinatorial
manifold diagram if and only if `f` is compact framed conical at every point. -/
theorem IsClosedNormalizedOf.isCompactCombMDiag_iff_compactFramedConicalAt
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    (hN : IsClosedNormalizedOf Z f N) :
    N.IsCompactCombMDiag ↔ ∀ z, CompactFramedConicalAt Z f z :=
  hN.isCompactCombMDiag_iff_of_radialCornerTame hN.radialCornerTame

end Assembly

end NMesh

end FCT.Mesh
