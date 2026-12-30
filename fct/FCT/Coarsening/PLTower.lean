module

public import FCT.Coarsening.PLRatio
public import FCT.Coarsening.PLBridgeTwo
public import FCT.Mesh.GraphDisk

/-!
# Section towers and the flat framed Hauptvermutung in every dimension, compact supports

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.6 (flat framed
Hauptvermutung) without the homotopy, for compact supports and every `n`, reduced to a named
statement about the existence of corresponding section towers; `docs/ReferenceResults.md` row
DD26.

A **section tower** (`PLTower.SecTower`) on stagewise supports `Z k ⊆ ℝᵏ` gives, at each level
`k < n`, finitely many sections `σ k 0 ≤ ⋯ ≤ σ k (M k)`, piecewise linear on `Z k`, such that
`Z (k + 1)` is the region between the lowest and the highest; each `Z k` (`k < n`) is the polyhedron
of a finite geometric simplicial complex.  The **position** of a point (`PLTower.pc`) records, at
every level, how many sections lie strictly and weakly below its coordinate.

* **`PLTower.SecTower.exists_framedHomeo`**: two section towers with the same numbers of sections
  `M`, whose coincidences of consecutive sections are determined by the positions in the same way
  (`PLTower.Ties`), are related by a piecewise linear framed homeomorphism preserving positions.
  The stage maps are built level by level: over a base point `x` the fibre map takes `σ k j x` to
  `σ' k j (F x)`, interpolating with two constant slopes in each gap (`PLTower.lift`, the prism
  interpolation of FCT/Coarsening/PLPrism.lean).  The slopes exist because the gap lengths on the
  two sides are comparable piecewise linear functions on the polyhedron `Z k`
  (`PLRatio.exists_ratio`).
* **`NMesh.FlatFramedHauptvermutungCompact n`**: the flat framed Hauptvermutung for compact
  supports.  It holds for `n = 1` (`flatFramedHauptvermutungCompact_one`, from
  FCT/Coarsening/HauptOne.lean) and `n = 2` (`flatFramedHauptvermutungCompact_two`, from
  FCT/Coarsening/PLBridgeTwo.lean), and for every `n` (`NMesh.flatFramedHauptvermutungCompact`,
  FCT/Coarsening/PLMatch.lean).
* **`PLTower.SecTower.ties_of_pattern`**: the coincidences are tied once those of the source are
  determined by the positions and, at every level, the target sections over the image of a point
  under the stage map built so far coincide exactly where the source sections over the point do.
  This is the form in which target sections can be built level by level.
* **`PLTower.SectionBridge n`** (named Prop, proved for every `n` as `PLTower.sectionBridge`,
  FCT/Coarsening/PLMatch.lean): piecewise linear
  stratifications of compact supports with refining meshes, related by a framed stratified
  homeomorphism, carry section towers with tied coincidences whose positions determine the labels.
  **`PLTower.flatFramedHauptvermutungCompact_of_sectionBridge`**: it implies the Hauptvermutung
  for compact supports in dimension `n`.
-/

@[expose] public section

noncomputable section

open Set Function Finset

namespace FCT.Mesh.PLTower

open PLPrism FCT.Geometry

/-! ### Positions relative to finitely many sections -/

/-- The numbers of `g 0, …, g m` strictly and weakly below `t`. -/
def cnt (g : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℕ × ℕ :=
  (((range (m + 1)).filter fun i ↦ g i < t).card, ((range (m + 1)).filter fun i ↦ g i ≤ t).card)

lemma cnt_congr {g g' : ℕ → ℝ} {m : ℕ} {t t' : ℝ}
    (h : ∀ i ≤ m, (g i < t ↔ g' i < t') ∧ (g i ≤ t ↔ g' i ≤ t')) : cnt g m t = cnt g' m t' := by
  have hm : ∀ i ∈ range (m + 1), i ≤ m := fun i hi ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  unfold cnt
  rw [Finset.filter_congr fun i hi ↦ (h i (hm i hi)).1,
    Finset.filter_congr fun i hi ↦ (h i (hm i hi)).2]

/-- **The position of a point of `ℝᵏ`** relative to a family of sections: at each level `j < k`,
the counts of the sections over the projection to `ℝʲ` below the coordinate `j`. -/
def pc (σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ) (M : ℕ → ℕ) : (k : ℕ) → (Fin k → ℝ) → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, v => cnt (fun j ↦ σ k j (Fin.init v)) (M k) (v (Fin.last k)) :: pc σ M k (Fin.init v)

lemma pc_succ (σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ) (M : ℕ → ℕ) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    pc σ M (k + 1) v =
      cnt (fun j ↦ σ k j (Fin.init v)) (M k) (v (Fin.last k)) :: pc σ M k (Fin.init v) := rfl

/-! ### Piecewise linear maps into `ℝᵏ⁺¹` -/

section PLMaps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {S : Set E}

lemma _root_.TauCeti.IsPLOn.comp' {F' G' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [AddCommGroup G'] [Module ℝ G'] [TopologicalSpace G'] {g : F' → G'}
    {f : E → F'} {t : Set F'} (hg : TauCeti.IsPLOn g t) (hf : TauCeti.IsPLOn f S)
    (hst : MapsTo f S t) : TauCeti.IsPLOn (fun x ↦ g (f x)) S :=
  hg.comp hf hst

lemma isPLOn_init {k : ℕ} (S : Set (Fin (k + 1) → ℝ)) :
    TauCeti.IsPLOn (fun v : Fin (k + 1) → ℝ ↦ Fin.init v) S :=
  isPLOn_pi_fin fun i ↦ isPLOn_apply i.castSucc S

lemma isPLOn_last {k : ℕ} (S : Set (Fin (k + 1) → ℝ)) :
    TauCeti.IsPLOn (fun v : Fin (k + 1) → ℝ ↦ v (Fin.last k)) S :=
  isPLOn_apply _ S

lemma isPLOn_snoc {k : ℕ} {a : E → Fin k → ℝ} {b : E → ℝ} (ha : TauCeti.IsPLOn a S)
    (hb : TauCeti.IsPLOn b S) :
    TauCeti.IsPLOn (fun x ↦ (Fin.snoc (a x) (b x) : Fin (k + 1) → ℝ)) S := by
  refine isPLOn_pi_fin fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using hb
  · simpa only [Fin.snoc_castSucc] using (isPLOn_apply j univ).comp' ha (mapsTo_univ _ _)

end PLMaps

/-! ### The lift over one level -/

section Lift

variable {E : Type*} (X : Set E) (σ τ : ℕ → E → ℝ)

/-- The gap between consecutive sections. -/
def dl (σ : ℕ → E → ℝ) (j : ℕ) (x : E) : ℝ := σ (j + 1) x - σ j x

/-- Slopes `p.1 < p.2` bounding the ratio of the gaps `j` of `τ` and of `σ` on `X`. -/
def Good (j : ℕ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < p.2 ∧ ∀ x ∈ X, p.1 * dl σ j x ≤ dl τ j x ∧ dl τ j x ≤ p.2 * dl σ j x

open Classical in
/-- A choice of bounding slopes, when there are some. -/
def rp (j : ℕ) : ℝ × ℝ := if h : ∃ p, Good X σ τ j p then h.choose else (1, 2)

lemma good_rp {j : ℕ} (h : ∃ p, Good X σ τ j p) : Good X σ τ j (rp X σ τ j) := by
  simp only [rp, h, ↓reduceDIte]
  exact h.choose_spec

/-- The intermediate node in the gap `j`: the part of the gap traversed with the lower slope. -/
def av (j : ℕ) (x : E) : ℝ :=
  ((rp X σ τ j).2 * dl σ j x - dl τ j x) / ((rp X σ τ j).2 - (rp X σ τ j).1)

/-- The nodes `σ 0, σ 0 + av 0, σ 1, σ 1 + av 1, …`. -/
def node (i : ℕ) (x : E) : ℝ := σ (i / 2) x + if i % 2 = 1 then av X σ τ (i / 2) x else 0

/-- The slopes: the lower one, then the upper one, in each gap. -/
def rat (i : ℕ) : ℝ := if i % 2 = 0 then (rp X σ τ (i / 2)).1 else (rp X σ τ (i / 2)).2

/-- **The fibre map over `x`**: it takes `σ j x` to `τ j x` (`lift_sec`), with two constant
slopes in each gap. -/
def lift (m : ℕ) (x : E) (t : ℝ) : ℝ :=
  interp (2 * m) (fun i ↦ node X σ τ i x) (rat X σ τ) (τ 0 x) t

/-- The inverse fibre map. -/
def liftInv (m : ℕ) (x : E) (s : ℝ) : ℝ :=
  interp (2 * m) (tgt (fun i ↦ node X σ τ i x) (rat X σ τ) (τ 0 x)) (fun i ↦ (rat X σ τ i)⁻¹)
    (node X σ τ 0 x) s

variable {X σ τ} {m : ℕ}

lemma node_even (j : ℕ) (x : E) : node X σ τ (2 * j) x = σ j x := by
  simp [node, Nat.mul_mod_right, Nat.mul_div_cancel_left j two_pos]

lemma node_odd (j : ℕ) (x : E) : node X σ τ (2 * j + 1) x = σ j x + av X σ τ j x := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  simp only [node, h1, h2, ite_true]

lemma rat_even (j : ℕ) : rat X σ τ (2 * j) = (rp X σ τ j).1 := by
  have h1 : 2 * j / 2 = j := by omega
  have h2 : 2 * j % 2 = 0 := by omega
  simp only [rat, h1, h2, ite_true]

lemma rat_odd (j : ℕ) : rat X σ τ (2 * j + 1) = (rp X σ τ j).2 := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  simp only [rat, h1, h2, one_ne_zero, ite_false]

variable (hg : ∀ j < m, Good X σ τ j (rp X σ τ j))
include hg

lemma dl_nonneg {x : E} (hx : x ∈ X) {j : ℕ} (hj : j < m) : 0 ≤ dl σ j x := by
  obtain ⟨h1, h2, h3⟩ := hg j hj
  obtain ⟨h4, h5⟩ := h3 x hx
  nlinarith

lemma av_nonneg {x : E} (hx : x ∈ X) {j : ℕ} (hj : j < m) : 0 ≤ av X σ τ j x := by
  obtain ⟨_, h2, h3⟩ := hg j hj
  exact div_nonneg (by linarith [(h3 x hx).2]) (by linarith)

lemma av_le {x : E} (hx : x ∈ X) {j : ℕ} (hj : j < m) : av X σ τ j x ≤ dl σ j x := by
  obtain ⟨_, h2, h3⟩ := hg j hj
  rw [av, div_le_iff₀ (by linarith)]
  linarith [(h3 x hx).1]

lemma ordered {x : E} (hx : x ∈ X) : Ordered (2 * m) fun i ↦ node X σ τ i x := by
  intro i hi
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · show node X σ τ (2 * j) x ≤ node X σ τ (2 * j + 1) x
    rw [node_even, node_odd]
    linarith [av_nonneg hg hx (show j < m by omega)]
  · show node X σ τ (2 * j + 1) x ≤ node X σ τ (2 * j + 1 + 1) x
    rw [node_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, node_even]
    have := av_le hg hx (show j < m by omega)
    unfold dl at this
    linarith

lemma rat_pos {i : ℕ} (hi : i < 2 * m) : 0 < rat X σ τ i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [rat_even]; exact (hg j (by omega)).1
  · rw [rat_odd]; exact (hg j (by omega)).1.trans (hg j (by omega)).2.1

lemma tgt_even (x : E) : ∀ j ≤ m,
    tgt (fun i ↦ node X σ τ i x) (rat X σ τ) (τ 0 x) (2 * j) = τ j x := by
  intro j
  induction j with
  | zero => intro _; exact tgt_zero _ _ _
  | succ j ih =>
    intro hj
    have hj' : j < m := by omega
    obtain ⟨_, h2, _⟩ := hg j hj'
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, tgt_succ, tgt_succ, ih (by omega),
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring, node_even, node_odd, node_even, rat_even,
      rat_odd]
    have hne : (rp X σ τ j).2 - (rp X σ τ j).1 ≠ 0 := by linarith
    have hav : av X σ τ j x * ((rp X σ τ j).2 - (rp X σ τ j).1) =
        (rp X σ τ j).2 * dl σ j x - dl τ j x := div_mul_cancel₀ _ hne
    unfold dl at hav
    linear_combination (-1 : ℝ) * hav

variable {x : E} (hx : x ∈ X)
include hx

lemma lift_sec {j : ℕ} (hj : j ≤ m) : lift X σ τ m x (σ j x) = τ j x := by
  unfold lift
  rw [← node_even (X := X) (σ := σ) (τ := τ) j x, interp_node (ordered hg hx) (by omega), tgt_even hg x j hj]

lemma strictMono_lift : StrictMono (lift X σ τ m x) :=
  strictMono_interp (ordered hg hx) fun _ hi ↦ rat_pos hg hi

lemma liftInv_lift (t : ℝ) : liftInv X σ τ m x (lift X σ τ m x t) = t :=
  interp_tgt_interp (ordered hg hx) (fun _ hi ↦ rat_pos hg hi) t

lemma lift_liftInv (s : ℝ) : lift X σ τ m x (liftInv X σ τ m x s) = s :=
  interp_interp_tgt (ordered hg hx) (fun _ hi ↦ rat_pos hg hi) s

omit hx in
lemma monotone_liftInv : Monotone (liftInv X σ τ m x) :=
  monotone_interp fun _ hi ↦ (inv_pos.2 (rat_pos hg hi)).le

lemma liftInv_sec {j : ℕ} (hj : j ≤ m) : liftInv X σ τ m x (τ j x) = σ j x := by
  rw [← lift_sec hg hx hj, liftInv_lift hg hx]

end Lift

section LiftPL

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {X : Set E}
  {σ τ : ℕ → E → ℝ} {m : ℕ}
  {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] {S : Set E'}
  {b : E' → E} {g : E' → ℝ}

lemma isPLOn_dl (h : ∀ j ≤ m, TauCeti.IsPLOn (σ j) X) {j : ℕ} (hj : j < m) :
    TauCeti.IsPLOn (dl σ j) X :=
  (h (j + 1) hj).sub (h j hj.le)

lemma isPLOn_node (hσ : ∀ j ≤ m, TauCeti.IsPLOn (σ j) X) (hτ : ∀ j ≤ m, TauCeti.IsPLOn (τ j) X)
    {i : ℕ} (hi : i ≤ 2 * m) : TauCeti.IsPLOn (node X σ τ i) X := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact (hσ j (by omega)).congr fun x _ ↦ node_even j x
  · have hj : j < m := by omega
    have hav : TauCeti.IsPLOn (av X σ τ j) X :=
      ((((isPLOn_dl hσ hj).const_mul (rp X σ τ j).2).sub (isPLOn_dl hτ hj)).const_mul
        ((rp X σ τ j).2 - (rp X σ τ j).1)⁻¹).congr fun x _ ↦ by
          simp only [av, div_eq_inv_mul]
    exact ((hσ j hj.le).add hav).congr fun x _ ↦ node_odd j x

lemma isPLOn_lift (hσ : ∀ j ≤ m, TauCeti.IsPLOn (σ j) X) (hτ : ∀ j ≤ m, TauCeti.IsPLOn (τ j) X)
    (hb : TauCeti.IsPLOn b S) (hbm : MapsTo b S X) (hgl : TauCeti.IsPLOn g S) :
    TauCeti.IsPLOn (fun v ↦ lift X σ τ m (b v) (g v)) S :=
  isPLOn_interp (h := fun i v ↦ node X σ τ i (b v)) (c := fun v ↦ τ 0 (b v))
    (fun _ hi ↦ (isPLOn_node hσ hτ hi).comp' hb hbm) ((hτ 0 (Nat.zero_le _)).comp' hb hbm) hgl

lemma isPLOn_liftInv (hσ : ∀ j ≤ m, TauCeti.IsPLOn (σ j) X)
    (hτ : ∀ j ≤ m, TauCeti.IsPLOn (τ j) X)
    (hb : TauCeti.IsPLOn b S) (hbm : MapsTo b S X) (hgl : TauCeti.IsPLOn g S) :
    TauCeti.IsPLOn (fun v ↦ liftInv X σ τ m (b v) (g v)) S :=
  isPLOn_interp (h := fun i v ↦ tgt (fun i ↦ node X σ τ i (b v)) (rat X σ τ) (τ 0 (b v)) i)
    (c := fun v ↦ node X σ τ 0 (b v))
    (fun k hk ↦ isPLOn_tgt k (fun _ hi ↦ (isPLOn_node hσ hτ (hi.trans hk)).comp' hb hbm)
      ((hτ 0 (Nat.zero_le _)).comp' hb hbm))
    ((isPLOn_node hσ hτ (Nat.zero_le _)).comp' hb hbm) hgl

end LiftPL

/-! ### Section towers -/

/-- **A section tower** on stagewise supports `Z k ⊆ ℝᵏ`, with `M k + 1` sections at level `k`:
the sections `σ k 0 ≤ ⋯ ≤ σ k (M k)` are piecewise linear on `Z k`, `Z (k + 1)` is the region
between the lowest and the highest, `Z 0` is the point, and each `Z k` with `k < n` is the
polyhedron of a finite geometric simplicial complex. -/
structure SecTower (n : ℕ) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (M : ℕ → ℕ) where
  /-- The sections over `ℝᵏ`. -/
  σ : (k : ℕ) → ℕ → (Fin k → ℝ) → ℝ
  zero : ∀ x, x ∈ Z ⟨0, Nat.zero_lt_succ n⟩
  pl : ∀ k (hk : k < n), ∀ j ≤ M k, TauCeti.IsPLOn (σ k j) (Z ⟨k, by omega⟩)
  mono : ∀ k (hk : k < n), ∀ j < M k, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ →
    σ k j x ≤ σ k (j + 1) x
  supp : ∀ k (hk : k < n) (v : Fin (k + 1) → ℝ), v ∈ Z ⟨k + 1, by omega⟩ ↔
    Fin.init v ∈ Z ⟨k, by omega⟩ ∧ σ k 0 (Fin.init v) ≤ v (Fin.last k) ∧
      v (Fin.last k) ≤ σ k (M k) (Fin.init v)
  poly : ∀ k (hk : k < n), ∃ K : Geometry.SimplicialComplex ℝ (Fin k → ℝ), K.faces.Finite ∧
    K.space = Z ⟨k, by omega⟩

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {M : ℕ → ℕ}

/-- **Tied coincidences**: two section towers with the same numbers of sections whose consecutive
sections coincide over points of the same position simultaneously. -/
def Ties (T : SecTower n Z M) (T' : SecTower n W M) : Prop :=
  ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
    y ∈ W ⟨k, by omega⟩ → pc T.σ M k x = pc T'.σ M k y →
    ∀ j < M k, (T.σ k j x = T.σ k (j + 1) x ↔ T'.σ k j y = T'.σ k (j + 1) y)

/-- Tied coincidences at the level `k` only (`Ties T T'` is `∀ k, TiesAt T T' k`). -/
def TiesAt (T : SecTower n Z M) (T' : SecTower n W M) (k : ℕ) : Prop :=
  ∀ hk : k < n, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ y : Fin k → ℝ,
    y ∈ W ⟨k, by omega⟩ → pc T.σ M k x = pc T'.σ M k y →
    ∀ j < M k, (T.σ k j x = T.σ k (j + 1) x ↔ T'.σ k j y = T'.σ k (j + 1) y)

/-- The stage `k` of stagewise supports, as a subset of `ℝᵏ` for every `k : ℕ` (empty above `n`). -/
def St (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∃ h : k < n + 1, x ∈ Z ⟨k, h⟩}

lemma mem_St {k : ℕ} (hk : k < n + 1) {x : Fin k → ℝ} : x ∈ St Z k ↔ x ∈ Z ⟨k, hk⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk, h⟩⟩

lemma St_eq (k : Fin (n + 1)) : St Z k = Z k := Set.ext fun _ ↦ mem_St k.2

namespace SecTower

variable (T : SecTower n Z M) (T' : SecTower n W M)

/-- The fibre map at level `k`, over the base map `f`. -/
def lv (k : ℕ) (f : (Fin k → ℝ) → (Fin k → ℝ)) : (Fin k → ℝ) → ℝ → ℝ :=
  lift (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (f x)) (M k)

/-- The inverse fibre map at level `k`. -/
def lvInv (k : ℕ) (f : (Fin k → ℝ) → (Fin k → ℝ)) : (Fin k → ℝ) → ℝ → ℝ :=
  liftInv (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (f x)) (M k)

/-- **The stage maps**, triangular: `F (k + 1) v = (F k (init v), lv k (F k) (init v) (v k))`. -/
def F : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0 => id
  | k + 1 => fun v ↦ Fin.snoc (F k (Fin.init v)) (T.lv T' k (F k) (Fin.init v) (v (Fin.last k)))

/-- The inverse stage maps. -/
def G : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0 => id
  | k + 1 => fun w ↦ Fin.snoc (G k (Fin.init w))
      (T.lvInv T' k (F T T' k) (G k (Fin.init w)) (w (Fin.last k)))

lemma F_succ (k : ℕ) (v : Fin (k + 1) → ℝ) :
    F T T' (k + 1) v =
      Fin.snoc (F T T' k (Fin.init v)) (T.lv T' k (F T T' k) (Fin.init v) (v (Fin.last k))) := rfl

lemma G_succ (k : ℕ) (w : Fin (k + 1) → ℝ) :
    G T T' (k + 1) w = Fin.snoc (G T T' k (Fin.init w))
      (T.lvInv T' k (F T T' k) (G T T' k (Fin.init w)) (w (Fin.last k))) := rfl

/-- The properties of the stage maps proved by induction. -/
structure Inv (k : ℕ) : Prop where
  plF : TauCeti.IsPLOn (F T T' k) (St Z k)
  plG : TauCeti.IsPLOn (G T T' k) (St W k)
  mapF : MapsTo (F T T' k) (St Z k) (St W k)
  mapG : MapsTo (G T T' k) (St W k) (St Z k)
  left : LeftInvOn (G T T' k) (F T T' k) (St Z k)
  right : RightInvOn (G T T' k) (F T T' k) (St W k)
  pcF : ∀ x ∈ St Z k, pc T'.σ M k (F T T' k x) = pc T.σ M k x

variable {T T'}

lemma inv_zero : Inv T T' 0 := by
  have hZ : St Z 0 = univ := eq_univ_of_forall fun x ↦ (mem_St _).2 (T.zero x)
  have hW : St W 0 = univ := eq_univ_of_forall fun x ↦ (mem_St _).2 (T'.zero x)
  refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact TauCeti.isPLOn_id _
  · exact TauCeti.isPLOn_id _
  · rw [hW]; exact mapsTo_univ _ _
  · rw [hZ]; exact mapsTo_univ _ _

/-- The slopes at level `k` exist once the stage map `F k` has the properties of `Inv`. -/
lemma good {k : ℕ} (hT : TiesAt T T' k) (hk : k < n) (hI : Inv T T' k) :
    ∀ j < M k, Good (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (F T T' k x)) j
      (rp (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (F T T' k x)) j) := by
  intro j hj
  refine good_rp _ _ _ ?_
  obtain ⟨K, hKf, hKs⟩ := T.poly k hk
  have hX : St Z k = K.space := by
    rw [hKs]; exact Set.ext fun _ ↦ mem_St (by omega)
  have hY : St W k = W ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  have hXZ : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  have hσ : ∀ i ≤ M k, TauCeti.IsPLOn (T.σ k i) K.space := fun i hi ↦ by
    rw [← hX, hXZ]; exact T.pl k hk i hi
  have hτ : ∀ i ≤ M k, TauCeti.IsPLOn (fun x ↦ T'.σ k i (F T T' k x)) K.space := fun i hi ↦ by
    rw [← hX]
    exact (show TauCeti.IsPLOn (T'.σ k i) (St W k) by rw [hY]; exact T'.pl k hk i hi).comp'
      hI.plF hI.mapF
  obtain ⟨ρ, ρ', h1, h2, h3⟩ := PLRatio.exists_ratio hKf (isPLOn_dl hσ hj)
    (isPLOn_dl (σ := fun i x ↦ T'.σ k i (F T T' k x)) hτ hj)
    (fun x hx ↦ by
      rw [← hX, hXZ] at hx
      exact sub_nonneg.2 (T.mono k hk j hj x hx))
    (fun x hx ↦ by
      rw [← hX] at hx
      have := hI.mapF hx
      rw [hY] at this
      exact sub_nonneg.2 (T'.mono k hk j hj _ this))
    (fun x hx ↦ by
      rw [← hX] at hx
      have hy := hI.mapF hx
      have hpc := hI.pcF x hx
      rw [hY] at hy
      rw [hXZ] at hx
      have := hT hk x hx _ hy hpc.symm j hj
      simp only [dl, sub_eq_zero]
      exact ⟨fun h ↦ (this.1 h.symm).symm, fun h ↦ (this.2 h.symm).symm⟩)
  exact ⟨(ρ, ρ'), h1, h2, fun x hx ↦ h3 x (hX ▸ hx)⟩

lemma inv_succ {k : ℕ} (hT : TiesAt T T' k) (hk : k < n) (hI : Inv T T' k) :
    Inv T T' (k + 1) := by
  have hg := good hT hk hI
  have hZ1 : ∀ v : Fin (k + 1) → ℝ, v ∈ St Z (k + 1) ↔ Fin.init v ∈ St Z k ∧
      T.σ k 0 (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ T.σ k (M k) (Fin.init v) :=
    fun v ↦ by rw [mem_St (by omega), mem_St (by omega)]; exact T.supp k hk v
  have hW1 : ∀ w : Fin (k + 1) → ℝ, w ∈ St W (k + 1) ↔ Fin.init w ∈ St W k ∧
      T'.σ k 0 (Fin.init w) ≤ w (Fin.last k) ∧ w (Fin.last k) ≤ T'.σ k (M k) (Fin.init w) :=
    fun w ↦ by rw [mem_St (by omega), mem_St (by omega)]; exact T'.supp k hk w
  have hXZ : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  have hY : St W k = W ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
  have hσ : ∀ i ≤ M k, TauCeti.IsPLOn (T.σ k i) (St Z k) := fun i hi ↦ by
    rw [hXZ]; exact T.pl k hk i hi
  have hσ' : ∀ i ≤ M k, TauCeti.IsPLOn (T'.σ k i) (St W k) := fun i hi ↦ by
    rw [hY]; exact T'.pl k hk i hi
  have hτ : ∀ i ≤ M k, TauCeti.IsPLOn (fun x ↦ T'.σ k i (F T T' k x)) (St Z k) :=
    fun i hi ↦ (hσ' i hi).comp' hI.plF hI.mapF
  have hinitZ : MapsTo (fun v : Fin (k + 1) → ℝ ↦ Fin.init v) (St Z (k + 1)) (St Z k) :=
    fun v hv ↦ ((hZ1 v).1 hv).1
  have hinitW : MapsTo (fun w : Fin (k + 1) → ℝ ↦ Fin.init w) (St W (k + 1)) (St W k) :=
    fun w hw ↦ ((hW1 w).1 hw).1
  -- the base map of the inverse
  have hGi : MapsTo (fun w : Fin (k + 1) → ℝ ↦ G T T' k (Fin.init w)) (St W (k + 1)) (St Z k) :=
    fun w hw ↦ hI.mapG (hinitW hw)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `F (k + 1)` is piecewise linear
    exact isPLOn_snoc (hI.plF.comp' (isPLOn_init _) hinitZ)
      (isPLOn_lift hσ hτ (isPLOn_init _) hinitZ (isPLOn_last _))
  · -- `G (k + 1)` is piecewise linear
    have hb : TauCeti.IsPLOn (fun w : Fin (k + 1) → ℝ ↦ G T T' k (Fin.init w)) (St W (k + 1)) :=
      hI.plG.comp' (isPLOn_init _) hinitW
    exact isPLOn_snoc hb (isPLOn_liftInv hσ hτ hb hGi (isPLOn_last _))
  · -- `F (k + 1)` maps `Z (k + 1)` to `W (k + 1)`
    intro v hv
    obtain ⟨hx, h0, hM⟩ := (hZ1 v).1 hv
    have hmono := (strictMono_lift hg hx).monotone
    rw [hW1, F_succ, Fin.init_snoc, Fin.snoc_last]
    refine ⟨hI.mapF hx, ?_, ?_⟩
    · exact (lift_sec hg hx (Nat.zero_le _)).symm.trans_le (hmono h0)
    · exact (hmono hM).trans_eq (lift_sec hg hx le_rfl)
  · -- `G (k + 1)` maps `W (k + 1)` to `Z (k + 1)`
    intro w hw
    obtain ⟨hy, h0, hM⟩ := (hW1 w).1 hw
    have hx := hI.mapG hy
    have hfx : F T T' k (G T T' k (Fin.init w)) = Fin.init w := hI.right hy
    have hmono := monotone_liftInv hg (x := T.G T' k (Fin.init w))
    rw [hZ1, G_succ, Fin.init_snoc, Fin.snoc_last]
    refine ⟨hx, ?_, ?_⟩
    · have := hmono (show T'.σ k 0 (F T T' k (G T T' k (Fin.init w))) ≤ w (Fin.last k) by
        rw [hfx]; exact h0)
      exact (liftInv_sec hg hx (Nat.zero_le _)).symm.trans_le this
    · have := hmono (show w (Fin.last k) ≤ T'.σ k (M k) (F T T' k (G T T' k (Fin.init w))) by
        rw [hfx]; exact hM)
      exact this.trans_eq (liftInv_sec hg hx le_rfl)
  · -- left inverse
    intro v hv
    have hx := ((hZ1 v).1 hv).1
    rw [F_succ, G_succ, Fin.init_snoc, Fin.snoc_last, hI.left hx, lvInv, lv,
      liftInv_lift hg hx, Fin.snoc_init_self]
  · -- right inverse
    intro w hw
    have hy := ((hW1 w).1 hw).1
    have hx := hI.mapG hy
    rw [G_succ, F_succ, Fin.init_snoc, Fin.snoc_last, hI.right hy, lvInv, lv,
      lift_liftInv hg hx, Fin.snoc_init_self]
  · -- positions are preserved
    intro v hv
    have hx := ((hZ1 v).1 hv).1
    rw [pc_succ, pc_succ, F_succ, Fin.init_snoc, Fin.snoc_last, hI.pcF _ hx]
    congr 1
    refine cnt_congr fun i hi ↦ ?_
    have hs : T'.σ k i (F T T' k (Fin.init v)) =
        T.lv T' k (F T T' k) (Fin.init v) (T.σ k i (Fin.init v)) := by
      rw [lv, lift_sec hg hx hi]
    rw [hs, lv]
    exact ⟨(strictMono_lift hg hx).lt_iff_lt, (strictMono_lift hg hx).le_iff_le⟩

/-- The stage maps up to level `k` have the properties of `Inv` once the coincidences are tied
below level `k`. -/
theorem inv_of_tiesAt : ∀ k ≤ n, (∀ j < k, TiesAt T T' j) → Inv T T' k
  | 0, _, _ => inv_zero
  | k + 1, hk, hT => inv_succ (hT k (by omega)) (by omega)
      (inv_of_tiesAt k (by omega) fun j hj ↦ hT j (by omega))

theorem inv (hT : Ties T T') : ∀ k ≤ n, Inv T T' k := fun k hk ↦
  inv_of_tiesAt k hk fun j _ ↦ hT j

/-- **Section towers with tied coincidences are piecewise linearly framed homeomorphic**
(a building block for DD arXiv:2112.14700, Cor 5.6, every `n`): the stage maps `F k` form a
piecewise linear framed homeomorphism `Z ≅ W` preserving the positions of points. -/
theorem exists_framedHomeo (hT : Ties T T') :
    ∃ E : NMesh.FramedHomeo Z W, E.IsPL ∧
      (∀ k (z : Z k), pc T'.σ M k (E.e k z).1 = pc T.σ M k z.1) ∧
        ∀ k (z : Z k), (E.e k z).1 = F T T' k z.1 := by
  have hI : ∀ k : Fin (n + 1), Inv T T' k := fun k ↦ inv hT k (by omega)
  let e : ∀ k : Fin (n + 1), Z k ≃ₜ W k := fun k ↦
    homeomorphOfInvOn (F T T' k) (G T T' k)
      (by rw [← St_eq (Z := Z) k]; exact (hI k).plF.continuousOn)
      (by rw [← St_eq (Z := W) k]; exact (hI k).plG.continuousOn)
      (by rw [← St_eq (Z := Z) k, ← St_eq (Z := W) k]; exact (hI k).mapF)
      (by rw [← St_eq (Z := Z) k, ← St_eq (Z := W) k]; exact (hI k).mapG)
      (by rw [← St_eq (Z := Z) k]; exact (hI k).left)
      (by rw [← St_eq (Z := W) k]; exact (hI k).right)
  refine ⟨⟨e, fun k hk z hz ↦ ?_, fun k hk z z' hzz' hlt ↦ ?_⟩, fun k ↦ ⟨F T T' k, ?_, fun _ ↦ rfl⟩,
    fun k z ↦ (hI k).pcF z.1 ((St_eq (Z := Z) k).symm ▸ z.2), fun _ _ ↦ rfl⟩
  · show Fin.init (F T T' (k + 1) z.1) = F T T' k (Fin.init z.1)
    rw [F_succ, Fin.init_snoc]
  · show F T T' (k + 1) z.1 (Fin.last k) < F T T' (k + 1) z'.1 (Fin.last k)
    have hx : Fin.init z.1 ∈ St Z k :=
      (mem_St (by omega)).2 ((T.supp k hk z.1).1 z.2).1
    rw [F_succ, F_succ, Fin.snoc_last, Fin.snoc_last, ← hzz']
    exact strictMono_lift (good (hT k) hk (hI ⟨k, by omega⟩)) hx hlt
  · rw [← St_eq (Z := Z) k]; exact (hI k).plF

/-- **Tied coincidences from the pattern along the stage maps.** If the coincidences of the source
sections are determined by the positions (`Ties T T`), and at every level the target sections over
the image of a point under the stage map built so far coincide exactly where the source sections
over the point do, then the coincidences are tied (`Ties T T'`).  This is the form in which target
sections are built level by level: the condition at level `k` only involves the stage map `F k`,
which depends on the sections below level `k`. -/
theorem ties_of_pattern (hTT : Ties T T)
    (hpat : ∀ k (hk : k < n), ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ j < M k,
      (T'.σ k j (F T T' k x) = T'.σ k (j + 1) (F T T' k x) ↔ T.σ k j x = T.σ k (j + 1) x)) :
    Ties T T' := by
  suffices h : ∀ k, TiesAt T T' k from fun k ↦ h k
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk x hx y hy hxy j hj
    have hI := inv_of_tiesAt (T := T) (T' := T') k hk.le ih
    have hyW : y ∈ St W k := (mem_St (by omega)).2 hy
    have hx' := hI.mapG hyW
    have hFx' : F T T' k (G T T' k y) = y := hI.right hyW
    have hpc : pc T.σ M k x = pc T.σ M k (G T T' k y) := by
      rw [hxy, ← hFx', hI.pcF _ hx', hFx']
    have h1 := hTT k hk x hx _ ((mem_St (by omega)).1 hx') hpc j hj
    have h2 := hpat k hk _ ((mem_St (by omega)).1 hx') j hj
    rw [hFx'] at h2
    exact h1.trans h2.symm

end SecTower

/-! ### The Hauptvermutung for compact supports -/

open NMesh

/-- **The section bridge in dimension `n`** (named Prop, proved for every `n` as
`PLTower.sectionBridge`, FCT/Coarsening/PLMatch.lean): piecewise
linear stratifications of compact supports with refining `n`-meshes that are related by a framed
stratified homeomorphism carry section towers, with the same numbers of sections and tied
coincidences, whose positions determine the labels in the same way.

This is the combinatorial and topological part of DD arXiv:2112.14700, proof of Cor 5.6, in the
form used by `SecTower.exists_framedHomeo`.  Proof outline: a cylindrical triangulation of the
source supplies a source tower `T` with `Ties T T` whose positions refine the cells of the coarsest
refining mesh (`NMesh.exists_coarsest_nMesh`) and whose sections contain the points of its
0-dimensional fibre cells (`PLSecMesh.exists_secTower_coarsest`, FCT/Coarsening/PLSecMesh.lean,
gives a source tower with `Ties T T` whose positions determine the labels and refine the strata of
the coarsest refining mesh; its fibre points are section values, `PLSecMesh.exists_eq_of_isFibPt`,
which ones depending only on the position, `PLSecMesh.isFibPt_iff_of_pc_eq`, and the loci where a
section is such a point are finite unions of closed simplices, `PLFibPt.exists_fibSet_eq`,
FCT/Coarsening/PLFibPt.lean); the target sections are built level by level.  At level `k` the
target sections over the image of a point `x` under the stage map `F k` already built are
prescribed where the source section over `x` is such a point: the corresponding point of the
transported coarsest mesh (`NMesh.exists_coarsest_nMesh_transport`), piecewise linear by a
cylindrical triangulation of the target.  The other values are filled in, piecewise linearly and
in the order of the source sections, by `PLPattern.exists_transfer`
(FCT/Coarsening/PLPattern.lean), and the coincidences are then tied by
`SecTower.ties_of_pattern`.  The essential sections are only defined over parts of the
base, which is why they are not extended by hand. -/
def SectionBridge (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    (∀ k, IsCompact (Z k)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ (M : ℕ → ℕ) (T : SecTower n Z M) (T' : SecTower n W M), Ties T T' ∧
        ∀ (z : Z (Fin.last n)) (w : W (Fin.last n)), pc T.σ M n z.1 = pc T'.σ M n w.1 → f z = g w

end FCT.Mesh.PLTower

namespace FCT.Mesh.NMesh

/-- **The flat framed Hauptvermutung for compact supports** in dimension `n`
(DD arXiv:2112.14700, Cor 5.6, without the homotopy, compact supports): `FlatFramedHauptvermutung`
with the stagewise supports of the source compact. -/
def FlatFramedHauptvermutungCompact (n : ℕ) : Prop :=
  ∀ (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last n) → I)
    (g : W (Fin.last n) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) →
    (∀ k, IsCompact (Z k)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z

theorem FlatFramedHauptvermutung.compact {n : ℕ} (h : FlatFramedHauptvermutung n) :
    FlatFramedHauptvermutungCompact n :=
  fun Z W I f g hf hg hM hN _ E hE ↦ h Z W I f g hf hg hM hN E hE

/-- The compact Hauptvermutung in dimension one (from `flatFramedHauptvermutung_one`). -/
theorem flatFramedHauptvermutungCompact_one : FlatFramedHauptvermutungCompact 1 :=
  flatFramedHauptvermutung_one.compact

/-- The compact Hauptvermutung in dimension two
(from `PLBridgeTwo.flatFramedHauptvermutung_two_compact`). -/
theorem flatFramedHauptvermutungCompact_two : FlatFramedHauptvermutungCompact 2 :=
  fun _ _ _ _ _ hf hg hM hN hc E hE ↦
    PLBridgeTwo.flatFramedHauptvermutung_two_compact hf hg hM hN (hc _) (hc _) E hE

end FCT.Mesh.NMesh

namespace FCT.Mesh.PLTower

open NMesh

/-- **The section bridge implies the flat framed Hauptvermutung for compact supports**
(DD arXiv:2112.14700, Cor 5.6, without the homotopy, compact supports, every `n`): the piecewise
linear framed homeomorphism of `SecTower.exists_framedHomeo` preserves positions, and positions
determine the labels. -/
theorem flatFramedHauptvermutungCompact_of_sectionBridge {n : ℕ} (h : SectionBridge n) :
    FlatFramedHauptvermutungCompact n := by
  intro Z W I f g hf hg hM hN hc E hE
  obtain ⟨M, T, T', hT, hlab⟩ := h Z W I f g hf hg hM hN hc E hE
  obtain ⟨E', hE', hpc, -⟩ := T.exists_framedHomeo hT
  exact ⟨E', hE', fun z ↦ (hlab z (E'.e _ z) (hpc _ z).symm).symm⟩

end FCT.Mesh.PLTower
