module

public import FCT.Coarsening.PLPrism
public import FCT.Coarsening.HauptOne
public import FCT.Alexander.Pasting

/-!
# Linear 2-meshes with the same truss are piecewise linearly framed homeomorphic

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, the step of the proof of the
flat framed Hauptvermutung (Cor 5.6) that compares two linear meshes with the same truss, in
dimension `n = 2`; `docs/ReferenceResults.md` row DD23.

A **linear 2-mesh** here is given by concrete data over a common combinatorics `C : Comb`:
* base points `p 0 < ⋯ < p m` on the line;
* over the base point `p l`, fibre points `u l 0 < ⋯ < u l (c l)`;
* over the strip `[p l, p (l+1)]`, a monotone lattice path `(I l k, J l k)`, `k = 0, …, N l`, from
  `(0, 0)` to `(c l, c (l+1))`, each step raising one of the two indices by one.  The `k`-th
  *node* over the strip is the segment from `(p l, u l (I l k))` to `(p (l+1), u (l+1) (J l k))`.

The nodes and the vertical fibres cut the slab `[p 0, p m] × ℝ` into *pieces* (`Geom.cell`): over a
base point, the fibre points and the open intervals between them; over an open strip, the open
nodes and the open regions between consecutive nodes (open triangles, each with two vertices on one
side).  The cuts (sections) of a linear mesh are nodes whose lattice point is a pair of section
endpoints, so every cell of the mesh is a union of pieces.  The truss of the mesh is determined by
`C` and the set of pieces in each cell; it does not see the geometry `p, u`.

**`Geom.exists_framedHomeo`**: for two geometries `D, D'` of the same combinatorics, and any choice of
pieces, the unions of those pieces are framed homeomorphic by a piecewise linear framed
homeomorphism that maps every piece of `D` onto the corresponding piece of `D'`; in particular it
preserves any labelling of the pieces (`Geom.exists_framedHomeo_strat`).

**`PLMeshTwo.flatFramedHauptvermutung_two_of_bridge`**: the flat framed Hauptvermutung for compact
supports in `ℝ²`, from the named Prop **`PLMeshTwo.LinearMeshBridgeTwo`** (piecewise linear
stratifications of compact supports with refining meshes, framed stratified homeomorphic, are
unions of corresponding pieces of two geometries of one combinatorics), which is proved in
FCT/Coarsening/PLBridgeTwo.lean as `PLBridgeTwo.linearMeshBridgeTwo`.

The map is the identity of combinatorics, realized simplexwise linearly.  On the base it is the
piecewise affine map `p l ↦ p' l`.  Over the strip `l` it is the prism map of `FCT.Mesh.PLPrism`
with the nodes as cuts: the slope on the `k`-th cell is a ratio of fibre lengths over one of the
two base points (the one whose index moves at step `k`), so the map is affine on each triangle
(`stripFib`).  Over the base point `p l` both neighbouring strip maps restrict to the piecewise
affine map `u l i ↦ u' l i` of the fibre (`stripFib_left`, `stripFib_right`), so they glue
(`fib_eq_stripFib`).  The inverse is the same construction from `D'` to `D`.
-/

@[expose] public section

noncomputable section

open Set Function Finset

namespace FCT.Mesh.PLMeshTwo

open PLPrism

/-! ### Combinatorics -/

/-- **The combinatorics of a linear 2-mesh**: `m` strips; `c l + 1` fibre points over the base point
`l`; over the strip `l`, a monotone lattice path `k ↦ (I l k, J l k)` of length `N l` from `(0, 0)` to
`(c l, c (l+1))`. -/
structure Comb where
  m : ℕ
  c : ℕ → ℕ
  N : ℕ → ℕ
  I : ℕ → ℕ → ℕ
  J : ℕ → ℕ → ℕ
  I_zero : ∀ l, I l 0 = 0
  J_zero : ∀ l, J l 0 = 0
  step : ∀ l < m, ∀ k < N l, (I l (k + 1) = I l k + 1 ∧ J l (k + 1) = J l k) ∨
    (I l (k + 1) = I l k ∧ J l (k + 1) = J l k + 1)
  I_last : ∀ l < m, I l (N l) = c l
  J_last : ∀ l < m, J l (N l) = c (l + 1)

namespace Comb

variable (C : Comb)

/-- Discrete intermediate values for a path of unit steps. -/
lemma unitPath {f : ℕ → ℕ} {N c : ℕ} (h0 : f 0 = 0) (hN : f N = c)
    (hs : ∀ k < N, f (k + 1) = f k ∨ f (k + 1) = f k + 1) :
    (∀ k k', k ≤ k' → k' ≤ N → f k ≤ f k') ∧
      (∀ i < c, ∃ k < N, f k = i ∧ f (k + 1) = i + 1) := by
  classical
  refine ⟨fun k k' hkk' hk' ↦ ?_, fun i hi ↦ ?_⟩
  · induction k', hkk' using Nat.le_induction with
    | base => exact le_rfl
    | succ k' _ ih =>
      have := hs k' (by omega)
      have := ih (by omega)
      omega
  · have hex : ∃ k, i < f k ∧ k ≤ N := ⟨N, by omega, le_rfl⟩
    have h₁ := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := fun h ↦ by rw [h, h0] at h₁; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hk, Nat.succ_eq_add_one] at h₁
    have h₂ := Nat.find_min hex (show k < Nat.find hex by omega)
    have h₃ : ¬ i < f k := fun h ↦ h₂ ⟨h, by omega⟩
    refine ⟨k, by omega, ?_⟩
    have := hs k (by omega)
    omega

variable {C}

lemma I_unit {l : ℕ} (hl : l < C.m) :
    (∀ k k', k ≤ k' → k' ≤ C.N l → C.I l k ≤ C.I l k') ∧
      (∀ i < C.c l, ∃ k < C.N l, C.I l k = i ∧ C.I l (k + 1) = i + 1) :=
  unitPath (C.I_zero l) (C.I_last l hl) fun k hk ↦ by
    rcases C.step l hl k hk with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1

lemma J_unit {l : ℕ} (hl : l < C.m) :
    (∀ k k', k ≤ k' → k' ≤ C.N l → C.J l k ≤ C.J l k') ∧
      (∀ i < C.c (l + 1), ∃ k < C.N l, C.J l k = i ∧ C.J l (k + 1) = i + 1) :=
  unitPath (C.J_zero l) (C.J_last l hl) fun k hk ↦ by
    rcases C.step l hl k hk with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2

lemma I_le {l k : ℕ} (hl : l < C.m) (hk : k ≤ C.N l) : C.I l k ≤ C.c l := by
  have := (I_unit hl).1 k (C.N l) hk le_rfl
  rwa [C.I_last l hl] at this

lemma J_le {l k : ℕ} (hl : l < C.m) (hk : k ≤ C.N l) : C.J l k ≤ C.c (l + 1) := by
  have := (J_unit hl).1 k (C.N l) hk le_rfl
  rwa [C.J_last l hl] at this

end Comb

/-! ### Geometry -/

/-- **A geometry for the combinatorics `C`**: strictly increasing base points and fibre points. -/
structure Geom (C : Comb) where
  p : ℕ → ℝ
  u : ℕ → ℕ → ℝ
  p_lt : ∀ l < C.m, p l < p (l + 1)
  u_lt : ∀ l ≤ C.m, ∀ i < C.c l, u l i < u l (i + 1)

namespace Geom

variable {C : Comb}

/-- The ratio `(b' - a') / (b - a)` of two lengths. -/
def ratio (a b a' b' : ℝ) : ℝ := (b' - a') / (b - a)

lemma ratio_mul {a b a' b' : ℝ} (h : a < b) : ratio a b a' b' * (b - a) = b' - a' :=
  div_mul_cancel₀ _ (sub_pos.2 h).ne'

lemma ratio_pos {a b a' b' : ℝ} (h : a < b) (h' : a' < b') : 0 < ratio a b a' b' :=
  div_pos (sub_pos.2 h') (sub_pos.2 h)

lemma ratio_swap (a b a' b' : ℝ) : ratio a' b' a b = (ratio a b a' b')⁻¹ := (inv_div _ _).symm

variable (D D' : Geom C)

lemma p_strictMono {i j : ℕ} (hij : i < j) (hj : j ≤ C.m) : D.p i < D.p j := by
  induction j, hij using Nat.le_induction with
  | base => exact D.p_lt i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (D.p_lt j (by omega))

lemma p_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.m) : D.p i ≤ D.p j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (D.p_strictMono h hj).le
  · exact le_rfl

lemma u_strictMono {l : ℕ} (hl : l ≤ C.m) {i j : ℕ} (hij : i < j) (hj : j ≤ C.c l) :
    D.u l i < D.u l j := by
  induction j, hij using Nat.le_induction with
  | base => exact D.u_lt l hl i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (D.u_lt l hl j (by omega))

/-- The barycentric coordinate of `x` in the strip `l`. -/
def lam (l : ℕ) (x : ℝ) : ℝ := (x - D.p l) / (D.p (l + 1) - D.p l)

lemma lam_left (l : ℕ) : D.lam l (D.p l) = 0 := by simp [lam]

lemma lam_right {l : ℕ} (hl : l < C.m) : D.lam l (D.p (l + 1)) = 1 :=
  div_self (sub_pos.2 (D.p_lt l hl)).ne'

lemma lam_mem {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1)) :
    0 ≤ D.lam l x ∧ D.lam l x ≤ 1 := by
  have hd := sub_pos.2 (D.p_lt l hl)
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩

lemma lam_mem_Ioo {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l < x) (h₂ : x < D.p (l + 1)) :
    0 < D.lam l x ∧ D.lam l x < 1 := by
  have hd := sub_pos.2 (D.p_lt l hl)
  refine ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩

/-- **The `k`-th node over the strip `l`**, with the barycentric coordinate of `D` and the fibre
points of `D'`. -/
def nodeT (l k : ℕ) (x : ℝ) : ℝ :=
  D'.u l (C.I l k) + D.lam l x * (D'.u (l + 1) (C.J l k) - D'.u l (C.I l k))

/-- The nodes depend on the source geometry only through the barycentric coordinate. -/
lemma nodeT_congr {D₁ : Geom C} {l : ℕ} {x x₁ : ℝ} (h : D₁.lam l x₁ = D.lam l x) (k : ℕ) :
    nodeT D₁ D' l k x₁ = nodeT D D' l k x := by
  simp only [nodeT, h]

/-- The slope of the strip map on the `k`-th cell of the strip `l`: a ratio of fibre lengths over the
base point whose index moves at step `k`. -/
def slope (l k : ℕ) : ℝ :=
  if C.I l (k + 1) = C.I l k + 1 then
    ratio (D.u l (C.I l k)) (D.u l (C.I l k + 1)) (D'.u l (C.I l k)) (D'.u l (C.I l k + 1))
  else
    ratio (D.u (l + 1) (C.J l k)) (D.u (l + 1) (C.J l k + 1)) (D'.u (l + 1) (C.J l k))
      (D'.u (l + 1) (C.J l k + 1))

/-- **The fibre map over the strip `l`.** -/
def stripFib (l : ℕ) (x t : ℝ) : ℝ :=
  interp (C.N l) (fun k ↦ nodeT D D l k x) (slope D D' l) (nodeT D D' l 0 x) t

/-- The slopes of the fibre map over the base point `l`. -/
def vslope (l i : ℕ) : ℝ := ratio (D.u l i) (D.u l (i + 1)) (D'.u l i) (D'.u l (i + 1))

/-- **The fibre map over the base point `l`**: the piecewise affine map `u l i ↦ u' l i`. -/
def vfib (l : ℕ) (t : ℝ) : ℝ := interp (C.c l) (D.u l) (vslope D D' l) (D'.u l 0) t

/-- The slopes of the base map. -/
def bslope (l : ℕ) : ℝ := ratio (D.p l) (D.p (l + 1)) (D'.p l) (D'.p (l + 1))

/-- **The base map**: the piecewise affine map `p l ↦ p' l`. -/
def base (x : ℝ) : ℝ := interp C.m D.p (bslope D D') (D'.p 0) x

/-- The strip containing a base point (the last one for the right end). -/
def idx (x : ℝ) : ℕ := Nat.findGreatest (fun l ↦ D.p l ≤ x) (C.m - 1)

/-- **The fibre map**, by the strip containing the base point. -/
def fib (x t : ℝ) : ℝ := stripFib D D' (D.idx x) x t

/-- **The map of the plane.** -/
def map (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![base D D' (v 0), fib D D' (v 0) (v 1)]

/-! ### Target nodes -/

lemma ordered_p : Ordered C.m D.p := fun l hl ↦ (D.p_lt l hl).le

lemma ordered_u {l : ℕ} (hl : l ≤ C.m) : Ordered (C.c l) (D.u l) :=
  fun i hi ↦ (D.u_lt l hl i hi).le

lemma tgt_base {l : ℕ} (hl : l ≤ C.m) : tgt D.p (bslope D D') (D'.p 0) l = D'.p l := by
  induction l with
  | zero => exact tgt_zero _ _ _
  | succ l ih => rw [tgt_succ, ih (by omega), bslope, ratio_mul (D.p_lt l (by omega))]; ring

lemma tgt_vfib {l : ℕ} (hl : l ≤ C.m) {i : ℕ} (hi : i ≤ C.c l) :
    tgt (D.u l) (vslope D D' l) (D'.u l 0) i = D'.u l i := by
  induction i with
  | zero => exact tgt_zero _ _ _
  | succ i ih =>
    rw [tgt_succ, ih (by omega), vslope, ratio_mul (D.u_lt l hl i (by omega))]; ring

/-- One step of the path, on the left. -/
lemma nodeT_succ_left {l k : ℕ} (hk : C.I l (k + 1) = C.I l k + 1 ∧ C.J l (k + 1) = C.J l k)
    (x : ℝ) : nodeT D D' l (k + 1) x =
      nodeT D D' l k x + (1 - D.lam l x) * (D'.u l (C.I l k + 1) - D'.u l (C.I l k)) := by
  simp only [nodeT, hk.1, hk.2]; ring

/-- One step of the path, on the right. -/
lemma nodeT_succ_right {l k : ℕ} (hk : C.I l (k + 1) = C.I l k ∧ C.J l (k + 1) = C.J l k + 1)
    (x : ℝ) : nodeT D D' l (k + 1) x =
      nodeT D D' l k x + D.lam l x * (D'.u (l + 1) (C.J l k + 1) - D'.u (l + 1) (C.J l k)) := by
  simp only [nodeT, hk.1, hk.2]; ring

lemma I_lt_of_left {l k : ℕ} (hl : l < C.m) (hk : k < C.N l)
    (h : C.I l (k + 1) = C.I l k + 1) : C.I l k < C.c l := by
  have := Comb.I_le hl (show k + 1 ≤ C.N l by omega); omega

lemma J_lt_of_right {l k : ℕ} (hl : l < C.m) (hk : k < C.N l)
    (h : C.J l (k + 1) = C.J l k + 1) : C.J l k < C.c (l + 1) := by
  have := Comb.J_le hl (show k + 1 ≤ C.N l by omega); omega

lemma not_left_of_right {l k : ℕ} (h : C.I l (k + 1) = C.I l k ∧ C.J l (k + 1) = C.J l k + 1) :
    ¬ C.I l (k + 1) = C.I l k + 1 := by omega

/-- **The strip map takes the nodes of `D` to the nodes of `D'`.** -/
lemma tgt_stripFib {l : ℕ} (hl : l < C.m) (x : ℝ) {k : ℕ} (hk : k ≤ C.N l) :
    tgt (fun k ↦ nodeT D D l k x) (slope D D' l) (nodeT D D' l 0 x) k = nodeT D D' l k x := by
  induction k with
  | zero => exact tgt_zero _ _ _
  | succ k ih =>
    rw [tgt_succ, ih (by omega)]
    rcases C.step l hl k (by omega) with h | h
    · have hI := I_lt_of_left hl (by omega) h.1
      rw [nodeT_succ_left D D h, nodeT_succ_left D D' h, slope, ite_eq_left h.1]
      have := ratio_mul (a' := D'.u l (C.I l k)) (b' := D'.u l (C.I l k + 1))
        (D.u_lt l hl.le _ hI)
      linear_combination (1 - D.lam l x) * this
    · have hJ := J_lt_of_right hl (by omega) h.2
      rw [nodeT_succ_right D D h, nodeT_succ_right D D' h, slope, ite_eq_right (not_left_of_right h)]
      have := ratio_mul (a' := D'.u (l + 1) (C.J l k)) (b' := D'.u (l + 1) (C.J l k + 1))
        (D.u_lt (l + 1) (by omega) _ hJ)
      linear_combination D.lam l x * this

lemma slope_pos {l : ℕ} (hl : l < C.m) {k : ℕ} (hk : k < C.N l) : 0 < slope D D' l k := by
  rcases C.step l hl k hk with h | h
  · have hI := I_lt_of_left hl hk h.1
    rw [slope, ite_eq_left h.1]
    exact ratio_pos (D.u_lt l hl.le _ hI) (D'.u_lt l hl.le _ hI)
  · have hJ := J_lt_of_right hl hk h.2
    rw [slope, ite_eq_right (not_left_of_right h)]
    exact ratio_pos (D.u_lt (l + 1) (by omega) _ hJ) (D'.u_lt (l + 1) (by omega) _ hJ)

lemma slope_swap {l : ℕ} (k : ℕ) : slope D' D l k = (slope D D' l k)⁻¹ := by
  unfold slope
  split_ifs <;> exact ratio_swap _ _ _ _

lemma vslope_pos {l : ℕ} (hl : l ≤ C.m) {i : ℕ} (hi : i < C.c l) : 0 < vslope D D' l i :=
  ratio_pos (D.u_lt l hl i hi) (D'.u_lt l hl i hi)

lemma bslope_pos {l : ℕ} (hl : l < C.m) : 0 < bslope D D' l :=
  ratio_pos (D.p_lt l hl) (D'.p_lt l hl)

/-- The nodes over a closed strip are ordered. -/
lemma ordered_nodeT {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1)) :
    Ordered (C.N l) (fun k ↦ nodeT D D l k x) := fun k hk ↦ by
  show nodeT D D l k x ≤ nodeT D D l (k + 1) x
  obtain ⟨h0, h1⟩ := D.lam_mem hl h₁ h₂
  rcases C.step l hl k hk with h | h
  · have := D.u_lt l hl.le _ (I_lt_of_left hl hk h.1)
    rw [nodeT_succ_left D D h]
    nlinarith
  · have := D.u_lt (l + 1) (by omega) _ (J_lt_of_right hl hk h.2)
    rw [nodeT_succ_right D D h]
    nlinarith

/-- The nodes over an open strip are strictly ordered. -/
lemma nodeT_lt {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l < x) (h₂ : x < D.p (l + 1)) {k : ℕ}
    (hk : k < C.N l) : nodeT D D l k x < nodeT D D l (k + 1) x := by
  obtain ⟨h0, h1⟩ := D.lam_mem_Ioo hl h₁ h₂
  rcases C.step l hl k hk with h | h
  · have := D.u_lt l hl.le _ (I_lt_of_left hl hk h.1)
    rw [nodeT_succ_left D D h]
    nlinarith
  · have := D.u_lt (l + 1) (by omega) _ (J_lt_of_right hl hk h.2)
    rw [nodeT_succ_right D D h]
    nlinarith

/-! ### The strip maps glue -/

lemma nodeT_left (l k : ℕ) : nodeT D D' l k (D.p l) = D'.u l (C.I l k) := by
  simp [nodeT, D.lam_left l]

lemma nodeT_right {l : ℕ} (hl : l < C.m) (k : ℕ) :
    nodeT D D' l k (D.p (l + 1)) = D'.u (l + 1) (C.J l k) := by
  simp only [nodeT, D.lam_right hl]; ring

/-- **Over the left end of a strip, the strip map is the fibre map of the base point.** -/
theorem stripFib_left {l : ℕ} (hl : l < C.m) (t : ℝ) :
    stripFib D D' l (D.p l) t = vfib D D' l t := by
  have hord := D.ordered_nodeT hl le_rfl (D.p_lt l hl).le
  have hu := D.ordered_u hl.le
  unfold stripFib vfib
  rcases cases_cell (C.c l) (D.u l) t with h | h | ⟨i, hi, h₁, h₂⟩
  · rw [interp_eq_of_le hord (by rw [nodeT_left D D l, C.I_zero]; exact h),
      interp_eq_of_le hu h, nodeT_left D D' l, nodeT_left D D l, C.I_zero]
  · rw [interp_eq_of_ge hord (by rw [nodeT_left D D l, C.I_last l hl]; exact h),
      interp_eq_of_ge hu h, tgt_stripFib D D' hl _ le_rfl, nodeT_left D D' l,
      nodeT_left D D l, C.I_last l hl, tgt_vfib D D' hl.le le_rfl]
  · obtain ⟨k, hk, hIk, hIk'⟩ := (Comb.I_unit hl).2 i hi
    rw [interp_eq_of_mem hord hk (by rw [nodeT_left D D l, hIk]; exact h₁)
        (by rw [nodeT_left D D l, hIk']; exact h₂),
      interp_eq_of_mem hu hi h₁ h₂, tgt_stripFib D D' hl _ hk.le, nodeT_left D D' l,
      nodeT_left D D l, hIk, tgt_vfib D D' hl.le hi.le, slope, ite_eq_left (by rw [hIk, hIk']), hIk,
      vslope]

/-- **Over the right end of a strip, the strip map is the fibre map of the base point.** -/
theorem stripFib_right {l : ℕ} (hl : l < C.m) (t : ℝ) :
    stripFib D D' l (D.p (l + 1)) t = vfib D D' (l + 1) t := by
  have hord := D.ordered_nodeT hl (D.p_lt l hl).le le_rfl
  have hu := D.ordered_u (show l + 1 ≤ C.m by omega)
  unfold stripFib vfib
  rcases cases_cell (C.c (l + 1)) (D.u (l + 1)) t with h | h | ⟨i, hi, h₁, h₂⟩
  · rw [interp_eq_of_le hord (by rw [nodeT_right D D hl, C.J_zero]; exact h),
      interp_eq_of_le hu h, nodeT_right D D' hl, nodeT_right D D hl, C.J_zero]
  · rw [interp_eq_of_ge hord (by rw [nodeT_right D D hl, C.J_last l hl]; exact h),
      interp_eq_of_ge hu h, tgt_stripFib D D' hl _ le_rfl, nodeT_right D D' hl,
      nodeT_right D D hl, C.J_last l hl, tgt_vfib D D' (by omega) le_rfl]
  · obtain ⟨k, hk, hJk, hJk'⟩ := (Comb.J_unit hl).2 i hi
    have hr : C.I l (k + 1) = C.I l k ∧ C.J l (k + 1) = C.J l k + 1 := by
      rcases C.step l hl k hk with h | h
      · omega
      · exact h
    rw [interp_eq_of_mem hord hk (by rw [nodeT_right D D hl, hJk]; exact h₁)
        (by rw [nodeT_right D D hl, hJk']; exact h₂),
      interp_eq_of_mem hu hi h₁ h₂, tgt_stripFib D D' hl _ hk.le, nodeT_right D D' hl,
      nodeT_right D D hl, hJk, tgt_vfib D D' (by omega) hi.le, slope,
      ite_eq_right (not_left_of_right hr), hJk, vslope]

/-- The strip containing a base point of the slab. -/
lemma idx_spec (hm : 0 < C.m) {x : ℝ} (h₁ : D.p 0 ≤ x) (h₂ : x ≤ D.p C.m) :
    D.idx x < C.m ∧ D.p (D.idx x) ≤ x ∧ x ≤ D.p (D.idx x + 1) := by
  have hle : D.idx x ≤ C.m - 1 := Nat.findGreatest_le _
  refine ⟨by omega, ?_, ?_⟩
  · by_cases h0 : D.idx x = 0
    · rw [h0]; exact h₁
    · exact Nat.findGreatest_of_ne_zero rfl h0
  · by_cases hlt : D.idx x + 1 ≤ C.m - 1
    · have := Nat.findGreatest_is_greatest (P := fun l ↦ D.p l ≤ x)
        (show Nat.findGreatest (fun l ↦ D.p l ≤ x) (C.m - 1) < D.idx x + 1 from
          Nat.lt_succ_self _) hlt
      exact (not_le.1 this).le
    · have : D.idx x + 1 = C.m := by omega
      rw [this]; exact h₂

/-- **The fibre map is the strip map on each closed strip.** -/
theorem fib_eq_stripFib (hm : 0 < C.m) {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x)
    (h₂ : x ≤ D.p (l + 1)) (t : ℝ) : fib D D' x t = stripFib D D' l x t := by
  obtain ⟨hj, hj₁, hj₂⟩ := D.idx_spec hm ((D.p_mono (Nat.zero_le l) hl.le).trans h₁)
    (h₂.trans (D.p_mono (by omega) le_rfl))
  set j := D.idx x with hjdef
  unfold fib
  rw [← hjdef]
  rcases lt_trichotomy j l with h | rfl | h
  · have hjl : j + 1 = l := by
      by_contra hne
      have := D.p_strictMono (show j + 1 < l by omega) hl.le
      linarith
    have hx : x = D.p l := le_antisymm (by rw [← hjl]; exact hj₂) h₁
    rw [hx, ← hjl, stripFib_right D D' hj, stripFib_left D D' (by omega)]
  · rfl
  · have hjl : l + 1 = j := by
      by_contra hne
      have := D.p_strictMono (show l + 1 < j by omega) hj.le
      linarith
    have hx : x = D.p j := le_antisymm (by rw [← hjl]; exact h₂) hj₁
    rw [hx, ← hjl, stripFib_left D D' (by omega), stripFib_right D D' hl]

/-! ### The base map -/

lemma base_eq {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1)) :
    base D D' x = D'.p l + bslope D D' l * (x - D.p l) := by
  rw [base, interp_eq_of_mem D.ordered_p hl h₁ h₂, tgt_base D D' hl.le]

lemma base_node {l : ℕ} (hl : l ≤ C.m) : base D D' (D.p l) = D'.p l := by
  rw [base, interp_node D.ordered_p hl, tgt_base D D' hl]

lemma strictMono_base : StrictMono (base D D') :=
  strictMono_interp D.ordered_p fun _ hj ↦ bslope_pos D D' hj

lemma lam_base {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1)) :
    D'.lam l (base D D' x) = D.lam l x := by
  have hd := (sub_pos.2 (D.p_lt l hl)).ne'
  have hd' := (sub_pos.2 (D'.p_lt l hl)).ne'
  rw [lam, lam, base_eq D D' hl h₁ h₂, bslope, ratio]
  field_simp
  ring

lemma bslope_swap : bslope D' D = fun l ↦ (bslope D D' l)⁻¹ :=
  funext fun _ ↦ ratio_swap _ _ _ _

/-- **The base maps are inverse to each other.** -/
theorem base_base (x : ℝ) : base D' D (base D D' x) = x := by
  have h := interp_tgt_interp (c := D'.p 0) D.ordered_p (fun _ hj ↦ bslope_pos D D' hj) x
  rwa [interp_congr (fun k hk ↦ tgt_base D D' hk), ← bslope_swap] at h

/-! ### The fibre maps -/

lemma slope_swap' {l : ℕ} : slope D' D l = fun k ↦ (slope D D' l k)⁻¹ :=
  funext fun k ↦ slope_swap D D' k

lemma stripFib_strictMono {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x)
    (h₂ : x ≤ D.p (l + 1)) : StrictMono (stripFib D D' l x) :=
  strictMono_interp (D.ordered_nodeT hl h₁ h₂) fun _ hk ↦ slope_pos D D' hl hk

lemma stripFib_node {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1))
    {k : ℕ} (hk : k ≤ C.N l) : stripFib D D' l x (nodeT D D l k x) = nodeT D D' l k x := by
  rw [stripFib, interp_node (D.ordered_nodeT hl h₁ h₂) hk, tgt_stripFib D D' hl x hk]

/-- **The strip maps are inverse to each other.** -/
theorem stripFib_stripFib {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x)
    (h₂ : x ≤ D.p (l + 1)) (t : ℝ) :
    stripFib D' D l (base D D' x) (stripFib D D' l x t) = t := by
  have hlam := lam_base D D' hl h₁ h₂
  have h := interp_tgt_interp (ρ := slope D D' l) (c := nodeT D D' l 0 x)
    (D.ordered_nodeT hl h₁ h₂) (fun _ hk ↦ slope_pos D D' hl hk) t
  rw [interp_congr (fun k hk ↦ tgt_stripFib D D' hl x hk)] at h
  unfold stripFib
  rw [slope_swap' D D']
  simp only [nodeT_congr D _ hlam]
  exact h

lemma base_mem {l : ℕ} (hl : l < C.m) {x : ℝ} (h₁ : D.p l ≤ x) (h₂ : x ≤ D.p (l + 1)) :
    D'.p l ≤ base D D' x ∧ base D D' x ≤ D'.p (l + 1) := by
  rw [← base_node D D' hl.le, ← base_node D D' (show l + 1 ≤ C.m by omega)]
  exact ⟨(strictMono_base D D').monotone h₁, (strictMono_base D D').monotone h₂⟩

/-- The slab `[p 0, p m] × ℝ`, as a condition on the base point. -/
def InSlab (x : ℝ) : Prop := D.p 0 ≤ x ∧ x ≤ D.p C.m

lemma base_inSlab {x : ℝ} (hx : D.InSlab x) : D'.InSlab (base D D' x) := by
  rw [InSlab, ← base_node D D' (Nat.zero_le _), ← base_node D D' le_rfl]
  exact ⟨(strictMono_base D D').monotone hx.1, (strictMono_base D D').monotone hx.2⟩

/-- **The fibre maps are inverse to each other.** -/
theorem fib_fib (hm : 0 < C.m) {x : ℝ} (hx : D.InSlab x) (t : ℝ) :
    fib D' D (base D D' x) (fib D D' x t) = t := by
  obtain ⟨hl, h₁, h₂⟩ := D.idx_spec hm hx.1 hx.2
  obtain ⟨h₁', h₂'⟩ := base_mem D D' hl h₁ h₂
  rw [fib_eq_stripFib D D' hm hl h₁ h₂, fib_eq_stripFib D' D hm hl h₁' h₂',
    stripFib_stripFib D D' hl h₁ h₂]

lemma fib_strictMono (hm : 0 < C.m) {x : ℝ} (hx : D.InSlab x) : StrictMono (fib D D' x) := by
  obtain ⟨hl, h₁, h₂⟩ := D.idx_spec hm hx.1 hx.2
  exact stripFib_strictMono D D' hl h₁ h₂

lemma vfib_strictMono {l : ℕ} (hl : l ≤ C.m) : StrictMono (vfib D D' l) :=
  strictMono_interp (D.ordered_u hl) fun _ hi ↦ vslope_pos D D' hl hi

lemma vfib_node {l : ℕ} (hl : l ≤ C.m) {i : ℕ} (hi : i ≤ C.c l) :
    vfib D D' l (D.u l i) = D'.u l i := by
  rw [vfib, interp_node (D.ordered_u hl) hi, tgt_vfib D D' hl hi]

/-- Over a base point the fibre map is the fibre map of the base point. -/
lemma fib_node (hm : 0 < C.m) {l : ℕ} (hl : l ≤ C.m) (t : ℝ) :
    fib D D' (D.p l) t = vfib D D' l t := by
  rcases hl.lt_or_eq with hl | rfl
  · rw [fib_eq_stripFib D D' hm hl le_rfl (D.p_lt l hl).le, stripFib_left D D' hl]
  · obtain ⟨k, hk⟩ : ∃ k, C.m = k + 1 := ⟨C.m - 1, by omega⟩
    rw [hk, fib_eq_stripFib D D' hm (show k < C.m by omega) (D.p_lt k (by omega)).le le_rfl]
    exact stripFib_right D D' (by omega) t

/-! ### The map of the plane -/

@[simp] lemma map_zero (v : Fin 2 → ℝ) : map D D' v 0 = base D D' (v 0) := rfl

@[simp] lemma map_one (v : Fin 2 → ℝ) : map D D' v 1 = fib D D' (v 0) (v 1) := rfl

/-- **The maps of the plane are inverse to each other on the slab.** -/
theorem map_map (hm : 0 < C.m) {v : Fin 2 → ℝ} (hv : D.InSlab (v 0)) :
    map D' D (map D D' v) = v := by
  funext i
  fin_cases i
  · exact base_base D D' (v 0)
  · exact fib_fib D D' hm hv (v 1)

/-! ### Piecewise linearity -/

open FCT.Geometry in
lemma isPLOn_nodeT (D₁ D₂ : Geom C) (l k : ℕ) :
    TauCeti.IsPLOn (fun v : Fin 2 → ℝ ↦ nodeT D₁ D₂ l k (v 0)) univ := by
  refine ((isPLOn_const (D₂.u l (C.I l k)) univ).add
    (((isPLOn_apply 0 univ).sub (isPLOn_const (D₁.p l) univ)).const_mul
      ((D₂.u (l + 1) (C.J l k) - D₂.u l (C.I l k)) / (D₁.p (l + 1) - D₁.p l)))).congr
    fun v _ ↦ ?_
  simp only [nodeT, lam]
  ring

lemma isPLOn_stripFib (l : ℕ) :
    TauCeti.IsPLOn (fun v : Fin 2 → ℝ ↦ stripFib D D' l (v 0) (v 1)) univ :=
  isPLOn_interp (fun k _ ↦ isPLOn_nodeT D D l k) (isPLOn_nodeT D D' l 0)
    (FCT.Geometry.isPLOn_apply 1 univ)

lemma isPLOn_base : TauCeti.IsPLOn (base D D') univ :=
  (isPLOn_interp (h := fun k (_ : ℝ) ↦ D.p k) (c := fun _ ↦ D'.p 0) (g := id) (ρ := bslope D D')
    (fun _ _ ↦ FCT.Geometry.isPLOn_const _ _) (FCT.Geometry.isPLOn_const _ _)
    (TauCeti.isPLOn_id univ)).congr fun _ _ ↦ rfl

/-- The closed strip `l`, in the plane. -/
def slab (l : ℕ) : Set (Fin 2 → ℝ) := {v | D.p l ≤ v 0 ∧ v 0 ≤ D.p (l + 1)}

lemma isConvexPolyhedron_slab (l : ℕ) : TauCeti.IsConvexPolyhedron (D.slab l) :=
  (PLLine.isConvexPolyhedron_Icc (D.p l) (D.p (l + 1))).preimage
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap

lemma isPLOn_biUnion {f : (Fin 2 → ℝ) → ℝ} {P : ℕ → Set (Fin 2 → ℝ)}
    (hP : ∀ l, TauCeti.IsConvexPolyhedron (P l)) (S : Finset ℕ)
    (hf : ∀ l ∈ S, TauCeti.IsPLOn f (P l)) : TauCeti.IsPLOn f (⋃ l ∈ S, P l) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact (FCT.Geometry.isPLOn_const 0 ∅).congr fun x hx ↦ absurd hx (Set.notMem_empty x)
  | insert a S ha ih =>
    rw [Finset.set_biUnion_insert]
    have hU : FCT.Geometry.IsPolyhedralSet (⋃ l ∈ S, P l) := by
      have : (⋃ l ∈ S, P l) = ⋃ l : S, P l.1 := by
        ext v; simp only [mem_iUnion, exists_prop, Subtype.exists, exists_prop]
      rw [this]
      exact FCT.Geometry.isPolyhedralSet_iUnion fun l ↦ hP l.1
    exact FCT.Geometry.IsPLOn.union (hP a).isPolyhedralSet hU (hf a (mem_insert_self a S))
      (ih fun l hl ↦ hf l (mem_insert_of_mem hl))

/-- **The fibre map is piecewise linear on the slab.** -/
theorem isPLOn_fib (hm : 0 < C.m) :
    TauCeti.IsPLOn (fun v : Fin 2 → ℝ ↦ fib D D' (v 0) (v 1)) {v | D.InSlab (v 0)} := by
  refine (isPLOn_biUnion D.isConvexPolyhedron_slab (range C.m) fun l hl ↦ ?_).mono
    fun v hv ↦ ?_
  · exact (isPLOn_stripFib D D' l).mono (subset_univ _) |>.congr fun v hv ↦
      fib_eq_stripFib D D' hm (Finset.mem_range.1 hl) hv.1 hv.2 _
  · obtain ⟨hl, h₁, h₂⟩ := D.idx_spec hm hv.1 hv.2
    exact mem_biUnion (Finset.mem_range.2 hl) ⟨h₁, h₂⟩

/-- **The map of the plane is piecewise linear on the slab.** -/
theorem isPLOn_map (hm : 0 < C.m) : TauCeti.IsPLOn (map D D') {v | D.InSlab (v 0)} := by
  refine FCT.Geometry.isPLOn_pi_fin fun i ↦ ?_
  fin_cases i
  · exact ((isPLOn_base D D').comp (FCT.Geometry.isPLOn_apply 0 _) fun _ _ ↦ mem_univ _)
  · exact isPLOn_fib D D' hm

end Geom

/-! ### Positions relative to strictly increasing nodes -/

/-- The position of a point of the line relative to nodes `h 0 < ⋯ < h N`: below them, at a node,
in a gap between consecutive nodes, or above them. -/
inductive Pos
  | below
  | node (k : ℕ)
  | gap (k : ℕ)
  | above

/-- The defining property of a position. -/
def PosSpec (N : ℕ) (h : ℕ → ℝ) (t : ℝ) : Pos → Prop
  | .below => t < h 0
  | .node k => k ≤ N ∧ t = h k
  | .gap k => k < N ∧ h k < t ∧ t < h (k + 1)
  | .above => h N < t

/-- Strictly increasing nodes. -/
def SOrdered (N : ℕ) (h : ℕ → ℝ) : Prop := ∀ j < N, h j < h (j + 1)

section Pos

variable {N : ℕ} {h : ℕ → ℝ} {t : ℝ}

lemma SOrdered.lt (hs : SOrdered N h) {i j : ℕ} (hij : i < j) (hj : j ≤ N) : h i < h j := by
  induction j, hij using Nat.le_induction with
  | base => exact hs i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (hs j (by omega))

lemma SOrdered.le (hs : SOrdered N h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : h i ≤ h j := by
  rcases hij.lt_or_eq with h' | rfl
  · exact (hs.lt h' hj).le
  · exact le_rfl

lemma SOrdered.lt_iff (hs : SOrdered N h) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    h i < h j ↔ i < j :=
  ⟨fun hlt ↦ by by_contra hc; exact absurd hlt (not_lt.2 (hs.le (not_lt.1 hc) hi)),
    fun hij ↦ hs.lt hij hj⟩

lemma posSpec_unique (hs : SOrdered N h) {P Q : Pos} (hP : PosSpec N h t P)
    (hQ : PosSpec N h t Q) : P = Q := by
  have h0 : ∀ k ≤ N, h 0 ≤ h k := fun k hk ↦ hs.le (Nat.zero_le k) hk
  have hN : ∀ k ≤ N, h k ≤ h N := fun k hk ↦ hs.le hk le_rfl
  cases P <;> cases Q <;> simp only [PosSpec] at hP hQ
  · rfl
  · linarith [h0 _ hQ.1]
  · linarith [h0 _ hQ.1.le]
  · linarith [h0 N le_rfl]
  · linarith [h0 _ hP.1]
  · rename_i k k'
    have := (hs.lt_iff hP.1 hQ.1).not
    have := (hs.lt_iff hQ.1 hP.1).not
    rw [show k = k' by
      rcases lt_trichotomy k k' with hkk | hkk | hkk
      · exact absurd (hP.2 ▸ hQ.2 ▸ hs.lt hkk hQ.1) (lt_irrefl _)
      · exact hkk
      · exact absurd (hQ.2 ▸ hP.2 ▸ hs.lt hkk hP.1) (lt_irrefl _)]
  · rename_i k k'
    have h₁ := (hs.lt_iff hQ.1.le hP.1).1 (hP.2 ▸ hQ.2.1)
    have h₂ := (hs.lt_iff hP.1 (show k' + 1 ≤ N by omega)).1 (hP.2 ▸ hQ.2.2)
    omega
  · linarith [hN _ hP.1]
  · linarith [h0 _ hP.1.le]
  · rename_i k k'
    have h₁ := (hs.lt_iff hP.1.le hQ.1).1 (hQ.2 ▸ hP.2.1)
    have h₂ := (hs.lt_iff hQ.1 (show k + 1 ≤ N by omega)).1 (hQ.2 ▸ hP.2.2)
    omega
  · rename_i k k'
    rcases lt_trichotomy k k' with hkk | rfl | hkk
    · linarith [hs.le (show k + 1 ≤ k' by omega) hQ.1.le]
    · rfl
    · linarith [hs.le (show k' + 1 ≤ k by omega) hP.1.le]
  · linarith [hN (_ + 1) hP.1]
  · linarith [h0 N le_rfl]
  · linarith [hN _ hQ.1]
  · linarith [hN (_ + 1) hQ.1]
  · rfl

lemma exists_posSpec (N : ℕ) (h : ℕ → ℝ) (t : ℝ) : ∃ P, PosSpec N h t P := by
  by_cases h₀ : t < h 0
  · exact ⟨.below, h₀⟩
  by_cases hN : h N < t
  · exact ⟨.above, hN⟩
  rw [not_lt] at h₀ hN
  rcases cases_cell N h t with h' | h' | ⟨k, hk, h₁, h₂⟩
  · exact ⟨.node 0, Nat.zero_le _, le_antisymm h' h₀⟩
  · exact ⟨.node N, le_rfl, le_antisymm hN h'⟩
  · rcases h₁.lt_or_eq with h₁ | h₁
    · rcases h₂.lt_or_eq with h₂ | h₂
      · exact ⟨.gap k, hk, h₁, h₂⟩
      · exact ⟨.node (k + 1), hk, h₂⟩
    · exact ⟨.node k, hk.le, h₁.symm⟩

open Classical in
/-- The position of `t` relative to the nodes `h 0, …, h N`. -/
def pos (N : ℕ) (h : ℕ → ℝ) (t : ℝ) : Pos := (exists_posSpec N h t).choose

lemma posSpec_pos (N : ℕ) (h : ℕ → ℝ) (t : ℝ) : PosSpec N h t (pos N h t) :=
  (exists_posSpec N h t).choose_spec

lemma pos_eq (hs : SOrdered N h) {P : Pos} (hP : PosSpec N h t P) : pos N h t = P :=
  posSpec_unique hs (posSpec_pos N h t) hP

/-- **Positions are transported by strictly increasing maps taking nodes to nodes.** -/
lemma posSpec_map {φ : ℝ → ℝ} (hφ : StrictMono φ) {h' : ℕ → ℝ} (hφh : ∀ k ≤ N, φ (h k) = h' k)
    {P : Pos} (hP : PosSpec N h t P) : PosSpec N h' (φ t) P := by
  cases P <;> simp only [PosSpec] at hP ⊢
  · rw [← hφh 0 (Nat.zero_le _)]; exact hφ hP
  · rename_i k; exact ⟨hP.1, by rw [hP.2, hφh k hP.1]⟩
  · rename_i k
    refine ⟨hP.1, ?_, ?_⟩
    · rw [← hφh k hP.1.le]; exact hφ hP.2.1
    · rw [← hφh (k + 1) hP.1]; exact hφ hP.2.2
  · rw [← hφh N le_rfl]; exact hφ hP

lemma pos_map {φ : ℝ → ℝ} (hφ : StrictMono φ) {h' : ℕ → ℝ}
    (hs' : SOrdered N h') (hφh : ∀ k ≤ N, φ (h k) = h' k) (t : ℝ) :
    pos N h' (φ t) = pos N h t :=
  pos_eq hs' (posSpec_map hφ hφh (posSpec_pos N h t))

end Pos

namespace Geom

variable {C : Comb} (D D' : Geom C)

/-! ### Pieces -/

lemma sOrdered_p : SOrdered C.m D.p := D.p_lt

lemma sOrdered_u {l : ℕ} (hl : l ≤ C.m) : SOrdered (C.c l) (D.u l) := D.u_lt l hl

/-- **The piece of the plane containing a point**: its position over the base points, and its
position in the fibre relative to the fibre points (over a base point) or to the nodes (over an
open strip). -/
def cell (v : Fin 2 → ℝ) : Pos × Pos :=
  match pos C.m D.p (v 0) with
  | .node l => (.node l, pos (C.c l) (D.u l) (v 1))
  | .gap l => (.gap l, pos (C.N l) (fun k ↦ nodeT D D l k (v 0)) (v 1))
  | .below => (.below, .below)
  | .above => (.above, .above)

lemma cell_fst (v : Fin 2 → ℝ) : (D.cell v).1 = pos C.m D.p (v 0) := by
  unfold cell
  split <;> rename_i h <;> rw [h]

lemma pos_base (x : ℝ) : pos C.m D'.p (base D D' x) = pos C.m D.p x :=
  pos_map (strictMono_base D D') D'.sOrdered_p (fun _ hk ↦ base_node D D' hk) x

/-- A point in an inner position over the base points lies in the slab. -/
lemma inSlab_of_pos {x : ℝ} (h₁ : pos C.m D.p x ≠ .below) (h₂ : pos C.m D.p x ≠ .above) :
    D.InSlab x := by
  have hP := posSpec_pos C.m D.p x
  revert h₁ h₂ hP
  generalize pos C.m D.p x = P
  intro h₁ h₂ hP
  cases P with
  | below => exact absurd rfl h₁
  | above => exact absurd rfl h₂
  | node l =>
    obtain ⟨hl, rfl⟩ := hP
    exact ⟨D.p_mono (Nat.zero_le l) hl, D.p_mono hl le_rfl⟩
  | gap l =>
    obtain ⟨hl, hx₁, hx₂⟩ := hP
    exact ⟨(D.p_mono (Nat.zero_le l) hl.le).trans hx₁.le,
      hx₂.le.trans (D.p_mono (by omega) le_rfl)⟩

/-- **The map of the plane carries each piece of `D` to the corresponding piece of `D'`.** -/
theorem cell_map (hm : 0 < C.m) (v : Fin 2 → ℝ) : D'.cell (map D D' v) = D.cell v := by
  have hb := pos_base D D' (v 0)
  have hP := posSpec_pos C.m D.p (v 0)
  unfold cell
  rw [map_zero, hb]
  revert hP
  generalize pos C.m D.p (v 0) = P
  intro hP
  cases P with
  | below => rfl
  | above => rfl
  | node l =>
    obtain ⟨hl, hx⟩ := hP
    simp only [map_one, hx, fib_node D D' hm hl]
    rw [pos_map (vfib_strictMono D D' hl) (D'.sOrdered_u hl)
      (fun _ hi ↦ vfib_node D D' hl hi)]
  | gap l =>
    obtain ⟨hl, hx₁, hx₂⟩ := hP
    obtain ⟨hb₁, hb₂⟩ := base_mem D D' hl hx₁.le hx₂.le
    have hb₁' : D'.p l < base D D' (v 0) := by
      rw [← base_node D D' hl.le]; exact strictMono_base D D' hx₁
    have hb₂' : base D D' (v 0) < D'.p (l + 1) := by
      rw [← base_node D D' (show l + 1 ≤ C.m by omega)]; exact strictMono_base D D' hx₂
    simp only [map_one, fib_eq_stripFib D D' hm hl hx₁.le hx₂.le]
    rw [pos_map (h := fun k ↦ nodeT D D l k (v 0))
      (stripFib_strictMono D D' hl hx₁.le hx₂.le)
      (show SOrdered (C.N l) (fun k ↦ nodeT D' D' l k (base D D' (v 0))) from
        fun k hk ↦ nodeT_lt D' hl hb₁' hb₂' hk)
      (fun k hk ↦ by
        rw [stripFib_node D D' hl hx₁.le hx₂.le hk,
          nodeT_congr D D' (lam_base D D' hl hx₁.le hx₂.le)])]

/-! ### Framed homeomorphisms of unions of pieces -/

/-- **The stagewise supports of a choice of pieces**: over the point everything, on the line the
base points in the positions `S₁`, in the plane the points in the pieces `S`. -/
def supp (S₁ : Set Pos) (S : Set (Pos × Pos)) : ∀ k : Fin 3, Set (Fin k → ℝ)
  | ⟨0, _⟩ => univ
  | ⟨1, _⟩ => {w | pos C.m D.p (w 0) ∈ S₁}
  | ⟨2, _⟩ => {v | D.cell v ∈ S}
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- The chosen pieces lie over the base `[p 0, p m]`. -/
def Inner (S₁ : Set Pos) (S : Set (Pos × Pos)) : Prop :=
  Pos.below ∉ S₁ ∧ Pos.above ∉ S₁ ∧ ∀ P ∈ S, P.1 ≠ .below ∧ P.1 ≠ .above

variable {S₁ : Set Pos} {S : Set (Pos × Pos)}

lemma inSlab_of_mem_one (hS : Inner S₁ S) {w : Fin 1 → ℝ}
    (hw : w ∈ D.supp S₁ S ⟨1, by decide⟩) : D.InSlab (w 0) :=
  D.inSlab_of_pos (fun h ↦ hS.1 (h ▸ hw)) (fun h ↦ hS.2.1 (h ▸ hw))

lemma inSlab_of_mem_two (hS : Inner S₁ S) {v : Fin 2 → ℝ} (hv : v ∈ D.supp S₁ S (Fin.last 2)) :
    D.InSlab (v 0) := by
  have h := hS.2.2 _ hv
  rw [cell_fst] at h
  exact D.inSlab_of_pos h.1 h.2

lemma continuous_base : Continuous (base D D') :=
  continuousOn_univ.1 (isPLOn_base D D').continuousOn

lemma mem_supp_one {w : Fin 1 → ℝ} :
    w ∈ D.supp S₁ S ⟨1, by decide⟩ ↔ pos C.m D.p (w 0) ∈ S₁ := Iff.rfl

lemma mem_supp_two {v : Fin 2 → ℝ} : v ∈ D.supp S₁ S (Fin.last 2) ↔ D.cell v ∈ S := Iff.rfl

lemma base_mem_supp {w : Fin 1 → ℝ} (hw : w ∈ D.supp S₁ S ⟨1, by decide⟩) :
    (fun _ ↦ base D D' (w 0)) ∈ D'.supp S₁ S ⟨1, by decide⟩ := by
  rw [mem_supp_one, pos_base]; exact hw

lemma map_mem_supp (hm : 0 < C.m) {v : Fin 2 → ℝ} (hv : v ∈ D.supp S₁ S (Fin.last 2)) :
    map D D' v ∈ D'.supp S₁ S (Fin.last 2) := by
  rw [mem_supp_two, cell_map D D' hm]; exact hv

/-- The base stage of the framed homeomorphism. -/
def homeoOne (S₁ : Set Pos) (S : Set (Pos × Pos)) :
    D.supp S₁ S ⟨1, by decide⟩ ≃ₜ D'.supp S₁ S ⟨1, by decide⟩ where
  toFun w := ⟨fun _ ↦ base D D' (w.1 0), base_mem_supp D D' w.2⟩
  invFun w := ⟨fun _ ↦ base D' D (w.1 0), base_mem_supp D' D w.2⟩
  left_inv w := Subtype.ext (funext fun i ↦ by
    rw [Subsingleton.elim i 0]; exact base_base D D' _)
  right_inv w := Subtype.ext (funext fun i ↦ by
    rw [Subsingleton.elim i 0]; exact base_base D' D _)
  continuous_toFun := (continuous_pi fun _ ↦ (continuous_base D D').comp
    ((continuous_apply 0).comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (continuous_pi fun _ ↦ (continuous_base D' D).comp
    ((continuous_apply 0).comp continuous_subtypeVal)).subtype_mk _

/-- The top stage of the framed homeomorphism. -/
def homeoTwo (S₁ : Set Pos) (S : Set (Pos × Pos)) (hm : 0 < C.m) (hS : Inner S₁ S) :
    D.supp S₁ S (Fin.last 2) ≃ₜ D'.supp S₁ S (Fin.last 2) where
  toFun v := ⟨map D D' v.1, map_mem_supp D D' hm v.2⟩
  invFun v := ⟨map D' D v.1, map_mem_supp D' D hm v.2⟩
  left_inv v := Subtype.ext (map_map D D' hm (D.inSlab_of_mem_two hS v.2))
  right_inv v := Subtype.ext (map_map D' D hm (D'.inSlab_of_mem_two hS v.2))
  continuous_toFun := ((isPLOn_map D D' hm).continuousOn.comp_continuous continuous_subtypeVal
    fun v ↦ D.inSlab_of_mem_two hS v.2).subtype_mk _
  continuous_invFun := ((isPLOn_map D' D hm).continuousOn.comp_continuous continuous_subtypeVal
    fun v ↦ D'.inSlab_of_mem_two hS v.2).subtype_mk _

/-- **Linear 2-meshes with the same combinatorics are piecewise linearly framed homeomorphic**
(DD arXiv:2112.14700, proof of Cor 5.6, the comparison of linear meshes with the same truss, for
`n = 2`): for two geometries of the same combinatorics, the unions of any choice of pieces over the
base `[p 0, p m]` are related by a piecewise linear framed homeomorphism which carries each piece
of `D` onto the corresponding piece of `D'`, on the base and in the plane. -/
theorem exists_framedHomeo (hm : 0 < C.m) (hS : Inner S₁ S) :
    ∃ E : NMesh.FramedHomeo (n := 2) (D.supp S₁ S) (D'.supp S₁ S), E.IsPL ∧
      (∀ w : D.supp S₁ S ⟨1, by decide⟩,
        pos C.m D'.p ((E.e ⟨1, by decide⟩ w).1 0) = pos C.m D.p (w.1 0)) ∧
      ∀ v, D'.cell (E.e (Fin.last 2) v).1 = D.cell v.1 := by
  let E : NMesh.FramedHomeo (n := 2) (D.supp S₁ S) (D'.supp S₁ S) :=
    { e := fun j ↦ match j with
        | ⟨0, _⟩ => Homeomorph.refl _
        | ⟨1, _⟩ => homeoOne D D' S₁ S
        | ⟨2, _⟩ => homeoTwo D D' S₁ S hm hS
        | ⟨_ + 3, hj⟩ => absurd hj (by omega)
      framed := fun k hk z hz ↦ by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact Subsingleton.elim _ _
        · funext i
          rw [Subsingleton.elim i 0]
          rfl
      mono := fun k hk z z' hzz' hlt ↦ by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact strictMono_base D D' hlt
        · have h0 : z.1 0 = z'.1 0 := congrFun hzz' 0
          show fib D D' (z.1 0) (z.1 1) < fib D D' (z'.1 0) (z'.1 1)
          rw [← h0]
          exact fib_strictMono D D' hm (D.inSlab_of_mem_two hS z.2) hlt }
  refine ⟨E, fun j ↦ ?_, fun w ↦ pos_base D D' (w.1 0), fun v ↦ cell_map D D' hm v.1⟩
  match j with
  | ⟨0, _⟩ => exact ⟨id, TauCeti.isPLOn_id _, fun _ ↦ rfl⟩
  | ⟨1, _⟩ =>
    exact ⟨fun w _ ↦ base D D' (w 0), FCT.Geometry.isPLOn_pi_fin fun _ ↦
      (isPLOn_base D D').comp (FCT.Geometry.isPLOn_apply 0 _) fun _ _ ↦ mem_univ _,
      fun _ ↦ rfl⟩
  | ⟨2, _⟩ =>
    exact ⟨map D D', (isPLOn_map D D' hm).mono fun v hv ↦ D.inSlab_of_mem_two hS hv,
      fun _ ↦ rfl⟩
  | ⟨_ + 3, hj⟩ => exact absurd hj (by omega)

/-- **Stratified form**: any labelling of the pieces is preserved. -/
theorem exists_framedHomeo_strat (hm : 0 < C.m) (hS : Inner S₁ S) {I : Type*}
    (lab : Pos × Pos → I) :
    ∃ E : NMesh.FramedHomeo (n := 2) (D.supp S₁ S) (D'.supp S₁ S), E.IsPL ∧
      ∀ v, lab (D'.cell (E.e (Fin.last 2) v).1) = lab (D.cell v.1) := by
  obtain ⟨E, hE, -, hc⟩ := exists_framedHomeo D D' hm hS
  exact ⟨E, hE, fun v ↦ by rw [hc]⟩

end Geom

/-! ### The remaining step for compact supports, as a named Prop -/

open NMesh in
/-- **Linear meshes with a common combinatorics, for compact supports** (named Prop, proved as
`PLBridgeTwo.linearMeshBridgeTwo` in FCT/Coarsening/PLBridgeTwo.lean): two piecewise linear stratifications of compact supports in `ℝ²` with refining 2-meshes that
are framed stratified homeomorphic are the unions of corresponding pieces of two geometries of one
combinatorics, with the strata given by one labelling of the pieces.

Expected proof (DD arXiv:2112.14700, proof of Cor 5.6, with a common subdivision of the bases):
take as base points the projections of the vertices of the source triangulation together with the
preimages under the base homeomorphism of the projections of the vertices of the target
triangulation.  Over each gap between consecutive base points, the edges of each triangulation
crossing the strip are affine sections; call a section *essential* if the stratification (with
membership in the support) is not locally constant along the fibre there.  A framed stratified
homeomorphism carries the essential sections of the source onto those of the target, in order.
Choose the target fibre points over base points as images of the source ones, and the remaining
target sections by convexity between consecutive essential ones.

For supports that are not compact this fails: an open triangle and an open square are framed
stratified homeomorphic, but no two finite linear meshes of them have the same combinatorics
(the two cuts meet at a corner in one and not in the other), and there a piecewise linear framed
homeomorphism needs infinitely many pieces accumulating at the corner.

The labelling of the pieces takes values in `Option I` (`none` off the supports), so that the
statement also holds for an empty set of strata. -/
def LinearMeshBridgeTwo : Prop :=
  ∀ (Z W : ∀ k : Fin 3, Set (Fin k → ℝ)) (I : Type) (f : Z (Fin.last 2) → I)
    (g : W (Fin.last 2) → I),
    IsPLStrat f → IsPLStrat g →
    (∃ M : NMesh 2, M.IsBundleTower ∧ M.Refines Z f) →
    (∃ N : NMesh 2, N.IsBundleTower ∧ N.Refines W g) →
    IsCompact (Z ⟨1, by decide⟩) → IsCompact (Z (Fin.last 2)) →
    ∀ E : FramedHomeo Z W, (∀ z, g (E.e _ z) = f z) →
      ∃ (C : Comb) (D D' : Geom C) (S₁ : Set Pos) (S : Set (Pos × Pos))
        (lab : Pos × Pos → Option I),
        0 < C.m ∧ Geom.Inner S₁ S ∧ Z = D.supp S₁ S ∧ W = D'.supp S₁ S ∧
          (∀ z, some (f z) = lab (D.cell z.1)) ∧ ∀ w, some (g w) = lab (D'.cell w.1)

open NMesh in
/-- **The flat framed Hauptvermutung for compact supports in dimension two, from the named Prop**
(DD arXiv:2112.14700, Cor 5.6 for `n = 2`, without the homotopy, compact supports): given
`LinearMeshBridgeTwo`, a framed stratified homeomorphism between piecewise linear stratifications of
compact supports with refining meshes is replaced by a piecewise linear one. -/
theorem flatFramedHauptvermutung_two_of_bridge (hB : LinearMeshBridgeTwo)
    {Z W : ∀ k : Fin 3, Set (Fin k → ℝ)} {I : Type} {f : Z (Fin.last 2) → I}
    {g : W (Fin.last 2) → I} (hf : IsPLStrat f) (hg : IsPLStrat g)
    (hM : ∃ M : NMesh 2, M.IsBundleTower ∧ M.Refines Z f)
    (hN : ∃ N : NMesh 2, N.IsBundleTower ∧ N.Refines W g)
    (hc₁ : IsCompact (Z ⟨1, by decide⟩)) (hc₂ : IsCompact (Z (Fin.last 2)))
    (E : FramedHomeo Z W) (hE : ∀ z, g (E.e _ z) = f z) :
    ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z := by
  obtain ⟨C, D, D', S₁, S, lab, hm, hS, rfl, rfl, hfl, hgl⟩ :=
    hB Z W I f g hf hg hM hN hc₁ hc₂ E hE
  obtain ⟨E', hE', hc⟩ := D.exists_framedHomeo_strat D' hm hS lab
  exact ⟨E', hE', fun z ↦ Option.some_injective _ (by rw [hgl, hc, hfl])⟩

end FCT.Mesh.PLMeshTwo
