module

public import FCT.Coarsening.PLStripTwo

/-!
# The flat framed Hauptvermutung for compact supports in dimension two

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.6 (flat framed
Hauptvermutung) for `n = 2` and compact supports, without the homotopy;
`docs/ReferenceResults.md` row DD25.

* **`linearMeshBridgeTwo`**: the named Prop `PLMeshTwo.LinearMeshBridgeTwo`.  Two piecewise linear
  stratifications of compact supports in `ℝ²` with refining 2-meshes, related by a framed
  stratified homeomorphism, are unions of corresponding pieces of two geometries of one
  combinatorics, with the strata given by one labelling of the pieces.
* **`flatFramedHauptvermutung_two_compact`**: hence such a framed stratified homeomorphism is
  replaced by a piecewise linear one.

The proof follows the plan in the docstring of `LinearMeshBridgeTwo`.  The base points
(`Setup.P`) are the ends of the base, the projections of the source vertices, and the preimages of
the projections of the target vertices.  Over each strip between consecutive base points the
essential sections of `FCT/Coarsening/PLStripTwo.lean` are affine, and the framed homeomorphism
carries them to those of the target strip, in order (`strip_corr`).  The fibre points over a base
point (`Setup.U`) are its essential points together with the ends of the essential sections of
the two neighbouring strips.  The lattice paths of the combinatorics pass through the index pairs of
the ends of the essential sections (`exists_comb`), so these sections are nodes of both geometries
(`Setup.nodeT_D`, `Setup.nodeT_D'`).  The target geometry has the images of the source base and
fibre points.  Corresponding pieces of the two geometries then carry the same labels
(`Setup.cross`), because the label along a fibre is determined by the position relative to a
finite set containing its essential points (`fib_cross`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Classical

namespace FCT.Mesh.PLBridgeTwo

open PLMeshTwo PLStripTwo

/-! ### Lattice paths through prescribed points -/

/-- A path of unit steps, each raising one of two indices by one. -/
def IsPath (N : ℕ) (I J : ℕ → ℕ) : Prop :=
  ∀ k < N, (I (k + 1) = I k + 1 ∧ J (k + 1) = J k) ∨ (I (k + 1) = I k ∧ J (k + 1) = J k + 1)

lemma exists_straight {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    ∃ N I J, I 0 = a ∧ J 0 = b ∧ IsPath N I J ∧ I N = c ∧ J N = d := by
  refine ⟨(c - a) + (d - b), fun k ↦ a + min k (c - a), fun k ↦ b + (k - min k (c - a)),
    by simp, by simp, fun k hk ↦ ?_, by simp only; omega, by simp only; omega⟩
  by_cases h : k < c - a
  · left; simp only; omega
  · right; simp only; omega

lemma exists_path (n : ℕ) : ∀ (a b c d : ℕ) (w : ℕ → ℕ × ℕ), a ≤ c → b ≤ d →
    (∀ i < n, a ≤ (w i).1 ∧ b ≤ (w i).2) → (∀ i < n, (w i).1 ≤ c ∧ (w i).2 ≤ d) →
    (∀ i j, i ≤ j → j < n → (w i).1 ≤ (w j).1 ∧ (w i).2 ≤ (w j).2) →
    ∃ N I J, I 0 = a ∧ J 0 = b ∧ IsPath N I J ∧ I N = c ∧ J N = d ∧
      ∀ i < n, ∃ k ≤ N, I k = (w i).1 ∧ J k = (w i).2 := by
  induction n with
  | zero =>
    intro a b c d w hac hbd _ _ _
    obtain ⟨N, I, J, h₀, h₁, h₂, h₃, h₄⟩ := exists_straight hac hbd
    exact ⟨N, I, J, h₀, h₁, h₂, h₃, h₄, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro a b c d w hac hbd hlo hhi hmono
    obtain ⟨N₁, I₁, J₁, h₀, h₁, h₂, h₃, h₄⟩ := exists_straight (hlo 0 (by omega)).1
      (hlo 0 (by omega)).2
    obtain ⟨N₂, I₂, J₂, g₀, g₁, g₂, g₃, g₄, g₅⟩ := ih (w 0).1 (w 0).2 c d (fun i ↦ w (i + 1))
      (hhi 0 (by omega)).1 (hhi 0 (by omega)).2
      (fun i hi ↦ hmono 0 (i + 1) (by omega) (by omega)) (fun i hi ↦ hhi (i + 1) (by omega))
      (fun i j hij hj ↦ hmono (i + 1) (j + 1) (by omega) (by omega))
    have hI : ∀ k, (if N₁ + k ≤ N₁ then I₁ (N₁ + k) else I₂ (N₁ + k - N₁)) = I₂ k := by
      intro k
      split_ifs with hk
      · obtain rfl : k = 0 := by omega
        rw [Nat.add_zero, h₃, g₀]
      · rw [Nat.add_sub_cancel_left]
    have hJ : ∀ k, (if N₁ + k ≤ N₁ then J₁ (N₁ + k) else J₂ (N₁ + k - N₁)) = J₂ k := by
      intro k
      split_ifs with hk
      · obtain rfl : k = 0 := by omega
        rw [Nat.add_zero, h₄, g₁]
      · rw [Nat.add_sub_cancel_left]
    refine ⟨N₁ + N₂, fun k ↦ if k ≤ N₁ then I₁ k else I₂ (k - N₁),
      fun k ↦ if k ≤ N₁ then J₁ k else J₂ (k - N₁), by simp [h₀], by simp [h₁],
      fun k hk ↦ ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · by_cases hk₁ : k < N₁
      · simp only [show k ≤ N₁ by omega, show k + 1 ≤ N₁ by omega, ite_true]
        exact h₂ k hk₁
      · obtain ⟨j, rfl⟩ : ∃ j, k = N₁ + j := ⟨k - N₁, by omega⟩
        simp only
        rw [hI, hJ, show N₁ + j + 1 = N₁ + (j + 1) by omega, hI, hJ]
        exact g₂ j (by omega)
    · simp only; rw [hI]; exact g₃
    · simp only; rw [hJ]; exact g₄
    · rcases i with _ | i
      · exact ⟨N₁, by omega, by simp [h₃], by simp [h₄]⟩
      · obtain ⟨k, hk, hk₁, hk₂⟩ := g₅ i (by omega)
        refine ⟨N₁ + k, by omega, ?_, ?_⟩
        · simp only; rw [hI]; exact hk₁
        · simp only; rw [hJ]; exact hk₂

/-- **Combinatorics with prescribed lattice points**: for every strip a monotone lattice path
passing through prescribed monotone lattice points. -/
theorem exists_comb (m : ℕ) (c n : ℕ → ℕ) (ia ib : ℕ → ℕ → ℕ)
    (hmono : ∀ l < m, ∀ i j, i ≤ j → j < n l → ia l i ≤ ia l j ∧ ib l i ≤ ib l j)
    (hle : ∀ l < m, ∀ i < n l, ia l i ≤ c l ∧ ib l i ≤ c (l + 1)) :
    ∃ C : Comb, C.m = m ∧ C.c = c ∧ ∃ κ : ℕ → ℕ → ℕ, ∀ l < m, ∀ i < n l,
      κ l i ≤ C.N l ∧ C.I l (κ l i) = ia l i ∧ C.J l (κ l i) = ib l i := by
  classical
  have h : ∀ l, ∃ P : ℕ × (ℕ → ℕ) × (ℕ → ℕ), P.2.1 0 = 0 ∧ P.2.2 0 = 0 ∧
      (l < m → IsPath P.1 P.2.1 P.2.2 ∧ P.2.1 P.1 = c l ∧ P.2.2 P.1 = c (l + 1) ∧
        ∀ i < n l, ∃ k ≤ P.1, P.2.1 k = ia l i ∧ P.2.2 k = ib l i) := by
    intro l
    by_cases hl : l < m
    · obtain ⟨N, I, J, h₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_path (n l) 0 0 (c l) (c (l + 1))
        (fun i ↦ (ia l i, ib l i)) (Nat.zero_le _) (Nat.zero_le _)
        (fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun i hi ↦ hle l hl i hi)
        (fun i j hij hj ↦ hmono l hl i j hij hj)
      exact ⟨(N, I, J), h₀, h₁, fun _ ↦ ⟨h₂, h₃, h₄, h₅⟩⟩
    · exact ⟨(0, fun _ ↦ 0, fun _ ↦ 0), rfl, rfl, fun h ↦ absurd h hl⟩
  choose P hP₀ hP₁ hP using h
  let C : Comb :=
    { m := m
      c := c
      N := fun l ↦ (P l).1
      I := fun l ↦ (P l).2.1
      J := fun l ↦ (P l).2.2
      I_zero := hP₀
      J_zero := hP₁
      step := fun l hl ↦ (hP l hl).1
      I_last := fun l hl ↦ (hP l hl).2.1
      J_last := fun l hl ↦ (hP l hl).2.2.1 }
  refine ⟨C, rfl, rfl, fun l i ↦ if h : l < m ∧ i < n l then
    ((hP l h.1).2.2.2 i h.2).choose else 0, fun l hl i hi ↦ ?_⟩
  simp only [hl, hi, and_self, ↓reduceDIte]
  exact ((hP l hl).2.2.2 i hi).choose_spec

/-! ### Labels of a subset of the plane -/

section Lab

variable {I : Type*}

/-- The labelling of the plane by a stratification of a subset, `none` off the subset. -/
def lab (Z : Set (Fin 2 → ℝ)) (f : Z → I) (v : Fin 2 → ℝ) : Option I :=
  if h : v ∈ Z then some (f ⟨v, h⟩) else none

variable {Z : Set (Fin 2 → ℝ)} {f : Z → I}

lemma lab_of_mem {v : Fin 2 → ℝ} (h : v ∈ Z) : lab Z f v = some (f ⟨v, h⟩) := dite_eq_left_of_eq_true (eq_true h)

lemma lab_of_notMem {v : Fin 2 → ℝ} (h : v ∉ Z) : lab Z f v = none := dite_eq_right_of_eq_false (eq_false h)

lemma lab_ne_none {v : Fin 2 → ℝ} : lab Z f v ≠ none ↔ v ∈ Z := by
  by_cases h : v ∈ Z
  · simp [lab_of_mem h, h]
  · simp [lab_of_notMem h, h]

lemma eventually_lab_none (hZ : IsClosed Z) {v : Fin 2 → ℝ} (h : v ∉ Z) :
    ∀ᶠ v' in 𝓝 v, lab Z f v' = lab Z f v := by
  filter_upwards [hZ.isOpen_compl.mem_nhds h] with v' hv'
  rw [lab_of_notMem h, lab_of_notMem hv']

/-- Essential points of fibres lie in a closed support. -/
lemma mem_of_ess (hZ : IsClosed Z) {x t : ℝ} (ht : t ∈ Ess fun s ↦ lab Z f (pt x s)) :
    pt x t ∈ Z := by
  by_contra h
  exact ht (((continuous_pt continuous_const continuous_id).tendsto t).eventually
    (eventually_lab_none hZ h))

/-- A piecewise linear stratification gives a labelling adapted to its complex. -/
lemma isKLabel_lab {K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)} (hZ : IsClosed Z)
    (hK : ∀ z : Z, ∃ s ∈ K.faces, z.1 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))) ∧
      ∀ v ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 2 → ℝ))),
        ∃ hv : v ∈ Z, f ⟨v, hv⟩ = f z) :
    IsKLabel K (lab Z f) := by
  intro z
  by_cases hz : z ∈ Z
  · obtain ⟨s, hs, hzs, hc⟩ := hK ⟨z, hz⟩
    refine Or.inr ⟨s, hs, hzs, fun v hv ↦ ?_⟩
    obtain ⟨hv', he⟩ := hc v hv
    rw [lab_of_mem hv', lab_of_mem hz, he]
  · exact Or.inl (eventually_lab_none hZ hz)

end Lab

/-! ### Fibres of a framed homeomorphism -/

section Fibre

/-- The top stage of stagewise supports in the plane. -/
abbrev Z2 (Z : ∀ k : Fin 3, Set (Fin k → ℝ)) : Set (Fin 2 → ℝ) := Z (Fin.last 2)

/-- The points of the line in the base stage. -/
def X1 (Z : ∀ k : Fin 3, Set (Fin k → ℝ)) : Set ℝ := {x | (fun _ : Fin 1 ↦ x) ∈ Z ⟨1, by decide⟩}

variable {Z W : ∀ k : Fin 3, Set (Fin k → ℝ)} (E : NMesh.FramedHomeo Z W)

/-- The top stage map of a framed homeomorphism. -/
def E2 (v : Fin 2 → ℝ) (h : v ∈ Z2 Z) : Fin 2 → ℝ := (E.e (Fin.last 2) ⟨v, h⟩).1

/-- The base map of a framed homeomorphism. -/
def e1 (x : ℝ) : ℝ :=
  if h : x ∈ X1 Z then (E.e ⟨1, by decide⟩ ⟨_, h⟩).1 0 else x

/-- The fibre maps of a framed homeomorphism. -/
def hf (x t : ℝ) : ℝ :=
  if h : pt x t ∈ Z2 Z then E2 E _ h 1 else t

lemma E2_mem {v : Fin 2 → ℝ} (h : v ∈ Z2 Z) : E2 E v h ∈ Z2 W := (E.e (Fin.last 2) ⟨v, h⟩).2

lemma e1_apply {x : ℝ} (hx : x ∈ X1 Z) : e1 E x = (E.e ⟨1, by decide⟩ ⟨_, hx⟩).1 0 :=
  dite_eq_left_of_eq_true (eq_true hx)

lemma hf_apply {x t : ℝ} (h : pt x t ∈ Z2 Z) : hf E x t = E2 E _ h 1 :=
  dite_eq_left_of_eq_true (eq_true h)

lemma mem_X1 (hZ : NMesh.FramedHomeo.ProjClosed Z) {v : Fin 2 → ℝ} (hv : v ∈ Z2 Z) :
    v 0 ∈ X1 Z := by
  have hz : Fin.init v ∈ Z ⟨1, by decide⟩ := hZ 1 (by omega) v hv
  have hinit : Fin.init v = fun _ ↦ v 0 := funext fun j ↦ by fin_cases j; rfl
  show (fun _ : Fin 1 ↦ v 0) ∈ Z ⟨1, by decide⟩
  rw [← hinit]; exact hz

/-- **A framed homeomorphism is triangular** in the plane. -/
lemma e_two (hZ : NMesh.FramedHomeo.ProjClosed Z) {v : Fin 2 → ℝ} (hv : v ∈ Z2 Z) :
    E2 E v hv = pt (e1 E (v 0)) (hf E (v 0) (v 1)) := by
  have hz : Fin.init v ∈ Z ⟨1, by decide⟩ := hZ 1 (by omega) v hv
  have hfr := E.framed 1 (by omega) ⟨v, hv⟩ hz
  have hinit : Fin.init v = fun _ ↦ v 0 := funext fun j ↦ by fin_cases j; rfl
  have hx : v 0 ∈ X1 Z := mem_X1 hZ hv
  have h0 : E2 E v hv 0 = e1 E (v 0) := by
    rw [e1_apply E hx]
    have := congrFun hfr 0
    have hs : (⟨Fin.init v, hz⟩ : Z ⟨1, by decide⟩) = ⟨fun _ ↦ v 0, hx⟩ := Subtype.ext hinit
    rw [hs] at this
    exact this
  have hv' : pt (v 0) (v 1) ∈ Z2 Z := (eq_pt v) ▸ hv
  have h1 : E2 E v hv 1 = hf E (v 0) (v 1) := by
    rw [hf_apply E hv']
    have hs : (⟨v, hv⟩ : Z (Fin.last 2)) = ⟨pt (v 0) (v 1), hv'⟩ := Subtype.ext (eq_pt v)
    simp only [E2, hs]
  rw [eq_pt (E2 E v hv), h0, h1]

lemma hf_strictMonoOn (x : ℝ) : StrictMonoOn (hf E x) {t | pt x t ∈ Z2 Z} := by
  intro t ht t' ht' hlt
  rw [hf_apply E ht, hf_apply E ht']
  exact E.mono 1 (by omega) ⟨_, ht⟩ ⟨_, ht'⟩ (funext fun j ↦ by fin_cases j; rfl) hlt

lemma e1_strictMonoOn : StrictMonoOn (e1 E) (X1 Z) := by
  intro x hx x' hx' hlt
  rw [e1_apply E hx, e1_apply E hx']
  exact E.mono 0 (by omega) ⟨_, hx⟩ ⟨_, hx'⟩ (Subsingleton.elim _ _) hlt

lemma continuousOn_e1 : ContinuousOn (e1 E) (X1 Z) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have : (X1 Z).domRestrict (e1 E) =
      fun x : X1 Z ↦ (E.e ⟨1, by decide⟩ ⟨fun _ ↦ x.1, x.2⟩).1 0 :=
    funext fun x ↦ e1_apply E x.2
  rw [this]
  exact (continuous_apply 0).comp (continuous_subtypeVal.comp ((E.e _).continuous.comp
    ((continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _)))

lemma continuousOn_two (hZ : NMesh.FramedHomeo.ProjClosed Z) :
    ContinuousOn (fun v ↦ pt (e1 E (v 0)) (hf E (v 0) (v 1))) (Z2 Z) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have : (Z2 Z).domRestrict (fun v ↦ pt (e1 E (v 0)) (hf E (v 0) (v 1))) =
      fun v : Z2 Z ↦ (E.e (Fin.last 2) v).1 :=
    funext fun v ↦ (e_two E hZ v.2).symm
  rw [this]
  exact continuous_subtypeVal.comp (E.e _).continuous

lemma continuousOn_hf (hZ : NMesh.FramedHomeo.ProjClosed Z) (x : ℝ) :
    ContinuousOn (hf E x) {t | pt x t ∈ Z2 Z} := by
  have h := (continuousOn_two E hZ).comp
    (continuous_pt continuous_const continuous_id).continuousOn (fun t ht ↦ ht)
    (s := {t | pt x t ∈ Z2 Z}) (f := fun t : ℝ ↦ pt x t)
  exact (continuous_apply 1).comp_continuousOn h

lemma mem_two (hZ : NMesh.FramedHomeo.ProjClosed Z) {x t : ℝ} (h : pt x t ∈ Z2 Z) :
    pt (e1 E x) (hf E x t) ∈ Z2 W := by
  have := E2_mem E h
  rw [e_two E hZ h] at this
  exact this

lemma mem_X1_e1 {x : ℝ} (hx : x ∈ X1 Z) : e1 E x ∈ X1 W := by
  rw [e1_apply E hx]
  have hw := (E.e ⟨1, by decide⟩ ⟨_, hx⟩).2
  have : (E.e ⟨1, by decide⟩ ⟨_, hx⟩).1 = fun _ ↦ (E.e ⟨1, by decide⟩ ⟨_, hx⟩).1 0 :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [this] at hw
  exact hw

variable (hZ : NMesh.FramedHomeo.ProjClosed Z)

/-- The base map of the inverse inverts the base map. -/
lemma e1_symm {x : ℝ} (hx : x ∈ X1 Z) : e1 (E.symm hZ) (e1 E x) = x := by
  rw [e1_apply (E.symm hZ) (mem_X1_e1 E hx)]
  have h1 : E.e ⟨1, by decide⟩ ⟨_, hx⟩ =
      (⟨fun _ ↦ e1 E x, mem_X1_e1 E hx⟩ : W ⟨1, by decide⟩) := Subtype.ext (funext fun i ↦
    (congrArg (E.e ⟨1, by decide⟩ ⟨_, hx⟩).1 (Subsingleton.elim i 0)).trans (e1_apply E hx).symm)
  rw [← h1]
  show ((E.e ⟨1, by decide⟩).symm (E.e ⟨1, by decide⟩ ⟨_, hx⟩)).1 0 = x
  rw [Homeomorph.symm_apply_apply]

/-- The base map inverts the base map of the inverse. -/
lemma e1_symm' {y : ℝ} (hy : y ∈ X1 W) : e1 E (e1 (E.symm hZ) y) = y := by
  set z := (E.e ⟨1, by decide⟩).symm ⟨_, hy⟩
  have hz : e1 (E.symm hZ) y = z.1 0 := e1_apply (E.symm hZ) hy
  have hz' : z.1 = fun _ ↦ z.1 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hmem : z.1 0 ∈ X1 Z := by
    show (fun _ : Fin 1 ↦ z.1 0) ∈ Z ⟨1, by decide⟩
    rw [← hz']; exact z.2
  rw [hz, e1_apply E hmem]
  have : (⟨fun _ ↦ z.1 0, hmem⟩ : Z ⟨1, by decide⟩) = z := Subtype.ext hz'.symm
  rw [this, show E.e ⟨1, by decide⟩ z = ⟨_, hy⟩ from (E.e _).apply_symm_apply _]

/-- The inverse top stage map inverts the top stage map. -/
lemma E2_symm {v : Fin 2 → ℝ} (hv : v ∈ Z2 Z) :
    E2 (E.symm hZ) (E2 E v hv) (E2_mem E hv) = v := by
  show ((E.e (Fin.last 2)).symm (E.e (Fin.last 2) ⟨v, hv⟩)).1 = v
  rw [Homeomorph.symm_apply_apply]

lemma E2_symm' {w : Fin 2 → ℝ} (hw : w ∈ Z2 W) :
    E2 E (E2 (E.symm hZ) w hw) (E2_mem (E.symm hZ) hw) = w := by
  show (E.e (Fin.last 2) ((E.e (Fin.last 2)).symm ⟨w, hw⟩)).1 = w
  rw [Homeomorph.apply_symm_apply]

/-- The fibre maps of the inverse invert the fibre maps. -/
lemma hf_symm (hW : NMesh.FramedHomeo.ProjClosed W) {x t : ℝ} (h : pt x t ∈ Z2 Z) :
    hf (E.symm hZ) (e1 E x) (hf E x t) = t := by
  have h1 := E2_symm E hZ h
  have h2 := e_two (E.symm hZ) hW (E2_mem E h)
  rw [h1, e_two E hZ h] at h2
  exact (congrFun h2 1).symm

include hZ in
/-- The fibre maps are onto the fibres of the target. -/
lemma hf_surj (hW : NMesh.FramedHomeo.ProjClosed W) {x s : ℝ} (hx : x ∈ X1 Z)
    (hs : pt (e1 E x) s ∈ Z2 W) :
    ∃ t, pt x t ∈ Z2 Z ∧ hf E x t = s := by
  have hz := e_two (E.symm hZ) hW hs
  have hz0 : E2 (E.symm hZ) _ hs = pt x (hf (E.symm hZ) (e1 E x) s) := by
    rw [hz]; simp only [pt_zero, pt_one]; rw [e1_symm E hZ hx]
  have hmem := E2_mem (E.symm hZ) hs
  refine ⟨hf (E.symm hZ) (e1 E x) s, hz0 ▸ hmem, ?_⟩
  have h1 := E2_symm' E hZ hs
  rw [e_two E hZ hmem] at h1
  have h2 := congrFun h1 1
  rw [hz0] at h2
  simp only [pt_zero, pt_one] at h2
  exact h2

end Fibre

/-! ### Essential points are carried to essential points -/

section Corr

variable {Z W : ∀ k : Fin 3, Set (Fin k → ℝ)} {I : Type*} {f : Z2 Z → I} {g : Z2 W → I}
  (E : NMesh.FramedHomeo Z W) (hZ : NMesh.FramedHomeo.ProjClosed Z)
  (hE : ∀ z, g (E.e _ z) = f z)

include hE in
lemma lab_E2 {v : Fin 2 → ℝ} (hv : v ∈ Z2 Z) : lab (Z2 W) g (E2 E v hv) = lab (Z2 Z) f v := by
  rw [lab_of_mem (E2_mem E hv), lab_of_mem hv]
  exact congrArg some (hE ⟨v, hv⟩)

include hZ hE in
lemma lab_hf {x t : ℝ} (h : pt x t ∈ Z2 Z) :
    lab (Z2 W) g (pt (e1 E x) (hf E x t)) = lab (Z2 Z) f (pt x t) := by
  have := lab_E2 E hE h
  rw [e_two E hZ h] at this
  exact this

include hZ hE in
/-- **Non-essential points go to non-essential points.** -/
lemma hf_notMem_ess {x t : ℝ} (ht : pt x t ∈ Z2 Z)
    (hne : t ∉ Ess fun s ↦ lab (Z2 Z) f (pt x s)) :
    hf E x t ∉ Ess fun s ↦ lab (Z2 W) g (pt (e1 E x) s) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_of_notMem_ess hne)
  have hcd : Icc ((l + t) / 2) ((t + u) / 2) ⊆ Ioo l u := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmem : ∀ r ∈ Icc ((l + t) / 2) ((t + u) / 2), pt x r ∈ Z2 Z := fun r hr ↦ by
    refine (lab_ne_none (f := f)).1 ?_
    have := hsub (hcd hr)
    simp only [mem_ofPred_eq] at this
    rw [this, lab_of_mem ht]
    exact Option.some_ne_none _
  have hivt := intermediate_value_Icc (show (l + t) / 2 ≤ (t + u) / 2 by linarith)
    ((continuousOn_hf E hZ x).mono hmem)
  have hc' : hf E x ((l + t) / 2) < hf E x t :=
    hf_strictMonoOn E x (hmem _ ⟨le_rfl, by linarith⟩) ht (by linarith)
  have hd' : hf E x t < hf E x ((t + u) / 2) :=
    hf_strictMonoOn E x ht (hmem _ ⟨by linarith, le_rfl⟩) (by linarith)
  intro hess
  apply hess
  filter_upwards [Icc_mem_nhds hc' hd'] with s' hs'
  obtain ⟨r, hr, rfl⟩ := hivt hs'
  rw [lab_hf E hZ hE (hmem r hr), lab_hf E hZ hE ht]
  exact hsub (hcd hr)

include hE in
lemma hE_symm : ∀ w, f ((E.symm hZ).e _ w) = g w := fun w ↦ by
  rw [← hE]
  exact congrArg g ((E.e _).apply_symm_apply w)

include hZ hE in
/-- **A framed stratified homeomorphism carries the essential points of each fibre onto those of
the image fibre.** -/
theorem ess_corr (hW : NMesh.FramedHomeo.ProjClosed W) (hZc : IsClosed (Z2 Z))
    (hWc : IsClosed (Z2 W)) {x : ℝ} (hx : x ∈ X1 Z) :
    (Ess fun s ↦ lab (Z2 W) g (pt (e1 E x) s)) = hf E x '' Ess fun s ↦ lab (Z2 Z) f (pt x s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := hf_surj E hZ hW hx (mem_of_ess hWc hs)
    refine ⟨t, ?_, rfl⟩
    by_contra hc
    exact hf_notMem_ess E hZ hE ht hc hs
  · rintro ⟨t, ht, rfl⟩ hc
    have htZ := mem_of_ess hZc ht
    have := hf_notMem_ess (E.symm hZ) hW (hE_symm E hZ hE) (mem_two E hZ htZ) (fun h ↦ h hc)
    rw [e1_symm E hZ hx, hf_symm E hZ hW htZ] at this
    exact this ht

end Corr

/-! ### Sorted finite sets and positions -/

/-- Two strictly increasing enumerations of the same finite set, up to a strictly increasing map,
agree. -/
lemma sorted_eq {g g' : ℕ → ℝ} {n n' : ℕ} {H : ℝ → ℝ} {S : Set ℝ}
    (hg : ∀ i j, i < j → j < n → g i < g j) (hg' : ∀ i j, i < j → j < n' → g' i < g' j)
    (hH : StrictMonoOn H S) (hgS : ∀ i < n, g i ∈ S) (h : g' '' Iio n' = H '' (g '' Iio n)) :
    n' = n ∧ ∀ i < n, g' i = H (g i) := by
  let G : Fin n → ℝ := fun i ↦ H (g i)
  let G' : Fin n' → ℝ := fun i ↦ g' i
  have hG : StrictMono G := fun i j hij ↦ hH (hgS i i.2) (hgS j j.2) (hg i j hij j.2)
  have hG' : StrictMono G' := fun i j hij ↦ hg' i j hij j.2
  have hr : range G' = range G := by
    have h1 : range G' = g' '' Iio n' := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    have h2 : range G = H '' (g '' Iio n) := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact ⟨g i, ⟨i, i.2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [h1, h2, h]
  have hcard : n' = n := by
    have h1 := Set.ncard_range_of_injective hG'.injective
    have h2 := Set.ncard_range_of_injective hG.injective
    rw [hr, h2] at h1
    simpa using h1.symm
  subst hcard
  have := (StrictMono.range_inj_of_wellFoundedLT hG' hG).1 hr
  exact ⟨rfl, fun i hi ↦ congrFun this ⟨i, hi⟩⟩

/-- **Labellings of two lines related by a strictly increasing bijection of their supports agree
at points in the same position relative to corresponding finite sets containing the essential
points.** -/
lemma fib_cross {I : Type*} {ψ ψ' : ℝ → Option I} {H : ℝ → ℝ}
    (hH : StrictMonoOn H {t | ψ t ≠ none}) (hψ : ∀ t, ψ t ≠ none → ψ' (H t) = ψ t)
    (hsurj : ∀ s, ψ' s ≠ none → ∃ t, ψ t ≠ none ∧ H t = s)
    {g g' : ℕ → ℝ} {n : ℕ} (hg : ∀ i < n, ψ (g i) ≠ none) (hg' : ∀ i < n, g' i = H (g i))
    (hE : ∀ t ∈ Ess ψ, ∃ i < n, g i = t) (hE' : ∀ t ∈ Ess ψ', ∃ i < n, g' i = t)
    {t t' : ℝ} (h : cnt g n t = cnt g' n t') : ψ t = ψ' t' := by
  have hc : ∀ t, ψ t ≠ none → cnt g' n (H t) = cnt g n t := by
    intro t ht
    refine Prod.ext ?_ ?_ <;> simp only [cnt] <;>
      refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_) <;>
      rw [hg' i (Finset.mem_range.1 hi)]
    · exact hH.lt_iff_lt (hg i (Finset.mem_range.1 hi)) ht
    · exact hH.le_iff_le (hg i (Finset.mem_range.1 hi)) ht
  by_cases ht : ψ t = none
  · by_cases ht' : ψ' t' = none
    · rw [ht, ht']
    · obtain ⟨t₁, ht₁, rfl⟩ := hsurj t' ht'
      exact absurd (ht ▸ eq_of_cnt_eq hE ((hc t₁ ht₁).symm.trans h.symm)) ht₁
  · rw [← hψ t ht]
    exact eq_of_cnt_eq hE' ((hc t ht).trans h)

/-! ### Essential sections under a framed homeomorphism -/

section StripCorr

variable {Z W : ∀ k : Fin 3, Set (Fin k → ℝ)} {I : Type*} {f : Z2 Z → I} {g : Z2 W → I}
  (E : NMesh.FramedHomeo Z W) (hZ : NMesh.FramedHomeo.ProjClosed Z)
  (hW : NMesh.FramedHomeo.ProjClosed W) (hE : ∀ z, g (E.e _ z) = f z)
  (hZc : IsClosed (Z2 Z)) (hWc : IsClosed (Z2 W))
  {K L : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)} {F G : Finset (Finset (Fin 2 → ℝ))}
  (hφ : IsKLabel K (lab (Z2 Z) f)) (hψ : IsKLabel L (lab (Z2 W) g)) {p q : ℝ}
  (hS : Strip K F p q) (hT : Strip L G (e1 E p) (e1 E q)) (hpq : Icc p q ⊆ X1 Z)

include hZc hφ hS in
/-- The ends of the essential sections lie in the support. -/
lemma ends_mem {i : ℕ} (hi : i < essN F p q (lab (Z2 Z) f)) :
    pt p (essσ F p q (lab (Z2 Z) f) i).1 ∈ Z2 Z ∧ pt q (essσ F p q (lab (Z2 Z) f) i).2 ∈ Z2 Z := by
  set e := essσ F p q (lab (Z2 Z) f) i
  have hsub : Icc p q ⊆ (fun x ↦ pt x (lin p q e x)) ⁻¹' Z2 Z := by
    rw [← closure_Ioo hS.lt.ne]
    refine closure_minimal (fun x hx ↦ ?_) (hZc.preimage (continuous_pt_lin e))
    refine mem_of_ess hZc (f := f) ?_
    rw [ess_eq_image hS hφ hx]
    exact ⟨i, hi, rfl⟩
  have h₁ := hsub (left_mem_Icc.2 hS.lt.le)
  have h₂ := hsub (right_mem_Icc.2 hS.lt.le)
  simp only [mem_preimage, lin_left, lin_right hS.lt] at h₁ h₂
  exact ⟨h₁, h₂⟩

lemma e1_mem_Ioo (hpq : Icc p q ⊆ X1 Z) {x : ℝ} (hx : x ∈ Ioo p q) :
    e1 E x ∈ Ioo (e1 E p) (e1 E q) :=
  ⟨e1_strictMonoOn E (hpq (left_mem_Icc.2 (hx.1.trans hx.2).le)) (hpq (Ioo_subset_Icc_self hx)) hx.1,
    e1_strictMonoOn E (hpq (Ioo_subset_Icc_self hx)) (hpq (right_mem_Icc.2 (hx.1.trans hx.2).le))
      hx.2⟩

include hZ hW hE hZc hWc hφ hψ hS hT hpq in
/-- **The essential sections correspond under a framed stratified homeomorphism.** -/
theorem strip_corr :
    essN G (e1 E p) (e1 E q) (lab (Z2 W) g) = essN F p q (lab (Z2 Z) f) ∧
      ∀ i < essN F p q (lab (Z2 Z) f), ∀ x ∈ Ioo p q,
        lin (e1 E p) (e1 E q) (essσ G (e1 E p) (e1 E q) (lab (Z2 W) g) i) (e1 E x) =
          hf E x (lin p q (essσ F p q (lab (Z2 Z) f) i) x) := by
  have key : ∀ x ∈ Ioo p q,
      essN G (e1 E p) (e1 E q) (lab (Z2 W) g) = essN F p q (lab (Z2 Z) f) ∧
      ∀ i < essN F p q (lab (Z2 Z) f),
        lin (e1 E p) (e1 E q) (essσ G (e1 E p) (e1 E q) (lab (Z2 W) g) i) (e1 E x) =
          hf E x (lin p q (essσ F p q (lab (Z2 Z) f) i) x) := by
    intro x hx
    have hx' := e1_mem_Ioo E hpq hx
    have h := ess_corr E hZ hE hW hZc hWc (hpq (Ioo_subset_Icc_self hx))
    rw [ess_eq_image hT hψ hx', ess_eq_image hS hφ hx] at h
    refine sorted_eq (fun i j hij hj ↦ essσ_lt hS hij hj hx)
      (fun i j hij hj ↦ essσ_lt hT hij hj hx') (hf_strictMonoOn E x) (fun i hi ↦ ?_) h
    refine mem_of_ess hZc (f := f) ?_
    rw [ess_eq_image hS hφ hx]
    exact ⟨i, hi, rfl⟩
  exact ⟨(key _ (mid_mem hS.lt)).1, fun i hi x hx ↦ (key x hx).2 i hi⟩

include hZ hW hE hZc hWc hφ hψ hS hT hpq in
/-- **The ends of corresponding essential sections correspond.** -/
theorem strip_ends {i : ℕ} (hi : i < essN F p q (lab (Z2 Z) f)) :
    hf E p (essσ F p q (lab (Z2 Z) f) i).1 = (essσ G (e1 E p) (e1 E q) (lab (Z2 W) g) i).1 ∧
      hf E q (essσ F p q (lab (Z2 Z) f) i).2 = (essσ G (e1 E p) (e1 E q) (lab (Z2 W) g) i).2 := by
  set e := essσ F p q (lab (Z2 Z) f) i
  set e' := essσ G (e1 E p) (e1 E q) (lab (Z2 W) g) i
  obtain ⟨-, hcor⟩ := strip_corr E hZ hW hE hZc hWc hφ hψ hS hT hpq
  obtain ⟨hm₁, hm₂⟩ := ends_mem hZc hφ hS hi
  have hγ : ∀ x ∈ Ioo p q, pt x (lin p q e x) ∈ Z2 Z := fun x hx ↦ by
    refine mem_of_ess hZc (f := f) ?_
    rw [ess_eq_image hS hφ hx]
    exact ⟨i, hi, rfl⟩
  have hΨ := continuousOn_two E hZ
  have lim : ∀ (L : Filter ℝ) [L.NeBot] (y : ℝ), y ∈ Icc p q → Ioo p q ∈ L → L ≤ 𝓝 y →
      pt y (lin p q e y) ∈ Z2 Z →
      hf E y (lin p q e y) = lin (e1 E p) (e1 E q) e' (e1 E y) := by
    intro L _ y hy hL hLy hmem
    have T1 : Tendsto (fun x ↦ pt (e1 E x) (hf E x (lin p q e x))) L
        (𝓝 (pt (e1 E y) (hf E y (lin p q e y)))) := by
      have hg : Tendsto (fun x ↦ pt x (lin p q e x)) L (𝓝[Z2 Z] (pt y (lin p q e y))) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_pt_lin e).tendsto y).mono_left hLy,
          Filter.mem_of_superset hL fun x hx ↦ hγ x hx⟩
      exact (hΨ _ hmem).tendsto.comp hg
    have he1 : Tendsto (e1 E) L (𝓝 (e1 E y)) := by
      have := (continuousOn_e1 E y (hpq hy)).tendsto
      refine this.mono_left (le_inf hLy ?_)
      rw [le_principal_iff]
      exact Filter.mem_of_superset hL fun x hx ↦ hpq (Ioo_subset_Icc_self hx)
    have T2 : Tendsto (fun x ↦ pt (e1 E x) (hf E x (lin p q e x))) L
        (𝓝 (pt (e1 E y) (lin (e1 E p) (e1 E q) e' (e1 E y)))) := by
      refine Tendsto.congr' (Filter.mem_of_superset hL fun x hx ↦ ?_)
        (((continuous_pt_lin e').tendsto (e1 E y)).comp he1)
      simp only [Function.comp, mem_ofPred_eq]
      rw [hcor i hi x hx]
    have := congrFun (tendsto_nhds_unique T1 T2) 1
    simpa using this
  constructor
  · have := lim (𝓝[>] p) p (left_mem_Icc.2 hS.lt.le) (Ioo_mem_nhdsGT hS.lt) nhdsWithin_le_nhds
      (by rw [lin_left]; exact hm₁)
    rw [lin_left, lin_left] at this
    exact this
  · have := lim (𝓝[<] q) q (right_mem_Icc.2 hS.lt.le) (Ioo_mem_nhdsLT hS.lt) nhdsWithin_le_nhds
      (by rw [lin_right hS.lt]; exact hm₂)
    rw [lin_right hS.lt, lin_right hT.lt] at this
    exact this

end StripCorr

/-! ### Positions in an interval of base points -/

/-- The positions over the base points `p 0, …, p (m - 1)`. -/
def InBase (m : ℕ) : Set Pos := {P | ∃ l, (P = .node l ∧ l < m) ∨ (P = .gap l ∧ l + 1 < m)}

lemma mem_Icc_iff_inBase {m : ℕ} {p : ℕ → ℝ} (hp : SOrdered m p) (hm : 0 < m) (x : ℝ) :
    x ∈ Icc (p 0) (p (m - 1)) ↔ pos m p x ∈ InBase m := by
  have hP := posSpec_pos m p x
  revert hP
  generalize pos m p x = P
  intro hP
  cases P with
  | below =>
    have hP : x < p 0 := hP
    simp only [InBase, mem_ofPred_eq, reduceCtorEq, false_and, or_self, exists_false, iff_false]
    exact fun h ↦ absurd h.1 (not_le.2 hP)
  | above =>
    have hP : p m < x := hP
    simp only [InBase, mem_ofPred_eq, reduceCtorEq, false_and, or_self, exists_false, iff_false]
    exact fun h ↦ absurd (h.2.trans_lt ((hp.lt (show m - 1 < m by omega) le_rfl).trans hP))
      (lt_irrefl _)
  | node l =>
    obtain ⟨hl, rfl⟩ := hP
    simp only [InBase, mem_ofPred_eq, Pos.node.injEq, reduceCtorEq, false_and, or_false,
      exists_eq_left']
    constructor
    · intro h; by_contra hc
      exact absurd h.2 (not_le.2 (hp.lt (show m - 1 < l by omega) hl))
    · intro h
      exact ⟨hp.le (Nat.zero_le _) hl, hp.le (by omega) (by omega)⟩
  | gap l =>
    obtain ⟨hl, h₁, h₂⟩ := hP
    simp only [InBase, mem_ofPred_eq, Pos.gap.injEq, reduceCtorEq, false_and, false_or,
      exists_eq_left']
    constructor
    · intro h; by_contra hc
      have : l = m - 1 := by omega
      subst this
      exact absurd h.2 (not_le.2 h₁)
    · intro h
      exact ⟨(hp.le (Nat.zero_le _) hl.le).trans h₁.le, h₂.le.trans (hp.le (by omega) (by omega))⟩

/-! ### Indices in sorted lists -/

/-- The index of `t` among `u 0, …, u c` (junk `0`). -/
def idxOf (u : ℕ → ℝ) (c : ℕ) (t : ℝ) : ℕ := if h : ∃ j ≤ c, u j = t then Nat.find h else 0

lemma idxOf_spec {u : ℕ → ℝ} {c : ℕ} {t : ℝ} (h : ∃ j ≤ c, u j = t) :
    idxOf u c t ≤ c ∧ u (idxOf u c t) = t := by
  simp only [idxOf, h, ↓reduceDIte]
  exact Nat.find_spec h

lemma idxOf_mono {u : ℕ → ℝ} {c : ℕ} (hu : SOrdered c u) {t t' : ℝ} (h : ∃ j ≤ c, u j = t)
    (h' : ∃ j ≤ c, u j = t') (htt : t ≤ t') : idxOf u c t ≤ idxOf u c t' := by
  obtain ⟨h₁, h₂⟩ := idxOf_spec h
  obtain ⟨h₁', h₂'⟩ := idxOf_spec h'
  by_contra hc
  have := hu.lt (not_le.1 hc) h₁
  rw [h₂, h₂'] at this
  exact absurd htt (not_le.2 this)

/-! ### Pieces of a geometry -/

lemma cell_node {C : Comb} {D : Geom C} {v : Fin 2 → ℝ} {l : ℕ} (h : pos C.m D.p (v 0) = .node l) :
    D.cell v = (.node l, pos (C.c l) (D.u l) (v 1)) := by
  unfold Geom.cell; rw [h]

lemma cell_gap {C : Comb} {D : Geom C} {v : Fin 2 → ℝ} {l : ℕ} (h : pos C.m D.p (v 0) = .gap l) :
    D.cell v = (.gap l, pos (C.N l) (fun k ↦ Geom.nodeT D D l k (v 0)) (v 1)) := by
  unfold Geom.cell; rw [h]

/-! ### The construction -/

/-- **The data of the comparison**: two compact piecewise linear stratifications of the plane with
adapted labellings, stagewise supports with an interval as base and nonempty fibres, and a framed
stratified homeomorphism. -/
structure Setup where
  Z : ∀ k : Fin 3, Set (Fin k → ℝ)
  W : ∀ k : Fin 3, Set (Fin k → ℝ)
  I : Type
  f : Z2 Z → I
  g : Z2 W → I
  E : NMesh.FramedHomeo Z W
  hE : ∀ z, g (E.e _ z) = f z
  K : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)
  L : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ)
  F : Finset (Finset (Fin 2 → ℝ))
  G : Finset (Finset (Fin 2 → ℝ))
  hF : ∀ s, s ∈ F ↔ s ∈ K.faces
  hG : ∀ s, s ∈ G ↔ s ∈ L.faces
  hK : IsKLabel K (lab (Z2 Z) f)
  hL : IsKLabel L (lab (Z2 W) g)
  hZ : NMesh.FramedHomeo.ProjClosed Z
  hW : NMesh.FramedHomeo.ProjClosed W
  hZk : IsCompact (Z2 Z)
  hWc : IsClosed (Z2 W)
  a : ℝ
  b : ℝ
  hab : a ≤ b
  hX : X1 Z = Icc a b
  hne : ∀ x ∈ Icc a b, ∃ t, pt x t ∈ Z2 Z

namespace Setup

variable (S : Setup)

/-- The source labelling. -/
abbrev φ : (Fin 2 → ℝ) → Option S.I := lab (Z2 S.Z) S.f

/-- The target labelling. -/
abbrev φ' : (Fin 2 → ℝ) → Option S.I := lab (Z2 S.W) S.g

/-- The base map. -/
abbrev e : ℝ → ℝ := e1 S.E

/-- The fibre maps. -/
abbrev fm : ℝ → ℝ → ℝ := hf S.E

lemma hZc : IsClosed (Z2 S.Z) := S.hZk.isClosed

lemma X1W : X1 S.W = Icc (S.e S.a) (S.e S.b) := by
  have hmono := e1_strictMonoOn S.E
  rw [S.hX] at hmono
  ext y
  constructor
  · intro hy
    have hx : e1 (S.E.symm S.hZ) y ∈ Icc S.a S.b := S.hX ▸ mem_X1_e1 (S.E.symm S.hZ) hy
    rw [← e1_symm' S.E S.hZ hy]
    exact ⟨hmono.monotoneOn (left_mem_Icc.2 S.hab) hx hx.1,
      hmono.monotoneOn hx (right_mem_Icc.2 S.hab) hx.2⟩
  · intro hy
    have hc : ContinuousOn S.e (Icc S.a S.b) := S.hX ▸ continuousOn_e1 S.E
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc S.hab hc hy
    exact mem_X1_e1 S.E (S.hX ▸ hx)

lemma lab_none {v : Fin 2 → ℝ} (hv : v 0 ∉ Icc S.a S.b) : S.φ v = none :=
  lab_of_notMem fun h ↦ hv (S.hX ▸ mem_X1 S.hZ h)

lemma lab'_none {w : Fin 2 → ℝ} (hw : w 0 ∉ Icc (S.e S.a) (S.e S.b)) : S.φ' w = none :=
  lab_of_notMem fun h ↦ hw (S.X1W ▸ mem_X1 S.hW h)

lemma ess_empty {x : ℝ} (hx : x ∉ Icc S.a S.b) (t : ℝ) : t ∉ Ess fun s ↦ S.φ (pt x s) :=
  fun h ↦ h (Eventually.of_forall fun s ↦ by
    show S.φ _ = S.φ _
    rw [S.lab_none hx, S.lab_none hx])

/-- Every fibre over the base has an essential point, its top. -/
lemma exists_ess {x : ℝ} (hx : x ∈ Icc S.a S.b) : ∃ t, t ∈ Ess fun s ↦ S.φ (pt x s) := by
  set T := {t | pt x t ∈ Z2 S.Z}
  have hT : IsClosed T := S.hZc.preimage (continuous_pt continuous_const continuous_id)
  have hbdd : BddAbove T := by
    obtain ⟨M, hM⟩ := (S.hZk.image (continuous_apply 1)).isBounded.bddAbove
    exact ⟨M, fun t ht ↦ hM ⟨pt x t, ht, rfl⟩⟩
  have hTne : T.Nonempty := S.hne x hx
  have hmem := hT.csSup_mem hTne hbdd
  refine ⟨sSup T, fun hev ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hd : dist (sSup T + ε / 2) (sSup T) < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have h1 : lab (Z2 S.Z) S.f (pt x (sSup T + ε / 2)) = lab (Z2 S.Z) S.f (pt x (sSup T)) :=
    hball hd
  rw [lab_of_mem hmem] at h1
  have h2 : pt x (sSup T + ε / 2) ∈ Z2 S.Z := (lab_ne_none (f := S.f)).1 (by
    rw [h1]; exact Option.some_ne_none _)
  linarith [le_csSup hbdd h2]

/-! #### Base points -/

/-- The projections of the vertices of a finite set of faces. -/
def proj (F : Finset (Finset (Fin 2 → ℝ))) : Finset ℝ := F.biUnion fun s ↦ s.image (· 0)

lemma mem_proj {F : Finset (Finset (Fin 2 → ℝ))} {s : Finset (Fin 2 → ℝ)} (hs : s ∈ F)
    {w : Fin 2 → ℝ} (hw : w ∈ s) : w 0 ∈ proj F :=
  Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem _ hw⟩

/-- **The base points**: the ends of the base, the projections of the vertices of the source
complex over the base, and the preimages of the projections of the vertices of the target complex
over the target base. -/
def P : Finset ℝ :=
  insert S.a (insert S.b ((proj S.F).filter (· ∈ X1 S.Z) ∪
    ((proj S.G).filter (· ∈ X1 S.W)).image (e1 (S.E.symm S.hZ))))

lemma P_sub {x : ℝ} (hx : x ∈ S.P) : x ∈ Icc S.a S.b := by
  simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hx
  rcases hx with rfl | rfl | ⟨-, hx⟩ | ⟨y, ⟨-, hy⟩, rfl⟩
  · exact left_mem_Icc.2 S.hab
  · exact right_mem_Icc.2 S.hab
  · exact S.hX ▸ hx
  · exact S.hX ▸ mem_X1_e1 (S.E.symm S.hZ) hy

/-- The number of base points of the base. -/
abbrev m : ℕ := S.P.card

lemma m_pos : 0 < S.m := Finset.card_pos.2 ⟨S.a, Finset.mem_insert_self _ _⟩

/-- The sorted base points, with one more point `b + 1` at the end. -/
def p (l : ℕ) : ℝ := if h : l < S.m then S.P.orderEmbOfFin rfl ⟨l, h⟩ else S.b + 1

lemma p_of_lt {l : ℕ} (hl : l < S.m) : S.p l = S.P.orderEmbOfFin rfl ⟨l, hl⟩ := dite_eq_left_of_eq_true (eq_true hl)

lemma p_of_ge {l : ℕ} (hl : S.m ≤ l) : S.p l = S.b + 1 := dite_eq_right_of_eq_false (eq_false (not_lt.2 hl))

lemma p_mem {l : ℕ} (hl : l < S.m) : S.p l ∈ S.P := by
  rw [S.p_of_lt hl]; exact Finset.orderEmbOfFin_mem _ _ _

lemma p_Icc {l : ℕ} (hl : l < S.m) : S.p l ∈ Icc S.a S.b := S.P_sub (S.p_mem hl)

lemma p_lt_iff {i j : ℕ} (hi : i < S.m) (hj : j < S.m) : S.p i < S.p j ↔ i < j := by
  rw [S.p_of_lt hi, S.p_of_lt hj, OrderEmbedding.lt_iff_lt]
  exact Fin.lt_def

lemma p_lt {l : ℕ} (hl : l < S.m) : S.p l < S.p (l + 1) := by
  by_cases h : l + 1 < S.m
  · exact (S.p_lt_iff hl h).2 (Nat.lt_succ_self l)
  · rw [S.p_of_ge (not_lt.1 h)]
    linarith [(S.p_Icc hl).2]

lemma exists_p {x : ℝ} (hx : x ∈ S.P) : ∃ l < S.m, S.p l = x := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S.P rfl] at hx
  obtain ⟨⟨l, hl⟩, rfl⟩ := hx
  exact ⟨l, hl, S.p_of_lt hl⟩

lemma p_zero : S.p 0 = S.a := by
  rw [S.p_of_lt S.m_pos, Finset.orderEmbOfFin_zero rfl S.m_pos]
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    (Finset.le_min' _ _ _ fun y hy ↦ (S.P_sub hy).1)

lemma p_last : S.p (S.m - 1) = S.b := by
  rw [S.p_of_lt (Nat.sub_lt S.m_pos one_pos)]
  refine (Finset.orderEmbOfFin_last (s := S.P) rfl S.m_pos).trans ?_
  exact le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ (S.P_sub hy).2)
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))

lemma sOrdered_p : SOrdered S.m S.p := fun _ hl ↦ S.p_lt hl

lemma notMem_Ioo {l : ℕ} (hl : l + 1 < S.m) {x : ℝ} (hx : x ∈ S.P) :
    x ∉ Ioo (S.p l) (S.p (l + 1)) := by
  obtain ⟨j, hj, rfl⟩ := S.exists_p hx
  rintro ⟨h₁, h₂⟩
  rw [S.p_lt_iff (by omega) hj] at h₁
  rw [S.p_lt_iff hj hl] at h₂
  omega

lemma Icc_sub {l : ℕ} (hl : l + 1 < S.m) : Icc (S.p l) (S.p (l + 1)) ⊆ X1 S.Z := by
  rw [S.hX]
  exact Icc_subset_Icc (S.p_Icc (by omega)).1 (S.p_Icc hl).2

/-- The strips between consecutive base points carry no vertex of the source complex. -/
lemma stripS {l : ℕ} (hl : l + 1 < S.m) : Strip S.K S.F (S.p l) (S.p (l + 1)) where
  lt := S.p_lt (by omega)
  faces := S.hF
  novert s hs w hw hx := S.notMem_Ioo hl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_proj hs hw,
      S.Icc_sub hl (Ioo_subset_Icc_self hx)⟩)))) hx

/-- The image strips carry no vertex of the target complex. -/
lemma stripT {l : ℕ} (hl : l + 1 < S.m) : Strip S.L S.G (S.e (S.p l)) (S.e (S.p (l + 1))) where
  lt := e1_strictMonoOn S.E (S.Icc_sub hl (left_mem_Icc.2 (S.p_lt (by omega)).le))
    (S.Icc_sub hl (right_mem_Icc.2 (S.p_lt (by omega)).le)) (S.p_lt (by omega))
  faces := S.hG
  novert s hs w hw hx := by
    have hc : ContinuousOn S.e (Icc (S.p l) (S.p (l + 1))) :=
      (continuousOn_e1 S.E).mono (S.Icc_sub hl)
    obtain ⟨x, hxI, hxe⟩ := intermediate_value_Icc (S.p_lt (by omega)).le hc
      (Ioo_subset_Icc_self hx)
    have hxX := S.Icc_sub hl hxI
    have hwX : w 0 ∈ X1 S.W := hxe ▸ mem_X1_e1 S.E hxX
    have hP : e1 (S.E.symm S.hZ) (w 0) ∈ S.P :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_proj hs hw, hwX⟩))))
    rw [← hxe, e1_symm S.E S.hZ hxX] at hP
    refine S.notMem_Ioo hl hP ⟨hxI.1.lt_of_ne fun h ↦ ?_, hxI.2.lt_of_ne fun h ↦ ?_⟩
    · rw [← h] at hxe; exact hx.1.ne hxe
    · rw [h] at hxe; exact hx.2.ne' hxe

/-! #### Essential sections and fibre points -/

/-- The number of essential sections over the strip `l`. -/
abbrev nS (l : ℕ) : ℕ := essN S.F (S.p l) (S.p (l + 1)) S.φ

/-- The essential sections over the strip `l`. -/
abbrev σS (l : ℕ) : ℕ → ℝ × ℝ := essσ S.F (S.p l) (S.p (l + 1)) S.φ

lemma nS_eq_zero {l : ℕ} (hl : ¬ l + 1 < S.m) : S.nS l = 0 := by
  have hb : S.b < (S.p l + S.p (l + 1)) / 2 := by
    rw [S.p_of_ge (show S.m ≤ l + 1 by omega)]
    by_cases h : l < S.m
    · obtain rfl : l = S.m - 1 := by omega
      rw [S.p_last]; linarith
    · rw [S.p_of_ge (not_lt.1 h)]; linarith
  rw [nS, essN, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  exact S.ess_empty (fun h ↦ absurd h.2 (not_le.2 hb)) _ (mem_essA.1 he).2

lemma real_of_lt_nS {l i : ℕ} (hi : i < S.nS l) : l + 1 < S.m := by
  by_contra h; rw [S.nS_eq_zero h] at hi; exact Nat.not_lt_zero _ hi

/-- **The fibre points over the base point `l`**: the essential points and the ends of the
essential sections of the two neighbouring strips. -/
def U (l : ℕ) : Finset ℝ :=
  (vFin S.F (S.p l)).filter (· ∈ Ess fun s ↦ S.φ (pt (S.p l) s)) ∪
    (Finset.range (S.nS l)).image (fun i ↦ (S.σS l i).1) ∪
      (if 0 < l then (Finset.range (S.nS (l - 1))).image (fun i ↦ (S.σS (l - 1) i).2) else ∅)

lemma ess_sub_U (l : ℕ) {t : ℝ} (ht : t ∈ Ess fun s ↦ S.φ (pt (S.p l) s)) : t ∈ S.U l :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2
    ⟨ess_subset_vFin S.hF S.hK _ ht, ht⟩))

lemma left_mem_U {l i : ℕ} (hi : i < S.nS l) : (S.σS l i).1 ∈ S.U l :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_range.2 hi)))

lemma right_mem_U {l i : ℕ} (hi : i < S.nS l) : (S.σS l i).2 ∈ S.U (l + 1) := by
  refine Finset.mem_union_right _ ?_
  simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)

lemma U_fib {l : ℕ} (hl : l < S.m) {t : ℝ} (ht : t ∈ S.U l) : pt (S.p l) t ∈ Z2 S.Z := by
  simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ht
  rcases ht with (⟨-, ht⟩ | ⟨i, hi, rfl⟩) | ht
  · exact mem_of_ess S.hZc ht
  · exact (ends_mem S.hZc S.hK (S.stripS (S.real_of_lt_nS hi)) hi).1
  · split_ifs at ht with h0
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      have hi' := Finset.mem_range.1 hi
      exact (ends_mem S.hZc S.hK (S.stripS (S.real_of_lt_nS hi')) hi').2
    · exact absurd ht (Finset.notMem_empty _)

lemma U_nonempty {l : ℕ} (hl : l < S.m) : (S.U l).Nonempty := by
  obtain ⟨t, ht⟩ := S.exists_ess (S.p_Icc hl)
  exact ⟨t, S.ess_sub_U l ht⟩

/-- The number of fibre points over the base point `l`, minus one. -/
def c (l : ℕ) : ℕ := if l < S.m then (S.U l).card - 1 else 0

/-- The sorted fibre points over the base point `l`. -/
def u (l i : ℕ) : ℝ :=
  if h : l < S.m ∧ i < (S.U l).card then (S.U l).orderEmbOfFin rfl ⟨i, h.2⟩ else 0

lemma card_U {l : ℕ} (hl : l < S.m) : (S.U l).card = S.c l + 1 := by
  have := (S.U_nonempty hl).card_pos
  rw [c, ite_eq_left_of_eq_true _ _ (eq_true hl)]; omega

lemma u_of_lt {l i : ℕ} (hl : l < S.m) (hi : i ≤ S.c l) :
    S.u l i = (S.U l).orderEmbOfFin rfl ⟨i, by rw [S.card_U hl]; omega⟩ := by
  rw [u, dite_eq_left_of_eq_true (eq_true ⟨hl, by rw [S.card_U hl]; omega⟩)]

lemma u_mem {l i : ℕ} (hl : l < S.m) (hi : i ≤ S.c l) : S.u l i ∈ S.U l := by
  rw [S.u_of_lt hl hi]; exact Finset.orderEmbOfFin_mem _ _ _

lemma exists_u {l : ℕ} (hl : l < S.m) {t : ℝ} (ht : t ∈ S.U l) : ∃ i ≤ S.c l, S.u l i = t := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (S.U l) rfl] at ht
  obtain ⟨⟨i, hi⟩, rfl⟩ := ht
  have hi' : i ≤ S.c l := by rw [S.card_U hl] at hi; omega
  exact ⟨i, hi', S.u_of_lt hl hi'⟩

lemma u_lt {l : ℕ} {i : ℕ} (hi : i < S.c l) : S.u l i < S.u l (i + 1) := by
  have hl' : l < S.m := by
    by_contra h; rw [c, ite_eq_right_of_eq_false _ _ (eq_false h)] at hi; exact Nat.not_lt_zero _ hi
  rw [S.u_of_lt hl' hi.le, S.u_of_lt hl' hi]
  exact OrderEmbedding.strictMono _ (show (⟨i, _⟩ : Fin _) < ⟨i + 1, _⟩ from Nat.lt_succ_self i)

lemma sOrdered_u (l : ℕ) : SOrdered (S.c l) (S.u l) := fun _ hi ↦ S.u_lt hi

lemma u_fib {l i : ℕ} (hl : l < S.m) (hi : i ≤ S.c l) : pt (S.p l) (S.u l i) ∈ Z2 S.Z :=
  S.U_fib hl (S.u_mem hl hi)

/-- The index of the left end of an essential section. -/
def ia (l i : ℕ) : ℕ := idxOf (S.u l) (S.c l) (S.σS l i).1

/-- The index of the right end of an essential section. -/
def ib (l i : ℕ) : ℕ := idxOf (S.u (l + 1)) (S.c (l + 1)) (S.σS l i).2

lemma ia_spec {l i : ℕ} (hl : l < S.m) (hi : i < S.nS l) :
    S.ia l i ≤ S.c l ∧ S.u l (S.ia l i) = (S.σS l i).1 :=
  idxOf_spec (S.exists_u hl (S.left_mem_U hi))

lemma ib_spec {l i : ℕ} (hi : i < S.nS l) :
    S.ib l i ≤ S.c (l + 1) ∧ S.u (l + 1) (S.ib l i) = (S.σS l i).2 :=
  idxOf_spec (S.exists_u (S.real_of_lt_nS hi) (S.right_mem_U hi))

lemma combEx : ∃ C : Comb, C.m = S.m ∧ C.c = S.c ∧ ∃ κ : ℕ → ℕ → ℕ, ∀ l < S.m, ∀ i < S.nS l,
    κ l i ≤ C.N l ∧ C.I l (κ l i) = S.ia l i ∧ C.J l (κ l i) = S.ib l i := by
  refine exists_comb S.m S.c S.nS S.ia S.ib (fun l hl i j hij hj ↦ ?_)
    (fun l hl i hi ↦ ⟨(S.ia_spec hl hi).1, (S.ib_spec hi).1⟩)
  have hr := S.real_of_lt_nS hj
  obtain ⟨h₁, h₂⟩ := essσ_le (S.stripS hr) hij hj
  exact ⟨idxOf_mono (S.sOrdered_u l) (S.exists_u hl (S.left_mem_U (hij.trans_lt hj)))
      (S.exists_u hl (S.left_mem_U hj)) h₁,
    idxOf_mono (S.sOrdered_u (l + 1)) (S.exists_u hr (S.right_mem_U (hij.trans_lt hj)))
      (S.exists_u hr (S.right_mem_U hj)) h₂⟩

/-- The combinatorics. -/
def C : Comb := S.combEx.choose

lemma C_m : S.C.m = S.m := S.combEx.choose_spec.1

lemma C_c : S.C.c = S.c := S.combEx.choose_spec.2.1

/-- The node index of each essential section. -/
def κ : ℕ → ℕ → ℕ := S.combEx.choose_spec.2.2.choose

lemma κ_spec {l i : ℕ} (hl : l < S.m) (hi : i < S.nS l) :
    S.κ l i ≤ S.C.N l ∧ S.C.I l (S.κ l i) = S.ia l i ∧ S.C.J l (S.κ l i) = S.ib l i :=
  S.combEx.choose_spec.2.2.choose_spec l hl i hi

/-- **The source geometry.** -/
def D : Geom S.C where
  p := S.p
  u := S.u
  p_lt _ hl := S.p_lt (S.C_m ▸ hl)
  u_lt _ _ _ hi := S.u_lt (S.C_c ▸ hi)

/-- The target base points. -/
def p' (l : ℕ) : ℝ := if l < S.m then S.e (S.p l) else S.e S.b + 1

/-- The target fibre points. -/
def u' (l i : ℕ) : ℝ := if l < S.m then S.fm (S.p l) (S.u l i) else 0

lemma p'_of_lt {l : ℕ} (hl : l < S.m) : S.p' l = S.e (S.p l) := ite_eq_left_of_eq_true _ _ (eq_true hl)

lemma u'_of_lt {l : ℕ} (hl : l < S.m) (i : ℕ) : S.u' l i = S.fm (S.p l) (S.u l i) := ite_eq_left_of_eq_true _ _ (eq_true hl)

lemma p'_lt {l : ℕ} (hl : l < S.m) : S.p' l < S.p' (l + 1) := by
  rw [S.p'_of_lt hl]
  by_cases h : l + 1 < S.m
  · rw [S.p'_of_lt h]
    exact e1_strictMonoOn S.E (S.Icc_sub h (left_mem_Icc.2 (S.p_lt hl).le))
      (S.Icc_sub h (right_mem_Icc.2 (S.p_lt hl).le)) (S.p_lt hl)
  · rw [p', ite_eq_right_of_eq_false _ _ (eq_false h)]
    obtain rfl : l = S.m - 1 := by omega
    rw [S.p_last]; linarith

lemma u'_lt {l : ℕ} {i : ℕ} (hi : i < S.c l) : S.u' l i < S.u' l (i + 1) := by
  have hl' : l < S.m := by
    by_contra h; rw [c, ite_eq_right_of_eq_false _ _ (eq_false h)] at hi; exact Nat.not_lt_zero _ hi
  rw [S.u'_of_lt hl', S.u'_of_lt hl']
  exact hf_strictMonoOn S.E _ (S.u_fib hl' hi.le) (S.u_fib hl' hi) (S.u_lt hi)

/-- **The target geometry.** -/
def D' : Geom S.C where
  p := S.p'
  u := S.u'
  p_lt _ hl := S.p'_lt (S.C_m ▸ hl)
  u_lt _ _ _ hi := S.u'_lt (S.C_c ▸ hi)

/-! #### Nodes are essential sections -/

/-- The essential sections of the target over the image of the strip `l`. -/
abbrev σT (l : ℕ) : ℕ → ℝ × ℝ := essσ S.G (S.e (S.p l)) (S.e (S.p (l + 1))) S.φ'

lemma nS_T {l : ℕ} (hl : l + 1 < S.m) :
    essN S.G (S.e (S.p l)) (S.e (S.p (l + 1))) S.φ' = S.nS l :=
  (strip_corr S.E S.hZ S.hW S.hE S.hZc S.hWc S.hK S.hL (S.stripS hl) (S.stripT hl)
    (S.Icc_sub hl)).1

lemma σT_eq {l : ℕ} (hl : l + 1 < S.m) {i : ℕ} (hi : i < S.nS l) {x : ℝ}
    (hx : x ∈ Ioo (S.p l) (S.p (l + 1))) :
    lin (S.e (S.p l)) (S.e (S.p (l + 1))) (S.σT l i) (S.e x) =
      S.fm x (lin (S.p l) (S.p (l + 1)) (S.σS l i) x) :=
  (strip_corr S.E S.hZ S.hW S.hE S.hZc S.hWc S.hK S.hL (S.stripS hl) (S.stripT hl)
    (S.Icc_sub hl)).2 i hi x hx

lemma nodeT_D {l i : ℕ} (hl : l < S.m) (hi : i < S.nS l) (x : ℝ) :
    Geom.nodeT S.D S.D l (S.κ l i) x = lin (S.p l) (S.p (l + 1)) (S.σS l i) x := by
  obtain ⟨-, h1, h2⟩ := S.κ_spec hl hi
  show S.u l (S.C.I l (S.κ l i)) + (x - S.p l) / (S.p (l + 1) - S.p l) *
    (S.u (l + 1) (S.C.J l (S.κ l i)) - S.u l (S.C.I l (S.κ l i))) = _
  rw [h1, h2, (S.ia_spec hl hi).2, (S.ib_spec hi).2]
  rfl

lemma nodeT_D' {l i : ℕ} (hl : l + 1 < S.m) (hi : i < S.nS l) (y : ℝ) :
    Geom.nodeT S.D' S.D' l (S.κ l i) y =
      lin (S.e (S.p l)) (S.e (S.p (l + 1))) (S.σT l i) y := by
  obtain ⟨-, h1, h2⟩ := S.κ_spec (by omega) hi
  obtain ⟨e₁, e₂⟩ := strip_ends S.E S.hZ S.hW S.hE S.hZc S.hWc S.hK S.hL (S.stripS hl)
    (S.stripT hl) (S.Icc_sub hl) hi
  show S.u' l (S.C.I l (S.κ l i)) + (y - S.p' l) / (S.p' (l + 1) - S.p' l) *
    (S.u' (l + 1) (S.C.J l (S.κ l i)) - S.u' l (S.C.I l (S.κ l i))) = _
  rw [h1, h2, S.u'_of_lt (by omega), S.u'_of_lt hl, (S.ia_spec (by omega) hi).2,
    (S.ib_spec hi).2, S.p'_of_lt (by omega), S.p'_of_lt hl]
  rw [show S.fm (S.p l) (S.σS l i).1 = (S.σT l i).1 from e₁,
    show S.fm (S.p (l + 1)) (S.σS l i).2 = (S.σT l i).2 from e₂]
  rfl

/-! #### Corresponding pieces carry the same labels -/

lemma hpos (x : ℝ) : pos S.C.m S.D.p x = pos S.m S.p x := by rw [S.C_m]; rfl

lemma hpos' (x : ℝ) : pos S.C.m S.D'.p x = pos S.m S.p' x := by rw [S.C_m]; rfl

lemma p'_m : S.p' S.m = S.e S.b + 1 := ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))

/-- The labels along a fibre over a point of the base, and over its image, correspond under the
fibre map. -/
lemma fib_cross' {x : ℝ} (hx : x ∈ X1 S.Z) {g g' : ℕ → ℝ} {n : ℕ}
    (hg : ∀ i < n, pt x (g i) ∈ Z2 S.Z) (hg' : ∀ i < n, g' i = S.fm x (g i))
    (hE : ∀ t ∈ Ess (fun s ↦ S.φ (pt x s)), ∃ i < n, g i = t) {t t' : ℝ}
    (h : cnt g n t = cnt g' n t') : S.φ (pt x t) = S.φ' (pt (S.e x) t') := by
  refine fib_cross (ψ := fun s ↦ S.φ (pt x s)) (ψ' := fun s ↦ S.φ' (pt (S.e x) s))
    (H := S.fm x) (fun t ht t' ht' htt ↦ hf_strictMonoOn S.E _ ((lab_ne_none (f := S.f)).1 ht)
      ((lab_ne_none (f := S.f)).1 ht') htt)
    (fun t ht ↦ lab_hf S.E S.hZ S.hE ((lab_ne_none (f := S.f)).1 ht))
    (fun s hs ↦ ?_) (fun i hi ↦ (lab_ne_none (f := S.f)).2 (hg i hi)) hg' hE (fun t ht ↦ ?_) h
  · obtain ⟨t, ht, rfl⟩ := hf_surj S.E S.hZ S.hW hx ((lab_ne_none (f := S.g)).1 hs)
    exact ⟨t, (lab_ne_none (f := S.f)).2 ht, rfl⟩
  · rw [ess_corr S.E S.hZ S.hE S.hW S.hZc S.hWc hx] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    obtain ⟨i, hi, rfl⟩ := hE t ht
    exact ⟨i, hi, hg' i hi⟩

/-- **Corresponding pieces of the two geometries carry the same labels.** -/
theorem cross {v w : Fin 2 → ℝ} (h : S.D.cell v = S.D'.cell w) : S.φ v = S.φ' w := by
  obtain ⟨P, hP⟩ : ∃ P, pos S.m S.p (v 0) = P := ⟨_, rfl⟩
  have hPw : pos S.m S.p' (w 0) = P := by
    have := congrArg Prod.fst h
    rw [Geom.cell_fst, Geom.cell_fst, S.hpos, S.hpos'] at this
    rw [← this, hP]
  have hv : PosSpec S.m S.p (v 0) P := hP ▸ posSpec_pos _ _ _
  have hw : PosSpec S.m S.p' (w 0) P := hPw ▸ posSpec_pos _ _ _
  have hm := S.m_pos
  have out : v 0 ∉ Icc S.a S.b → w 0 ∉ Icc (S.e S.a) (S.e S.b) → S.φ v = S.φ' w :=
    fun h₁ h₂ ↦ by rw [S.lab_none h₁, S.lab'_none h₂]
  have hb : S.p (S.m - 1) = S.b := S.p_last
  have hb' : S.p' (S.m - 1) = S.e S.b := by rw [S.p'_of_lt (by omega), hb]
  cases P with
  | below =>
    simp only [PosSpec] at hv hw
    rw [S.p_zero] at hv
    rw [S.p'_of_lt hm, S.p_zero] at hw
    exact out (fun hx ↦ by linarith [hx.1]) (fun hy ↦ by linarith [hy.1])
  | above =>
    simp only [PosSpec] at hv hw
    rw [S.p_of_ge le_rfl] at hv
    rw [S.p'_m] at hw
    exact out (fun hx ↦ by linarith [hx.2]) (fun hy ↦ by linarith [hy.2])
  | node l =>
    obtain ⟨hl, hvl⟩ := hv
    obtain ⟨-, hwl⟩ := hw
    rcases hl.lt_or_eq with hl | rfl
    · have h2 := congrArg Prod.snd h
      rw [cell_node (D := S.D) (v := v) (l := l) (by rw [S.hpos]; exact hP),
        cell_node (D := S.D') (v := w) (l := l) (by rw [S.hpos']; exact hPw)] at h2
      change pos (S.C.c l) (S.u l) (v 1) = pos (S.C.c l) (S.u' l) (w 1) at h2
      rw [S.C_c] at h2
      have ev : v = pt (S.p l) (v 1) := by rw [← hvl]; exact eq_pt v
      have ew : w = pt (S.e (S.p l)) (w 1) := by rw [← S.p'_of_lt hl, ← hwl]; exact eq_pt w
      rw [ev, ew]
      refine S.fib_cross' (S.hX ▸ S.p_Icc hl) (n := S.c l + 1)
        (fun i hi ↦ S.u_fib hl (by omega)) (fun i _ ↦ S.u'_of_lt hl i) (fun t ht ↦ ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := S.exists_u hl (S.ess_sub_U l ht)
        exact ⟨i, by omega, rfl⟩
      · have e₁ := cnt_comp (S.sOrdered_u l) (κ := id) (n := S.c l + 1)
          (fun i hi ↦ Nat.lt_succ_iff.1 hi) (posSpec_pos _ _ (v 1))
        have e₂ := cnt_comp (h := S.u' l) (fun i hi ↦ S.u'_lt hi) (κ := id) (n := S.c l + 1)
          (fun i hi ↦ Nat.lt_succ_iff.1 hi) (posSpec_pos _ _ (w 1))
        rw [← h2] at e₂
        exact e₁.trans e₂.symm
    · rw [S.p_of_ge le_rfl] at hvl
      rw [S.p'_m] at hwl
      exact out (fun hx ↦ by linarith [hx.2]) (fun hy ↦ by linarith [hy.2])
  | gap l =>
    obtain ⟨hl, hv1, hv2⟩ := hv
    obtain ⟨-, hw1, hw2⟩ := hw
    by_cases hr : l + 1 < S.m
    · have hsv : SOrdered (S.C.N l) (fun k ↦ Geom.nodeT S.D S.D l k (v 0)) :=
        fun k hk ↦ Geom.nodeT_lt S.D (by rw [S.C_m]; exact hl) hv1 hv2 hk
      have hsw : SOrdered (S.C.N l) (fun k ↦ Geom.nodeT S.D' S.D' l k (w 0)) :=
        fun k hk ↦ Geom.nodeT_lt S.D' (by rw [S.C_m]; exact hl) hw1 hw2 hk
      rw [S.p'_of_lt hl] at hw1
      rw [S.p'_of_lt hr] at hw2
      have hvI : v 0 ∈ Ioo (S.p l) (S.p (l + 1)) := ⟨hv1, hv2⟩
      have hwI : w 0 ∈ Ioo (S.e (S.p l)) (S.e (S.p (l + 1))) := ⟨hw1, hw2⟩
      have h2 := congrArg Prod.snd h
      rw [cell_gap (D := S.D) (v := v) (l := l) (by rw [S.hpos]; exact hP),
        cell_gap (D := S.D') (v := w) (l := l) (by rw [S.hpos']; exact hPw)] at h2
      dsimp only at h2
      have c₁ := cnt_comp hsv (κ := S.κ l) (n := S.nS l) (fun i hi ↦ (S.κ_spec hl hi).1)
        (posSpec_pos _ _ (v 1))
      have c₂ := cnt_comp hsw (κ := S.κ l) (n := S.nS l) (fun i hi ↦ (S.κ_spec hl hi).1)
        (posSpec_pos _ _ (w 1))
      rw [← h2] at c₂
      have hc : cnt (fun i ↦ lin (S.p l) (S.p (l + 1)) (S.σS l i) (v 0)) (S.nS l) (v 1) =
          cnt (fun i ↦ lin (S.e (S.p l)) (S.e (S.p (l + 1))) (S.σT l i) (w 0)) (S.nS l) (w 1) := by
        rw [← cnt_congr (fun i hi ↦ S.nodeT_D hl hi (v 0)),
          ← cnt_congr (fun i hi ↦ S.nodeT_D' hr hi (w 0))]
        exact c₁.trans c₂.symm
      have hc₀ : ContinuousOn S.e (Icc (S.p l) (S.p (l + 1))) :=
        (continuousOn_e1 S.E).mono (S.Icc_sub hr)
      obtain ⟨x', hx'I, hx'e⟩ := intermediate_value_Ioo (S.p_lt hl).le hc₀ hwI
      obtain ⟨t₀, ht₀⟩ := exists_cnt_essσ (φ := S.φ) (S.stripS hr) hvI hx'I (v 1)
      have e₁ : S.φ (pt x' t₀) = S.φ v :=
        (eq_of_cnt_essσ (S.stripS hr) S.hK hx'I hvI ht₀).trans (congrArg _ (eq_pt v)).symm
      have hEssS := ess_eq_image (S.stripS hr) S.hK hx'I
      have ew : w = pt (S.e x') (w 1) := by rw [hx'e]; exact eq_pt w
      rw [← e₁, ew]
      refine S.fib_cross' (S.Icc_sub hr (Ioo_subset_Icc_self hx'I)) (n := S.nS l)
        (fun i hi ↦ mem_of_ess S.hZc (by rw [hEssS]; exact ⟨i, hi, rfl⟩))
        (fun i hi ↦ S.σT_eq hr hi hx'I) (fun t ht ↦ ?_) ?_
      · rw [hEssS] at ht
        obtain ⟨i, hi, rfl⟩ := ht
        exact ⟨i, hi, rfl⟩
      · rw [ht₀, hc, ← hx'e]
    · obtain rfl : l = S.m - 1 := by omega
      rw [hb] at hv1
      rw [hb'] at hw1
      exact out (fun hx ↦ by linarith [hx.2]) (fun hy ↦ by linarith [hy.2])

/-- **The labelling of the pieces**: the label of any point of the piece. -/
def labP (Q : Pos × Pos) : Option S.I := if h : ∃ v, S.D.cell v = Q then S.φ h.choose else none

lemma m_pos' : 0 < S.C.m := S.C_m ▸ S.m_pos

lemma labP_D (v : Fin 2 → ℝ) : S.labP (S.D.cell v) = S.φ v := by
  have h : ∃ v', S.D.cell v' = S.D.cell v := ⟨v, rfl⟩
  rw [labP, dite_eq_left_of_eq_true (eq_true h),
    S.cross (h.choose_spec.trans (Geom.cell_map S.D S.D' S.m_pos' v).symm),
    S.cross (Geom.cell_map S.D S.D' S.m_pos' v).symm]

lemma labP_D' (w : Fin 2 → ℝ) : S.labP (S.D'.cell w) = S.φ' w := by
  rw [← Geom.cell_map S.D' S.D S.m_pos' w, S.labP_D]
  exact S.cross (Geom.cell_map S.D' S.D S.m_pos' w)

lemma inBase_ne {P : Pos} (h : P ∈ InBase S.m) : P ≠ .below ∧ P ≠ .above := by
  obtain ⟨l, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;> exact ⟨fun h ↦ Pos.noConfusion h, fun h ↦ Pos.noConfusion h⟩

lemma mem_one_iff {X : Set (Fin 1 → ℝ)} {w : Fin 1 → ℝ} : w ∈ X ↔ (fun _ ↦ w 0) ∈ X := by
  rw [show (fun _ : Fin 1 ↦ w 0) = w from funext fun i ↦ by rw [Subsingleton.elim i 0]]

/-- **The comparison data are unions of corresponding pieces of two geometries of one
combinatorics.** -/
theorem exists_geom (h0 : S.Z ⟨0, by decide⟩ = univ) (h0' : S.W ⟨0, by decide⟩ = univ) :
    ∃ (C : Comb) (D D' : Geom C) (S₁ : Set Pos) (T : Set (Pos × Pos))
      (lab : Pos × Pos → Option S.I),
      0 < C.m ∧ Geom.Inner S₁ T ∧ S.Z = D.supp S₁ T ∧ S.W = D'.supp S₁ T ∧
        (∀ z, some (S.f z) = lab (D.cell z.1)) ∧ ∀ w, some (S.g w) = lab (D'.cell w.1) := by
  have hZ1 : ∀ x, x ∈ X1 S.Z ↔ pos S.m S.p x ∈ InBase S.m := by
    rw [S.hX, ← S.p_zero, ← S.p_last]; exact mem_Icc_iff_inBase S.sOrdered_p S.m_pos
  have hW1 : ∀ x, x ∈ X1 S.W ↔ pos S.m S.p' x ∈ InBase S.m := by
    rw [S.X1W, ← S.p_zero, ← S.p_last, ← S.p'_of_lt S.m_pos,
      ← S.p'_of_lt (Nat.sub_lt S.m_pos one_pos)]
    exact mem_Icc_iff_inBase (fun l hl ↦ S.p'_lt hl) S.m_pos
  refine ⟨S.C, S.D, S.D', InBase S.m, {Q | S.labP Q ≠ none}, S.labP, S.m_pos',
    ⟨fun h ↦ (S.inBase_ne h).1 rfl, fun h ↦ (S.inBase_ne h).2 rfl, fun Q hQ ↦ ?_⟩, ?_, ?_,
    fun z ↦ ((S.labP_D z.1).trans (lab_of_mem z.2)).symm,
    fun w ↦ ((S.labP_D' w.1).trans (lab_of_mem w.2)).symm⟩
  · obtain ⟨v, rfl⟩ : ∃ v, S.D.cell v = Q := by
      by_contra hc
      exact hQ (by rw [labP, dite_eq_right_of_eq_false (eq_false hc)])
    have hv : S.φ v ≠ none := by rw [← S.labP_D]; exact hQ
    rw [Geom.cell_fst, S.hpos]
    exact S.inBase_ne ((hZ1 _).1 (mem_X1 S.hZ ((lab_ne_none (f := S.f)).1 hv)))
  · funext k
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ =>
      ext w
      show w ∈ S.Z ⟨1, _⟩ ↔ pos S.C.m S.D.p (w 0) ∈ InBase S.m
      rw [S.hpos, ← hZ1, mem_one_iff]; rfl
    | ⟨2, _⟩ =>
      ext v
      show v ∈ Z2 S.Z ↔ S.labP (S.D.cell v) ≠ none
      rw [S.labP_D]; exact (lab_ne_none (f := S.f)).symm
  · funext k
    match k with
    | ⟨0, _⟩ => exact h0'
    | ⟨1, _⟩ =>
      ext w
      show w ∈ S.W ⟨1, _⟩ ↔ pos S.C.m S.D'.p (w 0) ∈ InBase S.m
      rw [S.hpos', ← hW1, mem_one_iff]; rfl
    | ⟨2, _⟩ =>
      ext v
      show v ∈ Z2 S.W ↔ S.labP (S.D'.cell v) ≠ none
      rw [S.labP_D']; exact (lab_ne_none (f := S.g)).symm

end Setup

/-! ### Supports of meshes -/

section Mesh

variable {Z : ∀ k : Fin 3, Set (Fin k → ℝ)} {I : Type} {f : Z (Fin.last 2) → I} {M : NMesh 2}

lemma zero_univ (hR : M.Refines Z f) : Z ⟨0, by decide⟩ = univ :=
  eq_univ_of_forall fun v ↦ (hR.supp ⟨0, by decide⟩ v).1 (MeshTower.mem_zero M _)

lemma X1_eq (hR : M.Refines Z f) : ∃ m : Mesh1, X1 Z = m.supp := by
  obtain ⟨F, T⟩ := M
  refine ⟨F.fib (), Set.ext fun x ↦ ?_⟩
  rw [X1, mem_ofPred_eq, ← hR.supp ⟨1, by decide⟩]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, MeshTower.mem_zero _ _⟩⟩

lemma fib_nonempty (hR : M.Refines Z f) {x : ℝ} (hx : x ∈ X1 Z) : ∃ t, pt x t ∈ Z2 Z := by
  have h1 := (hR.supp ⟨1, by decide⟩ (fun _ ↦ x)).2 hx
  obtain ⟨t, ht⟩ := (MeshTower.mem_iff_exists_snoc M (k := 1) (by decide) () (fun _ ↦ x)).1 h1
  have he : (Fin.snoc (fun _ ↦ x) t : Fin 2 → ℝ) = pt x t := by funext i; fin_cases i <;> rfl
  exact ⟨t, he ▸ (hR.supp (Fin.last 2) _).1 ht⟩

lemma isCompact_X1 (hc : IsCompact (Z ⟨1, by decide⟩)) : IsCompact (X1 Z) := by
  have : X1 Z = (fun w : Fin 1 → ℝ ↦ w 0) '' Z ⟨1, by decide⟩ := by
    ext x
    refine ⟨fun hx ↦ ⟨_, hx, rfl⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact Setup.mem_one_iff.1 hw
  rw [this]
  exact hc.image (continuous_apply 0)

lemma exists_Icc (hR : M.Refines Z f) (hc : IsCompact (Z ⟨1, by decide⟩)) :
    ∃ a b, a ≤ b ∧ X1 Z = Icc a b := by
  obtain ⟨m, hm⟩ := X1_eq hR
  have hk := isCompact_X1 hc
  have hne : (X1 Z).Nonempty := by rw [hm]; exact m.nonempty
  have hoc : (X1 Z).OrdConnected := by rw [hm]; exact m.ordConnected
  exact ⟨sInf (X1 Z), sSup (X1 Z), csInf_le hk.bddBelow (hk.sSup_mem hne),
    subset_antisymm (fun x hx ↦ ⟨csInf_le hk.bddBelow hx, le_csSup hk.bddAbove hx⟩)
      (hoc.out (hk.sInf_mem hne) (hk.sSup_mem hne))⟩

end Mesh

/-! ### The bridge -/

open NMesh in
/-- **Linear meshes with a common combinatorics, for compact supports** (DD arXiv:2112.14700,
proof of Cor 5.6, with a common subdivision of the bases): `LinearMeshBridgeTwo` holds. -/
theorem linearMeshBridgeTwo : LinearMeshBridgeTwo := by
  intro Z W I f g hf hg hM hN hc₁ hc₂ E hE
  obtain ⟨M, -, hMR⟩ := hM
  obtain ⟨N, -, hNR⟩ := hN
  obtain ⟨K, hKf, hK⟩ := hf
  obtain ⟨L, hLf, hL⟩ := hg
  have hWk : IsCompact (W (Fin.last 2)) := by
    have := isCompact_iff_compactSpace.1 hc₂
    have := (E.e (Fin.last 2)).compactSpace
    exact isCompact_iff_compactSpace.2 this
  obtain ⟨a, b, hab, hX⟩ := exists_Icc hMR hc₁
  exact Setup.exists_geom ⟨Z, W, I, f, g, E, hE, K, L, hKf.toFinset, hLf.toFinset,
    fun _ ↦ hKf.mem_toFinset, fun _ ↦ hLf.mem_toFinset, isKLabel_lab hc₂.isClosed hK,
    isKLabel_lab hWk.isClosed hL, NMesh.projClosed_of_mem hMR.supp,
    NMesh.projClosed_of_mem hNR.supp, hc₂, hWk.isClosed, a, b, hab, hX,
    fun x hx ↦ fib_nonempty hMR (hX ▸ hx)⟩ (zero_univ hMR) (zero_univ hNR)

open NMesh in
/-- **The flat framed Hauptvermutung for compact supports in dimension two** (DD arXiv:2112.14700,
Cor 5.6 for `n = 2`, without the homotopy, compact supports): a framed stratified homeomorphism
between piecewise linear stratifications of compact supports in `ℝ²` with refining meshes is
replaced by a piecewise linear one. -/
theorem flatFramedHauptvermutung_two_compact {Z W : ∀ k : Fin 3, Set (Fin k → ℝ)} {I : Type}
    {f : Z (Fin.last 2) → I} {g : W (Fin.last 2) → I} (hf : IsPLStrat f) (hg : IsPLStrat g)
    (hM : ∃ M : NMesh 2, M.IsBundleTower ∧ M.Refines Z f)
    (hN : ∃ N : NMesh 2, N.IsBundleTower ∧ N.Refines W g)
    (hc₁ : IsCompact (Z ⟨1, by decide⟩)) (hc₂ : IsCompact (Z (Fin.last 2)))
    (E : FramedHomeo Z W) (hE : ∀ z, g (E.e _ z) = f z) :
    ∃ E' : FramedHomeo Z W, E'.IsPL ∧ ∀ z, g (E'.e _ z) = f z :=
  flatFramedHauptvermutung_two_of_bridge linearMeshBridgeTwo hf hg hM hN hc₁ hc₂ E hE

end FCT.Mesh.PLBridgeTwo
