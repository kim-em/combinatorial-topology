module

public import FCT.Realization.InterpWeak
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Metrizable.Basic

/-!
# Interpolation over bases that need not be open, by Tietze extension

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Constr 4.92 and Prop 4.86, over
a base `cellsOf A` for any `A ⊆ P` (not only a lower set).

**`Interp.weakInterp`**: every weak cut pair (`Interp.WCutPair`) over a finite poset with strict
target cuts has an interpolation (`WCutPair.IsInterp`).  So the named Prop `Interp.WeakInterp`
(FCT/Realization/InterpWeak.lean) holds, and the results conditional on it
(FCT/Realization/ConservativityMixed.lean, FCT/Coarsening/ClassifyGap.lean) are unconditional.

The construction works directly in the fibre coordinate `t` (no reparametrization by the source
cuts), cell by cell from the vertices down (`WCutPair.exists_good`, by induction over upper sets).
For `z ∈ A`, with fibre maps `G` already given over the cells above `z`:

* the data over the closed dual cell `S = spanned (Ici z) ∩ cellsOf A` (metrizable, so normal) is
  `G` over the link part `spanned (Ioi z) ∩ S` (closed in `S`) on the fibres of `z`, and the target
  cut `g z j` at the source cut `f z j` (`WCutPair.tdata`, continuous on the union of these closed
  pieces, `continuousOn_tdata`);
* **Tietze** extends it to a continuous `E` on `S × ℝ` (`exists_tietze`);
* on the `j`-th interval, the running supremum `Rj` of `E` from the cut `f z j` is monotone and
  continuous (`IsCompact.continuous_sSup`); `Nj` adds a strictly increasing correction with a
  weight `cj` that is positive on the dual cell and zero on the link, and caps by the target cuts:
  `Nj = min (Rj + cj · (s - f_j)) (g_{j+1} - cj · (f_{j+1} - s))`.  It takes `f_j ↦ g_j`,
  `f_{j+1} ↦ g_{j+1}`, and equals `G` over the link (where `G` is monotone);
* `Fz` glues the intervals by telescoping over clamped arguments.  It is jointly continuous on
  `S × ℝ` (`continuousOn_Fz`), takes cuts to cuts (`Fz_cut`), is strictly increasing over the dual
  cell (`Fz_strictMonoOn`), and is `G` over the link (`Fz_link`).

The cuts of a boundary point that are not limits of cuts over `z`, and intervals that collapse
towards the boundary, need no special treatment: the extension is taken in `t`, and over the link it
is the given fibre map.  The radial interpolation (`CutPair.G`, FCT/Realization/Interp.lean) is not
used.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Geometry.OrdReal

namespace FCT.Mesh.Interp

universe w

variable {P : Type*} [PartialOrder P]

/-- Continuity within a set covered by finitely many closed pieces, from continuity within the
pieces through the point. -/
lemma continuousWithinAt_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] {g : X → Y} (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) {S : Set X}
    (hS : S ⊆ ⋃ i, C i) {q : X} (h : ∀ i, q ∈ C i → ContinuousWithinAt g (S ∩ C i) q) :
    ContinuousWithinAt g S q := by
  have hSU : S = ⋃ i, S ∩ C i := by
    rw [← inter_iUnion]; exact (inter_eq_left.2 hS).symm
  rw [hSU, ContinuousWithinAt,
    (locallyFinite_of_finite fun i ↦ S ∩ C i).nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : q ∈ C i
  · exact h i hi
  · refine continuousWithinAt_of_notMem_closure fun h' ↦ hi ?_
    exact (hC i).closure_subset (closure_mono inter_subset_right h')

/-- `|Δ P|` is metrizable. -/
lemma metrizableSpace_ordReal [Fintype P] : TopologicalSpace.MetrizableSpace (OrdReal P) :=
  (continuous_coords.isClosedEmbedding coords_injective).isEmbedding.metrizableSpace

namespace WCutPair

variable (D : WCutPair P)

lemma dualCell_subset {z : P} (hz : z ∈ D.A) : dualCell z ⊆ cellsOf D.A := fun x hx ↦ by
  change leastVertex x ∈ D.A
  rw [show leastVertex x = z from hx]
  exact hz

lemma g_le_on {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.g z i x ≤ D.g z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact D.g_mono z hz h hj x hx
  · exact le_rfl

lemma f_le {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z) ∩ cellsOf D.A) : D.f z i x ≤ D.f z j x := by
  have hcl : x ∈ closure (dualCell z) := (closure_dualCell z).symm ▸ hx.1
  have hsub : dualCell z ⊆ spanned (Ici z) ∩ cellsOf D.A := fun y hy ↦
    ⟨closure_dualCell z ▸ subset_closure hy, D.dualCell_subset hz hy⟩
  exact ContinuousWithinAt.closure_le hcl
    ((D.continuousOn_f z hz i (hij.trans_lt hj) x hx).mono hsub)
    ((D.continuousOn_f z hz j hj x hx).mono hsub) fun _ hy ↦ D.f_le_on hz hij hj hy

lemma g_le {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ spanned (Ici z) ∩ cellsOf D.A) : D.g z i x ≤ D.g z j x := by
  have hcl : x ∈ closure (dualCell z) := (closure_dualCell z).symm ▸ hx.1
  have hsub : dualCell z ⊆ spanned (Ici z) ∩ cellsOf D.A := fun y hy ↦
    ⟨closure_dualCell z ▸ subset_closure hy, D.dualCell_subset hz hy⟩
  exact ContinuousWithinAt.closure_le hcl
    ((D.continuousOn_g z hz i (hij.trans_lt hj) x hx).mono hsub)
    ((D.continuousOn_g z hz j hj x hx).mono hsub) fun _ hy ↦ D.g_le_on hz hij hj hy

lemma exists_piece {z : P} (hz : z ∈ D.A) {x : OrdReal P} {y : ℝ} (hy₀ : D.f z 0 x ≤ y)
    (hy : y < D.f z (D.n z - 1) x) :
    ∃ j, j + 1 < D.n z ∧ D.f z j x ≤ y ∧ y < D.f z (j + 1) x := by
  by_contra hne
  push Not at hne
  have : ∀ j, j < D.n z → D.f z j x ≤ y := by
    intro j hj
    induction j with
    | zero => exact hy₀
    | succ j ih => exact hne j hj (ih (by omega))
  have := this (D.n z - 1) (by have := D.n_pos z hz; omega)
  linarith

/-! ### One step of the construction: extending over a dual cell -/

/-- The closed dual cell of `z` within the base. -/
abbrev bS (z : P) : Set (OrdReal P) := spanned (Ici z) ∩ cellsOf D.A

/-- The part of the closed dual cell of `z` in the base over the link, with the fibres of `z`. -/
def linkTot (z : P) : Set (OrdReal P × ℝ) :=
  {q | q.1 ∈ spanned (Ioi z) ∩ cellsOf D.A ∧ q.2 ∈ Icc (D.f z 0 q.1) (D.f z (D.n z - 1) q.1)}

/-- The domain of the extension: the closed dual cell within the base, times `ℝ`. -/
abbrev XS (z : P) : Type _ := ↥((D.bS z) ×ˢ (univ : Set ℝ))

open Classical in
/-- The data to extend: the given fibre maps over the link, and the target cuts at the source
cuts. -/
def tdata (z : P) (G : OrdReal P → ℝ → ℝ) (q : OrdReal P × ℝ) : ℝ :=
  if q.1 ∈ spanned (Ioi z) then G q.1 q.2
  else if h : ∃ j, j < D.n z ∧ q.2 = D.f z j q.1 then D.g z (Nat.find h) q.1 else 0

/-- The link part of the data. -/
def Q₁ (z : P) : Set (D.XS z) :=
  {q | q.1.1 ∈ spanned (Ioi z) ∧ q.1.2 ∈ Icc (D.f z 0 q.1.1) (D.f z (D.n z - 1) q.1.1)}

/-- The cut part of the data. -/
def Q₂ (z : P) : Set (D.XS z) := ⋃ j : Fin (D.n z), {q | q.1.2 = D.f z j q.1.1}

variable {D}

lemma continuous_f_XS {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j < D.n z) :
    Continuous fun q : D.XS z ↦ D.f z j q.1.1 :=
  (D.continuousOn_f z hz j hj).comp_continuous (continuous_fst.comp continuous_subtypeVal)
    fun q ↦ q.2.1

lemma continuous_g_XS {z : P} (hz : z ∈ D.A) {j : ℕ} (hj : j < D.n z) :
    Continuous fun q : D.XS z ↦ D.g z j q.1.1 :=
  (D.continuousOn_g z hz j hj).comp_continuous (continuous_fst.comp continuous_subtypeVal)
    fun q ↦ q.2.1

lemma isClosed_Q₁ {z : P} (hz : z ∈ D.A) : IsClosed (D.Q₁ z) := by
  have hv : Continuous fun q : D.XS z ↦ q.1 := continuous_subtypeVal
  have h1 : IsClosed {q : D.XS z | q.1.1 ∈ spanned (Ioi z)} :=
    (isClosed_spanned (Ioi z)).preimage (continuous_fst.comp hv)
  have h2 : IsClosed {q : D.XS z | D.f z 0 q.1.1 ≤ q.1.2} :=
    isClosed_le (continuous_f_XS hz (D.n_pos z hz)) (continuous_snd.comp hv)
  have h3 : IsClosed {q : D.XS z | q.1.2 ≤ D.f z (D.n z - 1) q.1.1} :=
    isClosed_le (continuous_snd.comp hv) (continuous_f_XS hz (Nat.sub_lt (D.n_pos z hz) one_pos))
  exact h1.inter (h2.inter h3)

lemma isClosed_Q₂ {z : P} (hz : z ∈ D.A) : IsClosed (D.Q₂ z) :=
  isClosed_iUnion_of_finite fun j ↦
    isClosed_eq (continuous_snd.comp continuous_subtypeVal) (continuous_f_XS hz j.2)

section Data

variable {z : P} (hz : z ∈ D.A) {G : OrdReal P → ℝ → ℝ}
include hz

omit hz in
lemma tdata_Q₁ {q : D.XS z} (hq : q ∈ D.Q₁ z) : D.tdata z G q.1 = G q.1.1 q.1.2 := by
  classical
  unfold tdata; rw [ite_eq_left_iff.2 fun h ↦ absurd hq.1 h]

lemma tdata_cut (hLcut : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z,
      G y (D.f z j y) = D.g z j y)
    {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ} (hj : j < D.n z) :
    D.tdata z G (x, D.f z j x) = D.g z j x := by
  classical
  unfold tdata
  by_cases hL : x ∈ spanned (Ioi z)
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hL h]; exact hLcut x ⟨hL, hx.2⟩ j hj
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hL]
  have hxz : x ∈ dualCell z := by
    rcases (CutPair.spanned_Ici_eq z ▸ hx.1 : x ∈ dualCell z ∪ spanned (Ioi z)) with h | h
    · exact h
    · exact absurd h hL
  have hex : ∃ i, i < D.n z ∧ D.f z j x = D.f z i x := ⟨j, hj, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hs := Nat.find_spec hex
  have hm : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  rcases hm.lt_or_eq with h | h
  · exact absurd hs.2 (D.f_lt z hz h hj x hxz).ne'
  · simp only [h]

lemma continuousOn_tdata
    (hLc : ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) (D.linkTot z))
    (hLcut : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z, G y (D.f z j y) = D.g z j y) :
    ContinuousOn (fun q : D.XS z ↦ D.tdata z G q.1) (D.Q₁ z ∪ D.Q₂ z) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Q₁ hz) (isClosed_Q₂ hz)
  · refine (hLc.comp continuous_subtypeVal.continuousOn fun (q : D.XS z) (hq : q ∈ D.Q₁ z) ↦
      ⟨⟨hq.1, q.2.1.2⟩, hq.2⟩).congr fun q hq ↦ tdata_Q₁ hq
  · refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun j ↦ isClosed_eq (continuous_snd.comp continuous_subtypeVal) (continuous_f_XS hz j.2))
      fun j ↦ (continuous_g_XS hz j.2).continuousOn.congr fun q hq ↦ ?_
    have hq' : q.1 = (q.1.1, D.f z j q.1.1) := Prod.ext rfl hq
    change D.tdata z G q.1 = _
    rw [hq']
    exact D.tdata_cut hz hLcut q.2.1 j.2

/-- **Tietze extension of the data.** -/
lemma exists_tietze
    (hLc : ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) (D.linkTot z))
    (hLcut : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z, G y (D.f z j y) = D.g z j y)
    [Fintype P] :
    ∃ E : C(D.XS z, ℝ), ∀ q ∈ D.Q₁ z ∪ D.Q₂ z, E q = D.tdata z G q.1 := by
  let := metrizableSpace_ordReal (P := P)
  have hcl : IsClosed (D.Q₁ z ∪ D.Q₂ z) := (isClosed_Q₁ hz).union (isClosed_Q₂ hz)
  obtain ⟨E, hE⟩ := ContinuousMap.exists_restrict_eq hcl
    ⟨_, (continuousOn_iff_continuous_domRestrict.1 (D.continuousOn_tdata hz hLc hLcut))⟩
  refine ⟨E, fun q hq ↦ ?_⟩
  have := congrArg (fun h : C(↥(D.Q₁ z ∪ D.Q₂ z), ℝ) ↦ h ⟨q, hq⟩) hE
  exact this

end Data

/-! ### The fibre maps over the dual cell, from the extension -/

section Build

variable {z : P} (E : C(D.XS z, ℝ))

open Classical in
/-- The extension, as fibre maps. -/
def Ex (x : OrdReal P) (t : ℝ) : ℝ := if h : x ∈ D.bS z then E ⟨(x, t), h, trivial⟩ else 0

/-- The running supremum of the extension over the `j`-th interval, from its lower cut. -/
def Rj (j : ℕ) (x : OrdReal P) (s : ℝ) : ℝ :=
  sSup ((fun u : ℝ ↦ Ex E x (D.f z j x + u * (s - D.f z j x))) '' Icc 0 1)

variable (D) in
/-- The weight of the strictly increasing correction on the `j`-th interval: positive on the dual
cell (for strict target cuts), zero on the link, and small enough for the correction to stay
between the target cuts. -/
def cj (z : P) (j : ℕ) (x : OrdReal P) : ℝ :=
  coords x z * (D.g z (j + 1) x - D.g z j x) / (1 + (D.f z (j + 1) x - D.f z j x))

/-- The fibre map on the `j`-th interval: the running supremum, made strictly increasing and
capped by the target cuts. -/
def Nj (j : ℕ) (x : OrdReal P) (s : ℝ) : ℝ :=
  min (Rj E j x s + D.cj z j x * (s - D.f z j x))
    (D.g z (j + 1) x - D.cj z j x * (D.f z (j + 1) x - s))

variable (D) in
/-- Clamping to the `j`-th interval. -/
def clampj (z : P) (j : ℕ) (x : OrdReal P) (t : ℝ) : ℝ := max (D.f z j x) (min t (D.f z (j + 1) x))

/-- **The fibre maps over the dual cell**: the intervals glued by telescoping. -/
def Fz (x : OrdReal P) (t : ℝ) : ℝ :=
  D.g z 0 x + ∑ j ∈ Finset.range (D.n z - 1), (Nj E j x (D.clampj z j x t) - D.g z j x)

variable {E}

lemma Ex_eq {x : OrdReal P} (hx : x ∈ D.bS z) (t : ℝ) : Ex E x t = E ⟨(x, t), hx, trivial⟩ := by
  simp [Ex, hx]

lemma continuous_Ex {x : OrdReal P} (hx : x ∈ D.bS z) : Continuous (Ex E x) := by
  have : Ex E x = fun t ↦ E ⟨(x, t), hx, trivial⟩ := funext (Ex_eq hx)
  rw [this]
  exact E.continuous.comp (Continuous.subtype_mk (by fun_prop) _)

lemma image_affine_unit {a s : ℝ} (h : a ≤ s) :
    (fun u : ℝ ↦ a + u * (s - a)) '' Icc 0 1 = Icc a s := by
  ext r
  constructor
  · rintro ⟨u, ⟨hu₀, hu₁⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hr₀, hr₁⟩
    rcases h.lt_or_eq with h' | h'
    · refine ⟨(r - a) / (s - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      field_simp
      ring
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by subst h'; linarith [le_antisymm hr₀ hr₁]⟩

lemma Rj_eq_sSup {x : OrdReal P} {j : ℕ} {s : ℝ} (h : D.f z j x ≤ s) :
    Rj E j x s = sSup (Ex E x '' Icc (D.f z j x) s) := by
  rw [Rj, ← image_affine_unit h, image_image]

lemma bddAbove_Ex {x : OrdReal P} (hx : x ∈ D.bS z) (a s : ℝ) : BddAbove (Ex E x '' Icc a s) :=
  (isCompact_Icc.image (continuous_Ex hx)).bddAbove

lemma le_Rj {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ} {r s : ℝ} (h : D.f z j x ≤ r)
    (h' : r ≤ s) : Ex E x r ≤ Rj E j x s := by
  rw [Rj_eq_sSup (h.trans h')]
  exact le_csSup (bddAbove_Ex hx _ _) ⟨r, ⟨h, h'⟩, rfl⟩

lemma Rj_mono {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ} {s s' : ℝ} (h : D.f z j x ≤ s)
    (hs : s ≤ s') : Rj E j x s ≤ Rj E j x s' := by
  rw [Rj_eq_sSup h, Rj_eq_sSup (h.trans hs)]
  exact csSup_le_csSup (bddAbove_Ex hx _ _) ⟨_, _, ⟨le_rfl, h⟩, rfl⟩
    (image_mono (Icc_subset_Icc le_rfl hs))

lemma Rj_left {x : OrdReal P} {j : ℕ} : Rj E j x (D.f z j x) = Ex E x (D.f z j x) := by
  rw [Rj_eq_sSup le_rfl, Icc_self, image_singleton, csSup_singleton]

lemma Rj_of_le {x : OrdReal P} {j : ℕ} {s : ℝ} (h : D.f z j x ≤ s)
    (hle : ∀ r ∈ Icc (D.f z j x) s, Ex E x r ≤ Ex E x s) : Rj E j x s = Ex E x s := by
  rw [Rj_eq_sSup h]
  refine IsGreatest.csSup_eq ⟨⟨s, ⟨h, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hle r hr

lemma continuous_Rj_comp (hz : z ∈ D.A) {j : ℕ} (hj : j < D.n z) {h : D.XS z → ℝ}
    (hh : Continuous h) : Continuous fun q : D.XS z ↦ Rj E j q.1.1 (h q) := by
  have heq : (fun q : D.XS z ↦ Rj E j q.1.1 (h q)) = fun q ↦ sSup ((fun u : ℝ ↦
      E ⟨(q.1.1, D.f z j q.1.1 + u * (h q - D.f z j q.1.1)), q.2.1, trivial⟩) '' Icc 0 1) := by
    funext q
    simp only [Rj, Ex_eq q.2.1]
  rw [heq]
  refine isCompact_Icc.continuous_sSup ?_
  have hf := continuous_f_XS hz hj
  exact E.continuous.comp (Continuous.subtype_mk ((continuous_fst.comp
    (continuous_subtypeVal.comp continuous_fst)).prodMk ((hf.comp continuous_fst).add
      (continuous_snd.mul ((hh.comp continuous_fst).sub (hf.comp continuous_fst))))) _)

lemma one_add_pos {x : OrdReal P} (hz : z ∈ D.A) (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z) :
    0 < 1 + (D.f z (j + 1) x - D.f z j x) := by
  have := D.f_le hz (Nat.le_succ j) hj hx
  linarith

lemma continuous_cj (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) :
    Continuous fun q : D.XS z ↦ D.cj z j q.1.1 := by
  unfold cj
  refine Continuous.div (((continuous_apply z).comp (continuous_coords.comp
    (continuous_fst.comp continuous_subtypeVal))).mul
      ((continuous_g_XS hz hj).sub (continuous_g_XS hz (Nat.lt_of_succ_lt hj))))
    (continuous_const.add ((continuous_f_XS hz hj).sub (continuous_f_XS hz (Nat.lt_of_succ_lt hj))))
    fun q ↦ (one_add_pos hz q.2.1 hj).ne'

lemma cj_nonneg {x : OrdReal P} (hz : z ∈ D.A) (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z) :
    0 ≤ D.cj z j x :=
  div_nonneg (mul_nonneg (coords_nonneg x z) (sub_nonneg.2 (D.g_le hz (Nat.le_succ j) hj hx)))
    (one_add_pos hz hx hj).le

lemma cj_pos {x : OrdReal P} (hz : z ∈ D.A) (hg : D.GStrict) (hx : x ∈ dualCell z) {j : ℕ}
    (hj : j + 1 < D.n z) : 0 < D.cj z j x :=
  div_pos (mul_pos (CutPair.coords_pos_of_dualCell hx)
    (sub_pos.2 (hg z hz (Nat.lt_succ_self j) hj x hx)))
    (one_add_pos hz ⟨CutPair.mem_spanned_of_dualCell hx, D.dualCell_subset hz hx⟩ hj)

lemma cj_mul_le {x : OrdReal P} (hz : z ∈ D.A) (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z) :
    D.cj z j x * (D.f z (j + 1) x - D.f z j x) ≤ D.g z (j + 1) x - D.g z j x := by
  have hΔf := sub_nonneg.2 (D.f_le hz (Nat.le_succ j) hj hx)
  have hΔg := sub_nonneg.2 (D.g_le hz (Nat.le_succ j) hj hx)
  have h1 : (D.f z (j + 1) x - D.f z j x) / (1 + (D.f z (j + 1) x - D.f z j x)) ≤ 1 :=
    (div_le_one (one_add_pos hz hx hj)).2 (by linarith)
  have h2 : D.cj z j x * (D.f z (j + 1) x - D.f z j x) = coords x z *
      (D.g z (j + 1) x - D.g z j x) * ((D.f z (j + 1) x - D.f z j x) /
        (1 + (D.f z (j + 1) x - D.f z j x))) := by
    unfold cj; ring
  rw [h2]
  calc _ ≤ coords x z * (D.g z (j + 1) x - D.g z j x) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (coords_nonneg x z) hΔg)
    _ ≤ 1 * (D.g z (j + 1) x - D.g z j x) * 1 := by
        gcongr; exact CutPair.coords_le_one x z
    _ = _ := by ring

lemma coords_eq_zero_of_Ioi {y : OrdReal P} (hy : y ∈ spanned (Ioi z)) : coords y z = 0 := by
  by_contra h
  exact lt_irrefl z (hy (Finsupp.mem_support_iff.2 h))

lemma cj_link {y : OrdReal P} (hy : y ∈ spanned (Ioi z)) (j : ℕ) : D.cj z j y = 0 := by
  unfold cj; rw [coords_eq_zero_of_Ioi hy]; ring

lemma clampj_mem {x : OrdReal P} (hz : z ∈ D.A) (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z)
    (t : ℝ) : D.clampj z j x t ∈ Icc (D.f z j x) (D.f z (j + 1) x) :=
  ⟨le_max_left _ _, max_le (D.f_le hz (Nat.le_succ j) hj hx) (min_le_right _ _)⟩

lemma monotone_clampj {x : OrdReal P} {j : ℕ} : Monotone (D.clampj z j x) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min h le_rfl)

lemma Nj_monotoneOn (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ}
    (hj : j + 1 < D.n z) : MonotoneOn (Nj E j x) (Ici (D.f z j x)) := by
  intro s hs t _ hst
  have hc := cj_nonneg hz hx hj
  exact min_le_min (add_le_add (Rj_mono hx hs hst) (mul_le_mul_of_nonneg_left (by linarith) hc))
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) hc) _)

lemma Nj_strictMonoOn (hz : z ∈ D.A) (hg : D.GStrict) {x : OrdReal P} (hx : x ∈ dualCell z)
    {j : ℕ} (hj : j + 1 < D.n z) : StrictMonoOn (Nj E j x) (Ici (D.f z j x)) := by
  intro s hs t _ hst
  have hxS : x ∈ D.bS z := ⟨CutPair.mem_spanned_of_dualCell hx, D.dualCell_subset hz hx⟩
  have hc := cj_pos hz hg hx hj
  exact min_lt_min (add_lt_add_of_le_of_lt (Rj_mono hxS hs hst.le)
    (mul_lt_mul_of_pos_left (by linarith) hc))
    (sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith) hc) _)

lemma continuous_clampj (hz : z ∈ D.A) {j : ℕ} (hj : j + 1 < D.n z) :
    Continuous fun q : D.XS z ↦ D.clampj z j q.1.1 q.1.2 :=
  (continuous_f_XS hz (Nat.lt_of_succ_lt hj)).max
    ((continuous_snd.comp continuous_subtypeVal).min (continuous_f_XS hz hj))

/-- **The fibre maps over the dual cell are jointly continuous** over its closure in the base. -/
theorem continuousOn_Fz (hz : z ∈ D.A) :
    ContinuousOn (fun q : OrdReal P × ℝ ↦ Fz E q.1 q.2) (D.bS z ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun q : D.XS z ↦ Fz E q.1.1 q.1.2
  unfold Fz
  refine (continuous_g_XS hz (D.n_pos z hz)).add (continuous_finsetSum _ fun j hj ↦ ?_)
  have hj' : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
  have hcl := continuous_clampj hz hj'
  have hc := continuous_cj hz hj'
  have hf := continuous_f_XS hz (Nat.lt_of_succ_lt hj')
  have hf' := continuous_f_XS hz hj'
  refine Continuous.sub ?_ (continuous_g_XS hz (Nat.lt_of_succ_lt hj'))
  exact (((continuous_Rj_comp hz (Nat.lt_of_succ_lt hj') hcl).add (hc.mul (hcl.sub hf))).min
    ((continuous_g_XS hz hj').sub (hc.mul (hf'.sub hcl))))

lemma Fz_strictMonoOn (hz : z ∈ D.A) (hg : D.GStrict) {x : OrdReal P} (hx : x ∈ dualCell z) :
    StrictMonoOn (Fz E x) (Icc (D.f z 0 x) (D.f z (D.n z - 1) x)) := by
  intro s hs t ht hst
  have hxS : x ∈ D.bS z := ⟨CutPair.mem_spanned_of_dualCell hx, D.dualCell_subset hz hx⟩
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece hz hs.1 (hst.trans_le ht.2)
  unfold Fz
  suffices h : ∑ i ∈ Finset.range (D.n z - 1), (Nj E i x (D.clampj z i x s) - D.g z i x) <
      ∑ i ∈ Finset.range (D.n z - 1), (Nj E i x (D.clampj z i x t) - D.g z i x) by linarith
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, ?_, ?_⟩
  · have hi' : i + 1 < D.n z := by have := Finset.mem_range.1 hi; omega
    exact sub_le_sub_right (Nj_monotoneOn hz hxS hi' (clampj_mem hz hxS hi' s).1
      (clampj_mem hz hxS hi' t).1 (monotone_clampj hst.le)) _
  · exact Finset.mem_range.2 (by omega)
  · refine sub_lt_sub_right (Nj_strictMonoOn hz hg hx hj (clampj_mem hz hxS hj s).1
      (clampj_mem hz hxS hj t).1 ?_) _
    unfold clampj
    rw [min_eq_left hj₂.le, max_eq_right hj₁]
    exact lt_max_of_lt_right (lt_min hst hj₂)

variable (hEc : ∀ x ∈ D.bS z, ∀ j < D.n z, Ex E x (D.f z j x) = D.g z j x)
include hEc

lemma Nj_left (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z) :
    Nj E j x (D.f z j x) = D.g z j x := by
  unfold Nj
  rw [Rj_left, hEc x hx j (Nat.lt_of_succ_lt hj), sub_self, mul_zero, add_zero]
  exact min_eq_left (by linarith [cj_mul_le hz hx hj])

lemma Nj_right (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ D.bS z) {j : ℕ} (hj : j + 1 < D.n z) :
    Nj E j x (D.f z (j + 1) x) = D.g z (j + 1) x := by
  unfold Nj
  have hle := D.f_le hz (Nat.le_succ j) hj hx
  have h1 : D.g z (j + 1) x ≤ Rj E j x (D.f z (j + 1) x) :=
    hEc x hx (j + 1) hj ▸ le_Rj hx hle le_rfl
  have h2 := mul_nonneg (cj_nonneg hz hx hj) (sub_nonneg.2 hle)
  rw [sub_self, mul_zero, sub_zero]
  exact min_eq_right (by linarith)

lemma Fz_cut (hz : z ∈ D.A) {x : OrdReal P} (hx : x ∈ D.bS z) {k : ℕ} (hk : k < D.n z) :
    Fz E x (D.f z k x) = D.g z k x := by
  unfold Fz
  have hterm : ∀ j ∈ Finset.range (D.n z - 1),
      Nj E j x (D.clampj z j x (D.f z k x)) - D.g z j x =
        (D.g z (j + 1) x - D.g z j x) * (if j < k then 1 else 0) := by
    intro j hj
    have hj' : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    unfold clampj
    split_ifs with h
    · rw [min_eq_right (D.f_le hz h hk hx), max_eq_right (D.f_le hz (Nat.le_succ j) hj' hx),
        Nj_right hEc hz hx hj']
      ring
    · push Not at h
      rw [min_eq_left (D.f_le hz (by omega) hj' hx), max_eq_left (D.f_le hz h
        (Nat.lt_of_succ_lt hj') hx), Nj_left hEc hz hx hj']
      ring
  rw [Finset.sum_congr rfl hterm, CutPair.sum_ite_lt (fun j ↦ D.g z j x) (by omega)]
  ring

variable {G : OrdReal P → ℝ → ℝ}
  (hEL : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ r ∈ Icc (D.f z 0 y) (D.f z (D.n z - 1) y),
    Ex E y r = G y r)
  (hLcut : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z, G y (D.f z j y) = D.g z j y)
  (hLmono : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A,
    MonotoneOn (G y) (Icc (D.f z 0 y) (D.f z (D.n z - 1) y)))
include hEL hLcut hLmono

omit hEc in
lemma Nj_link (hz : z ∈ D.A) {y : OrdReal P} (hy : y ∈ spanned (Ioi z) ∩ cellsOf D.A) {j : ℕ}
    (hj : j + 1 < D.n z) {s : ℝ} (hs : s ∈ Icc (D.f z j y) (D.f z (j + 1) y)) :
    Nj E j y s = G y s := by
  have hyS : y ∈ D.bS z := ⟨spanned_mono (fun _ h ↦ le_of_lt h) hy.1, hy.2⟩
  have hn := D.n_pos z hz
  have h0 := D.f_le hz (Nat.zero_le j) (Nat.lt_of_succ_lt hj) hyS
  have h1 := D.f_le hz (show j + 1 ≤ D.n z - 1 by omega) (by omega) hyS
  have hfib : ∀ r ∈ Icc (D.f z j y) s, r ∈ Icc (D.f z 0 y) (D.f z (D.n z - 1) y) :=
    fun r hr ↦ ⟨h0.trans hr.1, hr.2.trans (hs.2.trans h1)⟩
  have hsfib := hfib s ⟨hs.1, le_rfl⟩
  have hR : Rj E j y s = G y s := by
    rw [Rj_of_le hs.1 fun r hr ↦ ?_, hEL y hy s hsfib]
    rw [hEL y hy r (hfib r hr), hEL y hy s hsfib]
    exact hLmono y hy (hfib r hr) hsfib hr.2
  unfold Nj
  rw [hR, cj_link hy.1, zero_mul, zero_mul, add_zero, sub_zero]
  refine min_eq_left ?_
  rw [← hLcut y hy (j + 1) hj]
  exact hLmono y hy hsfib ⟨D.f_le hz (Nat.zero_le _) hj hyS, h1⟩ hs.2

omit hEc in
/-- **Over the link the new fibre maps are the given ones.** -/
lemma Fz_link (hz : z ∈ D.A) {y : OrdReal P} (hy : y ∈ spanned (Ioi z) ∩ cellsOf D.A) {t : ℝ}
    (ht : t ∈ Icc (D.f z 0 y) (D.f z (D.n z - 1) y)) : Fz E y t = G y t := by
  have hyS : y ∈ D.bS z := ⟨spanned_mono (fun _ h ↦ le_of_lt h) hy.1, hy.2⟩
  have hn := D.n_pos z hz
  unfold Fz
  have hterm : ∀ j ∈ Finset.range (D.n z - 1),
      Nj E j y (D.clampj z j y t) - D.g z j y =
        G y (max (D.f z j y) (min t (D.f z (j + 1) y))) - G y (D.f z j y) := by
    intro j hj
    have hj' : j + 1 < D.n z := by have := Finset.mem_range.1 hj; omega
    rw [Nj_link hEL hLcut hLmono hz hy hj' (clampj_mem hz hyS hj' t),
      hLcut y hy j (Nat.lt_of_succ_lt hj')]
    rfl
  rw [Finset.sum_congr rfl hterm, CutPair.sum_clamp_telescope (fun j ↦ D.f z j y) (G y) t
    (D.n z - 1) fun i j hij hj ↦ D.f_le hz hij (by omega) hyS,
    min_eq_left ht.2, max_eq_right ht.1, ← hLcut y hy 0 hn]
  ring

end Build

/-- **One step**: given fibre maps over the link of `z` in the base that take cuts to cuts, are
monotone and jointly continuous, there are fibre maps over the dual cell of `z` taking cuts to cuts,
strictly increasing, jointly continuous over the closed dual cell in the base, and equal to the
given ones over the link. -/
theorem exists_step [Fintype P] {z : P} (hz : z ∈ D.A) (hg : D.GStrict) {G : OrdReal P → ℝ → ℝ}
    (hLc : ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) (D.linkTot z))
    (hLcut : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z, G y (D.f z j y) = D.g z j y)
    (hLmono : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A,
      MonotoneOn (G y) (Icc (D.f z 0 y) (D.f z (D.n z - 1) y))) :
    ∃ F : OrdReal P → ℝ → ℝ, (∀ x ∈ dualCell z, ∀ i < D.n z, F x (D.f z i x) = D.g z i x) ∧
      (∀ x ∈ dualCell z, StrictMonoOn (F x) (Icc (D.f z 0 x) (D.f z (D.n z - 1) x))) ∧
      ContinuousOn (fun q : OrdReal P × ℝ ↦ F q.1 q.2) (D.bS z ×ˢ univ) ∧
      ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ t ∈ Icc (D.f z 0 y) (D.f z (D.n z - 1) y),
        F y t = G y t := by
  obtain ⟨E, hE⟩ := D.exists_tietze hz hLc hLcut
  have hEc : ∀ x ∈ D.bS z, ∀ j < D.n z, Ex E x (D.f z j x) = D.g z j x := fun x hx j hj ↦ by
    rw [Ex_eq hx, hE _ (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, rfl⟩))]
    exact D.tdata_cut hz hLcut hx hj
  have hEL : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ r ∈ Icc (D.f z 0 y) (D.f z (D.n z - 1) y),
      Ex E y r = G y r := fun y hy r hr ↦ by
    have hyS : y ∈ D.bS z := ⟨spanned_mono (fun _ h ↦ le_of_lt h) hy.1, hy.2⟩
    rw [Ex_eq hyS, hE _ (Or.inl ⟨hy.1, hr⟩)]
    exact tdata_Q₁ (q := ⟨(y, r), hyS, trivial⟩) ⟨hy.1, hr⟩
  refine ⟨Fz E, fun x hx i hi ↦ Fz_cut hEc hz ⟨CutPair.mem_spanned_of_dualCell hx,
    D.dualCell_subset hz hx⟩ hi, fun x hx ↦ Fz_strictMonoOn hz hg hx, continuousOn_Fz hz,
    fun y hy t ht ↦ Fz_link hEL hLcut hLmono hz hy ht⟩

/-! ### The induction from the vertices down -/

/-- The total space over the closed dual cell of `c` in the base, with the fibres of `c`. -/
def cTot (c : P) : Set (OrdReal P × ℝ) :=
  {q | q.1 ∈ D.bS c ∧ q.2 ∈ Icc (D.f c 0 q.1) (D.f c (D.n c - 1) q.1)}

/-- The fibre maps `G` are **good over `c`**: cuts to cuts and strictly increasing over the dual
cell, jointly continuous over its closure in the base. -/
def Good (G : OrdReal P → ℝ → ℝ) (c : P) : Prop :=
  (∀ x ∈ dualCell c, ∀ i < D.n c, G x (D.f c i x) = D.g c i x) ∧
    (∀ x ∈ dualCell c, StrictMonoOn (G x) (Icc (D.f c 0 x) (D.f c (D.n c - 1) x))) ∧
    ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) (D.cTot c)

lemma fib_eq {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ D.bS c) :
    Icc (D.f c 0 x) (D.f c (D.n c - 1) x) =
      Icc (D.f (leastVertex x) 0 x) (D.f (leastVertex x) (D.n (leastVertex x) - 1) x) := by
  rw [(D.land_zero c hc x hx).1, (D.land_last c hc x hx).1]

lemma mem_bS_leastVertex {x : OrdReal P} (hx : x ∈ cellsOf D.A) : x ∈ D.bS (leastVertex x) :=
  ⟨fun _ h ↦ leastVertex_le x h, hx⟩

lemma cTot_inter_subset {c : P} (hc : c ∈ D.A) {S : Set (OrdReal P × ℝ)}
    (hS : ∀ q ∈ S, q.1 ∈ cellsOf D.A ∧ q.2 ∈ Icc (D.f (leastVertex q.1) 0 q.1)
      (D.f (leastVertex q.1) (D.n (leastVertex q.1) - 1) q.1)) :
    S ∩ (spanned (Ici c) ×ˢ univ) ⊆ D.cTot c := by
  rintro q ⟨hq, hqc, -⟩
  have hqS : q.1 ∈ D.bS c := ⟨hqc, (hS q hq).1⟩
  exact ⟨hqS, D.fib_eq hc hqS ▸ (hS q hq).2⟩

/-- Continuity over a set of points over the base with their own fibres, from goodness of the
cells below. -/
lemma continuousOn_of_good {G : OrdReal P → ℝ → ℝ} [Finite P] {S : Set (OrdReal P × ℝ)}
    (B : Set P) (hB : ∀ q ∈ S, leastVertex q.1 ∈ B)
    (hS : ∀ q ∈ S, q.1 ∈ cellsOf D.A ∧ q.2 ∈ Icc (D.f (leastVertex q.1) 0 q.1)
      (D.f (leastVertex q.1) (D.n (leastVertex q.1) - 1) q.1))
    (hG : ∀ c ∈ D.A, c ∈ B → D.Good G c) :
    ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) S := by
  intro q hq
  refine continuousWithinAt_of_closed_cover (ι := {c // c ∈ D.A ∧ c ∈ B})
    (fun c ↦ spanned (Ici c.1) ×ˢ univ) (fun c ↦ (isClosed_spanned _).prod isClosed_univ)
    (fun q' hq' ↦ mem_iUnion.2 ⟨⟨leastVertex q'.1, (hS q' hq').1, hB q' hq'⟩,
      fun _ h ↦ leastVertex_le q'.1 h, trivial⟩) fun c hc ↦ ?_
  exact ((hG c.1 c.2.1 c.2.2).2.2 q (D.cTot_inter_subset c.2.1 hS ⟨hq, hc⟩)).mono
    (D.cTot_inter_subset c.2.1 hS)

/-- The hypotheses of the step at `z`, from goodness over the cells above `z`. -/
lemma step_hyps [Finite P] {z : P} (hz : z ∈ D.A) {G : OrdReal P → ℝ → ℝ}
    (hG : ∀ c ∈ D.A, z < c → D.Good G c) :
    ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) (D.linkTot z) ∧
    (∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, ∀ j < D.n z, G y (D.f z j y) = D.g z j y) ∧
    (∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A,
      MonotoneOn (G y) (Icc (D.f z 0 y) (D.f z (D.n z - 1) y))) := by
  have hyS : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, y ∈ D.bS z := fun y hy ↦
    ⟨spanned_mono (fun _ h ↦ le_of_lt h) hy.1, hy.2⟩
  have hlt : ∀ y ∈ spanned (Ioi z) ∩ cellsOf D.A, z < leastVertex y := fun y hy ↦
    hy.1 (leastVertex_mem y)
  refine ⟨D.continuousOn_of_good (Ioi z) (fun q hq ↦ hlt q.1 hq.1) (fun q hq ↦ ⟨hq.1.2,
    D.fib_eq hz (hyS q.1 hq.1) ▸ hq.2⟩) hG, fun y hy j hj ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨m, hm, hf, hg'⟩ := D.land z hz j hj y (hyS y hy)
    rw [hf, hg']
    exact (hG _ hy.2 (hlt y hy)).1 y rfl m hm
  · rw [D.fib_eq hz (hyS y hy)]
    exact ((hG _ hy.2 (hlt y hy)).2.1 y rfl).monotoneOn

/-- **Good fibre maps over the cells of any upper set**, by induction from the vertices down. -/
theorem exists_good [Fintype P] [DecidableEq P] (hg : D.GStrict) :
    ∀ U : Finset P, IsUpperSet (U : Set P) → ∃ G, ∀ c ∈ D.A, c ∈ U → D.Good G c := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hU
  rcases U.eq_empty_or_nonempty with hne | hne
  · exact ⟨fun _ _ ↦ 0, fun c _ hc ↦ by simp [hne] at hc⟩
  obtain ⟨z, hzmin⟩ := U.exists_minimal hne
  have hzU : z ∈ U := hzmin.prop
  have hmin : ∀ c ∈ U, c ≤ z → c = z := fun c hc h ↦ hzmin.eq_of_le hc h
  have hU' : IsUpperSet ((U.erase z : Finset P) : Set P) := by
    intro a b hab ha
    have ha' := Finset.mem_erase.1 ha
    refine Finset.mem_erase.2 ⟨fun hb ↦ ha'.1 (hmin a ha'.2 (hb ▸ hab)), hU hab ha'.2⟩
  obtain ⟨G, hG⟩ := ih _ (Finset.erase_ssubset hzU) hU'
  have hne' : ∀ c ∈ U, c ≠ z → c ∈ U.erase z := fun c hc h ↦ Finset.mem_erase.2 ⟨h, hc⟩
  by_cases hzA : z ∈ D.A
  swap
  · exact ⟨G, fun c hc hcU ↦ hG c hc (hne' c hcU fun h ↦ hzA (h ▸ hc))⟩
  have habove : ∀ c ∈ D.A, z < c → D.Good G c := fun c hc hzc ↦
    hG c hc (hne' c (hU hzc.le hzU) hzc.ne')
  obtain ⟨hLc, hLcut, hLmono⟩ := D.step_hyps hzA habove
  obtain ⟨F, hFc, hFs, hFcont, hFL⟩ := D.exists_step hzA hg hLc hLcut hLmono
  classical
  let G' : OrdReal P → ℝ → ℝ := fun x ↦ if leastVertex x = z then F x else G x
  have hG'z : ∀ x ∈ dualCell z, G' x = F x := fun x hx ↦ by
    simp only [G', show leastVertex x = z from hx, ite_true]
  have hG'ne : ∀ x, leastVertex x ≠ z → G' x = G x := fun x hx ↦ by
    simp only [G', hx, ite_false]
  refine ⟨G', fun c hc hcU ↦ ?_⟩
  by_cases hcz : c = z
  · subst hcz
    refine ⟨fun x hx i hi ↦ by rw [hG'z x hx]; exact hFc x hx i hi,
      fun x hx ↦ by rw [hG'z x hx]; exact hFs x hx, ?_⟩
    refine (hFcont.mono fun q (hq : q ∈ D.cTot c) ↦ ⟨hq.1, trivial⟩).congr fun q (hq : q ∈ D.cTot c) ↦ ?_
    by_cases hlv : leastVertex q.1 = c
    · exact congrFun (hG'z q.1 hlv) q.2
    · have hL : q.1 ∈ spanned (Ioi c) ∩ cellsOf D.A := by
        refine ⟨?_, hq.1.2⟩
        rcases (CutPair.spanned_Ici_eq c ▸ hq.1.1 : q.1 ∈ dualCell c ∪ spanned (Ioi c)) with h | h
        · exact absurd h hlv
        · exact h
      change G' q.1 q.2 = F q.1 q.2
      rw [hG'ne q.1 hlv, hFL q.1 hL q.2 hq.2]
  · have hcU' := hne' c hcU hcz
    have hGc := hG c hc hcU'
    have hlvne : ∀ x ∈ spanned (Ici c), leastVertex x ≠ z := fun x hx h ↦
      hcz (hmin c hcU (h ▸ hx (leastVertex_mem x)))
    refine ⟨fun x hx i hi ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rw [hG'ne x (hlvne x (CutPair.mem_spanned_of_dualCell hx))]; exact hGc.1 x hx i hi
    · rw [hG'ne x (hlvne x (CutPair.mem_spanned_of_dualCell hx))]; exact hGc.2.1 x hx
    · refine hGc.2.2.congr fun q hq ↦ ?_
      change G' q.1 q.2 = G q.1 q.2
      rw [hG'ne q.1 (hlvne q.1 hq.1.1)]

/-- **Every weak cut pair with strict target cuts has an interpolation.** -/
theorem hasInterp [Fintype P] [DecidableEq P] (hg : D.GStrict) : D.HasInterp := by
  obtain ⟨G, hG⟩ := D.exists_good hg Finset.univ (by simp [isUpperSet_univ])
  refine ⟨G, fun z hz x hx i hi ↦ (hG z hz (Finset.mem_univ _)).1 x hx i hi,
    fun z hz x hx ↦ (hG z hz (Finset.mem_univ _)).2.1 x hx, ?_⟩
  exact D.continuousOn_of_good univ (fun _ _ ↦ mem_univ _) (fun q hq ↦ hq)
    fun c hc _ ↦ hG c hc (Finset.mem_univ _)

end WCutPair

/-- **The interpolation step holds for all bases** (DD arXiv:2112.14700, Constr 4.92, over a base
that need not be open): every weak cut pair over a finite poset with strict target cuts has an
interpolation. -/
theorem weakInterp : WeakInterp.{w} := fun _ _ _ _ D hg ↦ D.hasInterp hg

end FCT.Mesh.Interp
