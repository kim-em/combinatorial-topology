module

public import FCT.Realization.Interp

/-!
# Weak cut pairs: interpolation over a base that need not be open

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Constr 4.92 and Prop 4.86.

A cut pair (`FCT.Mesh.Interp.CutPair`) lives over the cells of a lower set `A` of `P`, so that its
base `cellsOf A` is an open, hence locally compact, subspace of `|Δ P|`.  For mixed meshes the
old cells of a completed stage need not form a lower set (`Bundle.isLowerSet_range_stageIncl_iff`),
and the realized stage need not be locally compact.

* **`Interp.WCutPair`**: a cut pair without the lower set condition (a *weak cut pair*);
  `CutPair.toW` forgets it, `WCutPair.toCutPair` adds it back.
* **`WCutPair.IsInterp D G`**: `G` is an *interpolation* of `D`: over each point `x` of the base the
  fibre map `G x` takes the `f`-cuts to the `g`-cuts, is strictly increasing between the extreme
  `f`-cuts, and `G` is jointly continuous on the total space `{(x, t) | f₀(x) ≤ t ≤ f_last(x)}`
  over the base (continuity relative to the base, not on an open set).
* Consequences: `IsInterp.mem_Icc`, `lt_iff`, `eq_iff`, **`IsInterp.exists_eq`** (onto the
  target fibre).
* **`CutPair.isInterp`**: over a lower set, the radial interpolation `CutPair.G` is one
  (`WCutPair.hasInterp_of_isLowerSet`).
* **`Interp.WeakInterp`**: the Prop that *every* weak cut pair with strict target cuts has an
  interpolation.  It is the analytic step for conservativity of mixed meshes
  (FCT/Realization/ConservativityMixed.lean), and it is proved, by Tietze extension, as
  `Interp.weakInterp` in FCT/Realization/InterpTietze.lean.

Why the radial interpolation does not apply: over a cell `z' ∈ A` the radial projection
`radProj' z' x` of a point of the base can leave the base (land on a cell outside `A`) while
converging to a point of the base, so the recursion reads the fibre map at points where none is
defined.  Over a lower set this cannot happen near the base.

**A route to `WeakInterp`** (an earlier plan; the proof in FCT/Realization/InterpTietze.lean
works directly in the fibre coordinate instead, without the reparametrization `Φ_x`).  Build `G` over the dual cells of `z ∈ A` by
recursion from the vertices down.  Over `S_z = spanned (Ici z) ∩ cellsOf A` let
`Φ_x : [0, n_z - 1] → ℝ` be the piecewise linear map with `Φ_x j = f z j x`.  The link part
`spanned (Ioi z) ∩ S_z` is closed in `S_z`, and on it `H_y = G y ∘ Φ_y` is already defined,
jointly continuous, monotone, with `H_y j = g z j y` (landing).  Tietze (real-valued, `S_z` is
metrizable) extends the function given by `H` on `(link part) × [0, n_z - 1]` and by `g z j x` on
`S_z × {j}` to `S_z × [0, n_z - 1]`.  Make it monotone on each `[j, j + 1]` by the running
supremum from `j`, cap it at `g z (j + 1) x`, and mix with weight `coords x z` with the piecewise
linear map through the `g`-cuts, for strictness inside.  Then `G x = F_x ∘ Φ_x⁻¹` on
`dualCell z`.  Continuity at a point `y` of the link: where `Φ_y` collapses an interval to `t`,
`F_y = H_y` is constant `G y t` on it, so `F_x (Φ_x⁻¹ t')` tends to `G y t` (this is how both
collapsing intervals and cuts of `y` that are not limits of cuts over `z` are handled).
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Geometry.OrdReal

namespace FCT.Mesh.Interp

universe w

/-- **Weak cut pairs**: cut pairs (`CutPair`) over the cells of any set `A ⊆ P`, so that the base
`cellsOf A` need not be open in `|Δ P|`. -/
structure WCutPair (P : Type*) [PartialOrder P] where
  /-- The cells of the base. -/
  A : Set P
  /-- The number of cuts over the dual cell of `z`. -/
  n : P → ℕ
  /-- The first system of cuts. -/
  f : P → ℕ → OrdReal P → ℝ
  /-- The second system of cuts. -/
  g : P → ℕ → OrdReal P → ℝ
  n_pos : ∀ z ∈ A, 0 < n z
  continuousOn_f : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (f z j) (spanned (Ici z) ∩ cellsOf A)
  continuousOn_g : ∀ z ∈ A, ∀ j, j < n z → ContinuousOn (g z j) (spanned (Ici z) ∩ cellsOf A)
  bdd_g : ∀ z ∈ A, ∀ j, j < n z → ∃ B, ∀ x ∈ spanned (Ici z) ∩ cellsOf A, |g z j x| ≤ B
  f_lt : ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, f z i x < f z j x
  g_mono : ∀ z ∈ A, ∀ {i j}, i < j → j < n z → ∀ x ∈ dualCell z, g z i x ≤ g z j x
  land : ∀ z ∈ A, ∀ j, j < n z → ∀ x ∈ spanned (Ici z) ∩ cellsOf A, ∃ m < n (leastVertex x),
    f z j x = f (leastVertex x) m x ∧ g z j x = g (leastVertex x) m x
  land_zero : ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f z 0 x = f (leastVertex x) 0 x ∧ g z 0 x = g (leastVertex x) 0 x
  land_last : ∀ z ∈ A, ∀ x ∈ spanned (Ici z) ∩ cellsOf A,
    f z (n z - 1) x = f (leastVertex x) (n (leastVertex x) - 1) x ∧
      g z (n z - 1) x = g (leastVertex x) (n (leastVertex x) - 1) x

variable {P : Type*} [PartialOrder P]

/-- A cut pair is a weak cut pair. -/
def CutPair.toW (D : CutPair P) : WCutPair P where
  A := D.A
  n := D.n
  f := D.f
  g := D.g
  n_pos := D.n_pos
  continuousOn_f := D.continuousOn_f
  continuousOn_g := D.continuousOn_g
  bdd_g := D.bdd_g
  f_lt := D.f_lt
  g_mono := D.g_mono
  land := D.land
  land_zero := D.land_zero
  land_last := D.land_last

namespace WCutPair

variable (D : WCutPair P)

/-- A weak cut pair over a lower set is a cut pair. -/
def toCutPair (hA : IsLowerSet D.A) : CutPair P where
  A := D.A
  isLowerSet_A := hA
  n := D.n
  f := D.f
  g := D.g
  n_pos := D.n_pos
  continuousOn_f := D.continuousOn_f
  continuousOn_g := D.continuousOn_g
  bdd_g := D.bdd_g
  f_lt := D.f_lt
  g_mono := D.g_mono
  land := D.land
  land_zero := D.land_zero
  land_last := D.land_last

/-- The second system is **strict**: its cuts do not collide. -/
def GStrict : Prop :=
  ∀ z ∈ D.A, ∀ {i j}, i < j → j < D.n z → ∀ x ∈ dualCell z, D.g z i x < D.g z j x

lemma f_le_on {z : P} (hz : z ∈ D.A) {i j : ℕ} (hij : i ≤ j) (hj : j < D.n z) {x : OrdReal P}
    (hx : x ∈ dualCell z) : D.f z i x ≤ D.f z j x := by
  rcases hij.lt_or_eq with h | rfl
  · exact (D.f_lt z hz h hj x hx).le
  · exact le_rfl

lemma f_mem_Icc {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {i : ℕ}
    (hi : i < D.n c) : D.f c i x ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x) :=
  ⟨D.f_le_on hc (Nat.zero_le i) hi hx,
    D.f_le_on hc (by omega) (Nat.sub_lt (D.n_pos c hc) one_pos) hx⟩

/-- The total space of the source over the base: points `(x, t)` of the base times `ℝ` with `t`
between the extreme `f`-cuts over `x`. -/
def totSet : Set (OrdReal P × ℝ) :=
  {q | q.1 ∈ cellsOf D.A ∧
    q.2 ∈ Icc (D.f (leastVertex q.1) 0 q.1) (D.f (leastVertex q.1) (D.n (leastVertex q.1) - 1) q.1)}

/-- **An interpolation of a weak cut pair**: fibre maps over the base taking `f`-cuts to `g`-cuts,
strictly increasing between the extreme `f`-cuts, and jointly continuous on the total space over
the base. -/
structure IsInterp (G : OrdReal P → ℝ → ℝ) : Prop where
  cut : ∀ z ∈ D.A, ∀ x ∈ dualCell z, ∀ i < D.n z, G x (D.f z i x) = D.g z i x
  strictMonoOn : ∀ z ∈ D.A, ∀ x ∈ dualCell z,
    StrictMonoOn (G x) (Icc (D.f z 0 x) (D.f z (D.n z - 1) x))
  continuousOn : ContinuousOn (fun q : OrdReal P × ℝ ↦ G q.1 q.2) D.totSet

/-- A weak cut pair **has an interpolation**. -/
def HasInterp : Prop := ∃ G, D.IsInterp G

namespace IsInterp

variable {D} {G : OrdReal P → ℝ → ℝ} (hG : D.IsInterp G)
include hG

lemma mem_Icc {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :
    G x y ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x) := by
  have h0 := D.f_mem_Icc hc hx (D.n_pos c hc)
  have h1 := D.f_mem_Icc hc hx (Nat.sub_lt (D.n_pos c hc) one_pos)
  rw [← hG.cut c hc x hx 0 (D.n_pos c hc),
    ← hG.cut c hc x hx _ (Nat.sub_lt (D.n_pos c hc) one_pos)]
  exact ⟨(hG.strictMonoOn c hc x hx).monotoneOn h0 hy hy.1,
    (hG.strictMonoOn c hc x hx).monotoneOn hy h1 hy.2⟩

/-- Comparisons with cuts are kept. -/
lemma lt_iff {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x < y ↔ D.g c i x < G x y := by
  rw [← hG.cut c hc x hx i hi]
  exact ((hG.strictMonoOn c hc x hx).lt_iff_lt (D.f_mem_Icc hc hx hi) hy).symm

lemma eq_iff {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y : ℝ}
    (hy : y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) {i : ℕ} (hi : i < D.n c) :
    D.f c i x = y ↔ D.g c i x = G x y := by
  rw [← hG.cut c hc x hx i hi]
  exact ((hG.strictMonoOn c hc x hx).injOn.eq_iff (D.f_mem_Icc hc hx hi) hy).symm

/-- **The fibre map is onto the target fibre.** -/
lemma exists_eq {c : P} (hc : c ∈ D.A) {x : OrdReal P} (hx : x ∈ dualCell c) {y' : ℝ}
    (hy' : y' ∈ Icc (D.g c 0 x) (D.g c (D.n c - 1) x)) :
    ∃ y ∈ Icc (D.f c 0 x) (D.f c (D.n c - 1) x), G x y = y' := by
  have hxA : x ∈ cellsOf D.A := by
    change leastVertex x ∈ D.A
    rw [show leastVertex x = c from hx]
    exact hc
  have hcont : ContinuousOn (G x) (Icc (D.f c 0 x) (D.f c (D.n c - 1) x)) :=
    hG.continuousOn.comp (Continuous.prodMk_right x).continuousOn fun t ht ↦ by
      refine ⟨hxA, ?_⟩
      change t ∈ Icc (D.f (leastVertex x) 0 x) (D.f (leastVertex x) (D.n (leastVertex x) - 1) x)
      rw [show leastVertex x = c from hx]
      exact ht
  have hle := D.f_le_on hc (Nat.zero_le _) (Nat.sub_lt (D.n_pos c hc) one_pos) hx
  have := intermediate_value_Icc hle hcont
  rw [hG.cut c hc x hx 0 (D.n_pos c hc),
    hG.cut c hc x hx _ (Nat.sub_lt (D.n_pos c hc) one_pos)] at this
  exact this hy'

end IsInterp

end WCutPair

/-- **Over a lower set the radial interpolation is an interpolation** of the weak cut pair. -/
theorem CutPair.isInterp [Fintype P] [DecidableEq P] (D : CutPair P) (hg : D.GStrict) :
    D.toW.IsInterp D.G where
  cut _ hz _ hx _ hi := D.G_cut hz (CutPair.mem_spanned_of_dualCell hx) (D.dualCell_subset hz hx) hi
  strictMonoOn _ hz _ hx := D.strictMonoOn_G hg hz hx
  continuousOn := D.continuousOn_Gp.mono fun _ hq ↦ ⟨hq.1, trivial⟩

namespace WCutPair

variable (D : WCutPair P)

lemma toCutPair_gStrict (hA : IsLowerSet D.A) (hg : D.GStrict) : (D.toCutPair hA).GStrict := hg

/-- **Weak cut pairs over a lower set have interpolations.** -/
theorem hasInterp_of_isLowerSet [Fintype P] [DecidableEq P] (hA : IsLowerSet D.A)
    (hg : D.GStrict) : D.HasInterp :=
  ⟨(D.toCutPair hA).G, (D.toCutPair hA).isInterp (D.toCutPair_gStrict hA hg)⟩

end WCutPair

/-- **The interpolation step for bases that need not be open** (DD arXiv:2112.14700, Constr 4.92
over a non-locally compact base): every weak cut pair over a finite poset, with strict target cuts,
has an interpolation.  It holds over lower sets (`WCutPair.hasInterp_of_isLowerSet`), and in
general (`Interp.weakInterp`, FCT/Realization/InterpTietze.lean). -/
def WeakInterp : Prop :=
  ∀ (P : Type w) [PartialOrder P] [Fintype P] [DecidableEq P] (D : WCutPair P), D.GStrict →
    D.HasInterp

end FCT.Mesh.Interp
