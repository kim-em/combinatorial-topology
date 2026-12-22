module

public import FCT.Tangle.CurveBoundary
public import FCT.Tangle.MorseReplacement
public import FCT.Tangle.Automatic

/-!
# Curve tangles are Morse tangles (Wei's thesis Conj 6.4 for curves)

Wei proves the curve case of the Morse replacement conjecture (TT
`ReframingSlabs.one_two_morse`, `SingularityCuts.cup_morse`, `cap_morse`, `extreme_collar`,
`MorseReplacement.curve_morseDecompositionAt`; statements only): every `(1, 2)`-tangle is a Morse
tangle, so a relatively framed curve singularity is its own Morse replacement.

* `HandleCollar.extreme`: the identity collar model of a handle whose corner is empty, with an
  empty wall (W `extreme_collar`).
* `LSTower.nonempty_boundaryComparison`: a marked boundary that is the disjoint union of its two
  finite marked end faces compares with any finite `A₀ ∪ B₁` with the same counts.
* **`LSTower.IsSingularity.equatorial_or_morse_curve`**: a fibrewise open `1`-singularity of
  height two over a one-point base is Morse of index `0` (two outgoing points, a cup), Morse of
  index `1` (two incoming points, a cap) or equatorial (one point at each end).
* **`LSTower.morseTangle_of_isTangle_curve`** (W `one_two_morse`): over a one-point base every
  fibrewise open `(1, 2)`-tangle is a Morse tangle.
* **`LSTower.RelativeFraming.curve_morseDecompositionAt`** (W `curve_morseDecompositionAt`).

W reaches the cut through the classification of normal `1`-singularities (Ex 3.31) and
`compact_singularity`; natively the count of the marked boundary
(`IsSingularity.markedBoundary_curve`) decides the cut, and the classification is not used.  The
equatorial case needs boundary globularity, which Cor 4.18 gives over any one-point base
(`LSTower.globular_of_dim_le_one_of_subsingleton`).

Row GE20 of `docs/ReferenceResults.md`.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry


namespace FCT.Geometry

/-- The empty corner gives an empty wall: a homeomorphism of two empty sets. -/
def plHomeoOfEmpty {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T1Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T1Space F] {X : Set E} {Y : Set F}
    (hX : X = ∅) (hY : Y = ∅) : PLHomeo X Y :=
  have : IsEmpty X := by rw [hX]; infer_instance
  have : IsEmpty Y := by rw [hY]; infer_instance
  let h : X ≃ₜ Y :=
    { toFun := fun x => isEmptyElim x
      invFun := fun y => isEmptyElim y
      left_inv := fun x => isEmptyElim x
      right_inv := fun y => isEmptyElim y
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  ⟨h, ⟨⟨0, isPLOn_of_finite (hX ▸ finite_empty) _, fun x => isEmptyElim x⟩,
    ⟨0, isPLOn_of_finite (hY ▸ finite_empty) _, fun y => isEmptyElim y⟩⟩⟩


lemma closedDisk_zero : closedDisk 0 = univ :=
  eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x 0]; exact Metric.mem_closedBall_self zero_le_one

lemma diskBoundary_one : diskBoundary 1 = {fun _ => 1, fun _ => -1} := by
  ext x
  have hx : x = fun _ => x 0 := funext fun j => by rw [Subsingleton.elim j 0]
  change dist x 0 = 1 ↔ _
  rw [dist_zero_right, hx, pi_norm_const, Real.norm_eq_abs, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases (abs_eq zero_le_one).1 h with h | h
    · exact Or.inl (funext fun _ => h)
    · exact Or.inr (funext fun _ => h)
  · rintro (h | h)
    · rw [congrFun h 0, abs_one]
    · rw [congrFun h 0, abs_neg, abs_one]

lemma ncard_diskBoundary_one : (diskBoundary 1).ncard = 2 := by
  rw [diskBoundary_one, ncard_pair]
  intro h
  have := congrFun h 0
  norm_num at this

lemma finite_diskBoundary_one : (diskBoundary 1).Finite := by
  rw [diskBoundary_one]; exact toFinite _

lemma ncard_closedDisk_zero : (closedDisk 0).ncard = 1 := by
  rw [closedDisk_zero, ncard_univ, Nat.card_unique]

end FCT.Geometry

namespace FCT.Truss

universe u u₁ v₁

namespace STower

/-- A tower of height zero over a one-point base has a point as its total poset. -/
lemma subsingleton_of_zero_of_subsingleton {B : PartOrd.{u}} [Subsingleton B] :
    ∀ {F : PartOrd.{u}}, STower B 0 F → Subsingleton F
  | _, base => ‹_›

end STower

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C]

/-- **Globularity at the first level over a one-point base** (Wei `globularAt_first`). -/
theorem globularAt_first_of_subsingleton {B : PartOrd.{u}} [Subsingleton B] {k : ℕ}
    (A : LSTower B (0 + 1 + k) C) : GlobularAt 0 k A := by
  intro x y _ hy h
  have := STower.subsingleton_of_zero_of_subsingleton (STower.lowerPart k A.tower).lower
  obtain rfl : x = y := by
    by_contra hne
    set p := levelBundle 0 k A
    have hp : p.proj x = p.proj y := Subsingleton.elim _ _
    have hlt : (⟨x, hp⟩ : {e // p.proj e = p.proj y}) < ⟨y, rfl⟩ :=
      lt_of_le_of_ne h fun e => hne (congrArg Subtype.val e)
    have := ((p.fibre (p.proj y)).dim_of_lt hlt).2
    change p.dim y = 0 at this
    rw [hy] at this
    exact absurd this (by decide)
  exact (locallyRawTrivial_refl _ h).locallyTrivial

/-- **A CMD of dimension at most one over a one-point base is globular** (Wei Cor 4.18,
`globular_of_dim_le_one`). -/
theorem globular_of_dim_le_one_of_subsingleton {B : PartOrd.{u}} [Subsingleton B] {N m : ℕ}
    {A : LSTower B N Bool} (hA : A.IsCMDmn m) (hm : m ≤ 1) : A.Globular := by
  intro n k h
  subst h
  rcases n with _ | n
  · exact globularAt_first_of_subsingleton A
  · exact globularAt_above hA (by omega)

end LSTower

/-- **The collar model of a handle with empty corner** (W `extreme_collar`): the identity chart,
with an empty wall. -/
noncomputable def HandleCollar.extreme (m i : ℕ) (h : diskBoundary i ×ˢ diskBoundary (m - i) = ∅) :
    HandleCollar m i ((Fin i → ℝ) × (Fin (m - i) → ℝ)) where
  region := handle i (m - i)
  boundary := attachingFace i (m - i) ∪ outgoingFace i (m - i)
  incoming := attachingFace i (m - i)
  wall := ∅
  outgoing := outgoingFace i (m - i)
  model :=
    have hb : attachingFace i (m - i) ∪ outgoingFace i (m - i) ⊆ handle i (m - i) :=
      union_subset (prod_mono Metric.sphere_subset_closedBall subset_rfl)
        (prod_mono subset_rfl Metric.sphere_subset_closedBall)
    have hD : (diskBoundary i ×ˢ diskBoundary (m - i)) ×ˢ Icc (0 : ℝ) 1 = ∅ := by
      rw [h, empty_prod]
    have : IsEmpty ↥((diskBoundary i ×ˢ diskBoundary (m - i)) ×ˢ Icc (0 : ℝ) 1) := by
      rw [hD]; infer_instance
    { source_boundary := hb
      source_cover := rfl
      source_seam := (attachingFace_inter_outgoingFace _ _).symm
      ambientChart := PLHomeo.refl _
      boundary_mem := fun _ => Iff.rfl
      compact_boundary := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).union
        ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
      target_boundary := hb
      closed_first := Metric.isClosed_sphere.prod Metric.isClosed_closedBall
      closed_wall := isClosed_empty
      closed_last := Metric.isClosed_closedBall.prod Metric.isClosed_sphere
      firstChart := PLHomeo.refl _
      wallChart := plHomeoOfEmpty hD rfl
      lastChart := PLHomeo.refl _
      target_cover := by rw [union_empty]
      disjoint_faces :=
        disjoint_iff_inter_eq_empty.2 ((attachingFace_inter_outgoingFace _ _).trans h)
      first_inter := by rw [inter_empty, eq_comm, image_eq_empty]; exact eq_empty_of_isEmpty _
      last_inter := by rw [inter_empty, eq_comm, image_eq_empty]; exact eq_empty_of_isEmpty _
      match_first := fun d => absurd (h.subset d.2) (notMem_empty _)
      match_last := fun d => absurd (h.subset d.2) (notMem_empty _) }


namespace LSTower

open STower.Completion

variable {B : PartOrd.{0}} {N : ℕ}

/-- **A boundary comparison of a finite marked boundary**: if the marked boundary is the disjoint
union of the two marked end faces, it has a boundary comparison onto any finite `Y = A₀ ∪ B₁`,
`A₀`, `B₁` disjoint, with the same numbers of points. -/
theorem nonempty_boundaryComparison {A : LSTower B N Bool} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Y A₀ B₁ : Set F}
    (hb : A.markedBoundary = A.markedEndFace .lower ∪ A.markedEndFace .upper)
    (hd : Disjoint (A.markedEndFace .lower) (A.markedEndFace .upper)) (hf : A.markedBoundary.Finite)
    (hY : Y = A₀ ∪ B₁) (hYd : Disjoint A₀ B₁) (hYf : Y.Finite)
    (h₁ : (A.markedEndFace .lower).ncard = A₀.ncard)
    (h₂ : (A.markedEndFace .upper).ncard = B₁.ncard) :
    Nonempty (A.BoundaryComparison Y A₀ B₁) := by
  obtain ⟨φ, hφ, hm⟩ := exists_isPLChart_split hb hY hd hYd hf hYf h₁ h₂
  exact ⟨⟨φ, hφ, fun x => (hm x).1, fun x => (hm x).2⟩⟩


/-- **A curve singularity is equatorial or Morse** (W `normal_one_two_morse`, through the count of
the marked boundary rather than the classification of Ex 3.31): a fibrewise open `1`-singularity
of height two over a one-point base is Morse of index `0` when its marked boundary lies in the
outgoing face (a cup), Morse of index `1` when it lies in the incoming face (a cap), and
equatorial when each face has one point. -/
theorem IsSingularity.equatorial_or_morse_curve [Finite B] [Subsingleton B] (A : LSTower B 2 Bool)
    (hO : A.tower.IsFibOpen) (hs : A.IsSingularity 1) : A.Equatorial 1 ∨ ∃ i, A.Morse 1 i := by
  obtain ⟨hb, hd, hn, hf⟩ := IsSingularity.markedBoundary_curve A hO hs
  have h0 : ∀ q, attachingFace 0 q = ∅ := fun q => by
    rw [attachingFace, diskBoundary_zero, empty_prod]
  have h0' : ∀ p, outgoingFace p 0 = ∅ := fun p => by
    rw [outgoingFace, diskBoundary_zero, prod_empty]
  rcases (by omega : (A.markedEndFace .lower).ncard = 0 ∧ (A.markedEndFace .upper).ncard = 2 ∨
      (A.markedEndFace .lower).ncard = 1 ∧ (A.markedEndFace .upper).ncard = 1 ∨
      (A.markedEndFace .lower).ncard = 2 ∧ (A.markedEndFace .upper).ncard = 0) with
    ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · let H := HandleCollar.extreme 1 0 (by rw [diskBoundary_zero, empty_prod])
    refine Or.inr ⟨0, by decide, by decide, hs, _, inferInstance, inferInstance, H,
      nonempty_boundaryComparison hb hd hf rfl H.model.disjoint_faces ?_ ?_ ?_⟩
    · exact (finite_empty.subset (h0 1).subset).union ((toFinite _).prod finite_diskBoundary_one)
    · change _ = (attachingFace 0 1).ncard
      rw [hl, h0, ncard_empty]
    · change _ = (closedDisk 0 ×ˢ diskBoundary 1).ncard
      rw [hr, ncard_prod, ncard_closedDisk_zero, ncard_diskBoundary_one]
  · refine Or.inl ⟨by decide, hs, ⟨hO, boundaryGlobular_of_globular hO
      (globular_of_dim_le_one_of_subsingleton hs.1.1 le_rfl)⟩, ?_⟩
    have hY : frontier (closedDisk (1 - 1) ×ˢ Icc (0 : ℝ) 1) =
        closedDisk (1 - 1) ×ˢ {0} ∪ closedDisk (1 - 1) ×ˢ {1} := by
      change frontier (closedDisk 0 ×ˢ Icc (0 : ℝ) 1) = closedDisk 0 ×ˢ {0} ∪ closedDisk 0 ×ˢ {1}
      rw [closedDisk_zero, frontier_prod_eq, frontier_univ, closure_univ,
        frontier_Icc zero_le_one, empty_prod, union_empty, insert_eq, prod_union]
    have h1 : ∀ t : ℝ, (closedDisk (1 - 1) ×ˢ ({t} : Set ℝ)).ncard = 1 := fun t => by
      change (closedDisk 0 ×ˢ ({t} : Set ℝ)).ncard = 1
      rw [ncard_prod, ncard_closedDisk_zero, ncard_singleton]
    refine nonempty_boundaryComparison hb hd hf hY
      (disjoint_prod.2 (Or.inr (disjoint_singleton.2 zero_ne_one))) ?_ (by rw [hl, h1])
      (by rw [hr, h1])
    rw [hY]
    exact ((toFinite (closedDisk 0)).prod (finite_singleton _)).union
      ((toFinite (closedDisk 0)).prod (finite_singleton _))
  · let H := HandleCollar.extreme 1 1 (by change diskBoundary 1 ×ˢ diskBoundary 0 = ∅
                                          rw [diskBoundary_zero, prod_empty])
    refine Or.inr ⟨1, by decide, le_rfl, hs, _, inferInstance, inferInstance, H,
      nonempty_boundaryComparison hb hd hf rfl H.model.disjoint_faces ?_ ?_ ?_⟩
    · exact (finite_diskBoundary_one.prod (toFinite (closedDisk 0))).union
        (finite_empty.subset (h0' 1).subset)
    · change _ = (diskBoundary 1 ×ˢ closedDisk 0).ncard
      rw [hl, ncard_prod, ncard_closedDisk_zero, ncard_diskBoundary_one]
    · change _ = (outgoingFace 1 0).ncard
      rw [hr, h0', ncard_empty]

/-- **Every `(1, 2)`-tangle is a Morse tangle** (W `ReframingSlabs.one_two_morse`): over a one-point
base, the normalised local brace at a marked cell of total transverse dimension zero is a curve
singularity, so it is equatorial or Morse. -/
theorem morseTangle_of_isTangle_curve [Finite B] [Subsingleton B] (A : LSTower B 2 Bool)
    (hO : A.tower.IsFibOpen) (ht : A.IsTangle 1) : A.MorseTangle 1 := by
  refine ⟨ht, fun x _ hz => ?_⟩
  obtain ⟨U, c, hc, -, hU, -⟩ := exists_reducedBrace_isSingularity (n := 1) (k := 0) hO ht x hz
  have hLb := A.tower.isFibOpen_localBraceOver hO x _ rfl
  have hN := (A.localBraceOver x _ rfl).nf.map.isCoarsening.isFibOpen hLb
  have hS : (U.shift 0).tower.IsFibOpen := c.isCoarsening.isFibOpen hN
  exact IsSingularity.equatorial_or_morse_curve _ hN
    (IsSingularity.of_isom hS (Isom.symm ⟨c, hc⟩) hU)

/-- **The Morse replacement conjecture holds for curves** (W `curve_morseDecompositionAt`): a
relatively framed tower of height two whose framing is `1`-dimensional is its own Morse
replacement. -/
theorem RelativeFraming.curve_morseDecompositionAt {D : Cat.{0, 0}} {K : Zig.Boundary 1 D} {a b : D}
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {T : LSTower pointPoset.{0} (1 + 1) Bool}
    {N bN A B Dw : Set E} {Nc bNc A₀ W B₁ : Set F} {Mark₀ Mark₁ : Set E}
    {collar : CollarModel N bN A B Dw Nc bNc A₀ W B₁}
    {sides : ∀ e, (sideTower K a b e).NormalizedFramingOn 0 (select A B e) (select Mark₀ Mark₁ e)}
    {P : BoundaryData K a b T Dw} {M : Set F} (H : RelativeFraming P collar sides M) :
    H.MorseDecompositionAt :=
  H.morseDecompositionAt_of_morseTangle
    (morseTangle_of_isTangle_curve T H.isFibOpen H.isTangle)

end LSTower

end FCT.Truss
