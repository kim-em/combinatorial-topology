module

public import FCT.Alexander.BoxTrace
public import FCT.Alexander.PetalTouch

/-!
# The thin filling of a stack with one run

The box cut of a stack with one run (W3 brief §36a, §37a), assembled: the normal form
`StackRunThinFillingNormal` holds (`stackRunThinFillingNormal`), hence so do
`StackRunThinFilling` (`stackRunThinFilling`), the rim-disk case `RimDiskFillingZero`
(`rimDiskFillingZero`) and the rim-cap case `RimCapFillingZero` (`rimCapFillingZero`), and
Alexander's theorem reduces to the saddle pieces alone
(`ballFilling_three_of_saddleTouchFree_blocked`,
`ballFilling_three_of_rimTouch_blocked`).

Let a run in normal form (`FCT.Alexander.BoxRun`) sit at the origin, and let `δ` be small. Inside
the cube `[-δ, δ]³` the capped stack is the cone from the origin over its trace on the cube
boundary (`exists_stackSphere_cone`). Outside the open cube it is the walled stack over `[0, δ]`
(`exists_walledStack_filling`) glued to the stack over `[δ, b]` along the level `δ` outside the
box (`IsPLBallFilling.union_level`), up to the lid: the part of the cube boundary made of the left
wall over `[0, δ]` and the top level disk in the box. The excised set bounds a ball, the lid is a
disk with rim the trace (`IsPLBallFilling.exists_chart_lid`, the trace being a PL circle by
`FCT.Alexander.BoxTrace`), and the cone over the lid glues on (`IsPLBallFilling.boxExcision`).

* **Capped slab sets** (`slabSphere`) and **the lid** (`runLid`).
* **The level data of a box cut** (`IsRunBox`), from the walled stack of a run on the left side
  (`isRunBox_of_wallBox`): the set identity of the excision (`IsRunBox.sdiff_union_eq`), the
  trace (`IsRunBox.mem_inter_sphere`), and the lid facts.
* **The left case** (`exists_filling_of_boxLeft`), and the right case by the reflection
  `y₀ ↦ -y₀` (`reflectEquiv`), which preserves the normal form and swaps the sides.

Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold Topology*, proof of
Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric

namespace FCT.Geometry

/-! ### The cube by levels -/

section Cube

/-- The sup norm on `ℝ³` by the height and the plane. -/
theorem norm_le_iff_three {p : Fin 3 → ℝ} {r : ℝ} :
    ‖p‖ ≤ r ↔ |p 0| ≤ r ∧ ‖Fin.tail p‖ ≤ r := by
  constructor
  · intro h
    exact ⟨(show |p 0| ≤ ‖p‖ by simpa using norm_le_pi_norm p 0).trans h, (norm_tail_le p).trans h⟩
  · rintro ⟨h0, h1⟩
    rw [← Fin.cons_self_tail p]
    exact norm_cons_le h0 h1

theorem norm_lt_iff_three {p : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    ‖p‖ < r ↔ |p 0| < r ∧ ‖Fin.tail p‖ < r := by
  constructor
  · intro h
    exact ⟨(show |p 0| ≤ ‖p‖ by simpa using norm_le_pi_norm p 0).trans_lt h,
      (norm_tail_le p).trans_lt h⟩
  · rintro ⟨h0, h1⟩
    rw [← Fin.cons_self_tail p]
    exact norm_cons_lt hr h0 h1

theorem norm_eq_three {p : Fin 3 → ℝ} {r : ℝ} (h0 : |p 0| ≤ r) (h1 : ‖Fin.tail p‖ ≤ r)
    (h : |p 0| = r ∨ ‖Fin.tail p‖ = r) : ‖p‖ = r := by
  refine le_antisymm (norm_le_iff_three.2 ⟨h0, h1⟩) ?_
  rcases h with h | h
  · rw [← h]; simpa using norm_le_pi_norm p 0
  · rw [← h]; exact norm_tail_le p

theorem norm_tail_eq_of_norm_eq {p : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) (h : ‖p‖ = r)
    (h0 : |p 0| < r) : ‖Fin.tail p‖ = r :=
  le_antisymm (norm_le_iff_three.1 h.le).2 (not_lt.1 fun hlt =>
    absurd ((norm_lt_iff_three hr).2 ⟨h0, hlt⟩) (not_lt.2 h.ge))

end Cube

/-! ### Capped slab sets and the lid -/

section Slab

/-- The **capped slab set** over `[a, b]`: the level sets `L t` at the heights `t ∈ [a, b]`,
capped by `Da` below and `Db` above. A capped stack is the case of the level polygons of a stack
(`stackSphere_eq_slabSphere`). -/
def slabSphere (a b : ℝ) (Da Db : Set (Fin 2 → ℝ)) (L : ℝ → Set (Fin 2 → ℝ)) :
    Set (Fin 3 → ℝ) :=
  FCT.Geometry.prism {a} Da ∪ {p | p 0 ∈ Icc a b ∧ Fin.tail p ∈ L (p 0)} ∪
    FCT.Geometry.prism {b} Db

theorem stackSphere_eq_slabSphere (n : ℕ) (P w : ℕ → Fin 2 → ℝ) (a b : ℝ)
    (Da Db : Set (Fin 2 → ℝ)) :
    stackSphere n P w a b Da Db =
      slabSphere a b Da Db (fun t => polygonSet (stackPolygon n P w t)) := rfl

theorem mem_slabSphere {a b : ℝ} {Da Db : Set (Fin 2 → ℝ)} {L : ℝ → Set (Fin 2 → ℝ)}
    {p : Fin 3 → ℝ} : p ∈ slabSphere a b Da Db L ↔ (p 0 = a ∧ Fin.tail p ∈ Da) ∨
      (p 0 ∈ Icc a b ∧ Fin.tail p ∈ L (p 0)) ∨ (p 0 = b ∧ Fin.tail p ∈ Db) := by
  simp only [slabSphere, mem_union, mem_prism, mem_singleton_iff]
  exact or_assoc

theorem mem_Icc_of_mem_slabSphere {a b : ℝ} (hab : a ≤ b) {Da Db : Set (Fin 2 → ℝ)}
    {L : ℝ → Set (Fin 2 → ℝ)} {p : Fin 3 → ℝ} (hp : p ∈ slabSphere a b Da Db L) :
    p 0 ∈ Icc a b := by
  rcases mem_slabSphere.1 hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact ⟨le_rfl, hab⟩
  · exact h
  · rw [h]; exact ⟨hab, le_rfl⟩

/-- The **lid of the box excision of a run**: the walled side over `[0, δ]` inside the closed box,
and the top level disk inside the closed box. -/
def runLid (δ : ℝ) (Dδ : Set (Fin 2 → ℝ)) (W : ℝ → Set (Fin 2 → ℝ)) : Set (Fin 3 → ℝ) :=
  {p | p 0 ∈ Icc 0 δ ∧ Fin.tail p ∈ W (p 0) ∩ closedBall 0 δ} ∪
    FCT.Geometry.prism {δ} (Dδ ∩ closedBall 0 δ)

end Slab

/-! ### The level data of a box cut -/

section RunBox

/-- **The level data of the box cut of a slab** `[0, δ]` by the box `[-δ, δ]²`, on the left side.
At each height `t ∈ [0, δ]` the level set `P t` splits into an outer part `O t`, meeting the
closed box only in the crossing points `x t`, `x' t` on its boundary, and an inner chain `K t`
in the closed box, meeting its boundary only there; the walled level set `W t` is `O t` closed
up by the arc `A t` of the box boundary. The bottom disk `D` contains `O 0` and meets the box
boundary in `A 0`; the level-`δ` disk `Dδ` contains `P δ` and meets the box boundary in `A δ`. -/
structure IsRunBox (δ b : ℝ) (D Dδ : Set (Fin 2 → ℝ)) (P W O K A : ℝ → Set (Fin 2 → ℝ))
    (x x' : ℝ → Fin 2 → ℝ) : Prop where
  pos : 0 < δ
  lt : δ < b
  P_eq : ∀ t ∈ Icc 0 δ, P t = O t ∪ K t
  W_eq : ∀ t ∈ Icc 0 δ, W t = O t ∪ A t
  outer : ∀ t ∈ Icc 0 δ, O t ∩ closedBall (0 : Fin 2 → ℝ) δ ⊆ {x t, x' t}
  inner : ∀ t ∈ Icc 0 δ, K t ⊆ closedBall (0 : Fin 2 → ℝ) δ
  inner_sphere : ∀ t ∈ Icc 0 δ, K t ∩ sphere (0 : Fin 2 → ℝ) δ ⊆ {x t, x' t}
  arc : ∀ t ∈ Icc 0 δ, A t ⊆ sphere (0 : Fin 2 → ℝ) δ
  left_mem : ∀ t ∈ Icc 0 δ, x t ∈ O t ∧ x t ∈ K t ∧ x t ∈ A t
  right_mem : ∀ t ∈ Icc 0 δ, x' t ∈ O t ∧ x' t ∈ K t ∧ x' t ∈ A t
  bot : O 0 ⊆ D
  bot_sphere : D ∩ sphere (0 : Fin 2 → ℝ) δ = A 0
  top : P δ ⊆ Dδ
  top_sphere : Dδ ∩ sphere (0 : Fin 2 → ℝ) δ = A δ

namespace IsRunBox

variable {δ b : ℝ} {D Dδ : Set (Fin 2 → ℝ)} {P W O K A : ℝ → Set (Fin 2 → ℝ)}
  {x x' : ℝ → Fin 2 → ℝ}

theorem norm_of_mem_arc (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ} (ht : t ∈ Icc 0 δ)
    {y : Fin 2 → ℝ} (hy : y ∈ A t) : ‖y‖ = δ :=
  mem_sphere_zero_iff_norm.1 (h.arc t ht hy)

theorem le_norm_of_mem_outer (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ} (ht : t ∈ Icc 0 δ)
    {y : Fin 2 → ℝ} (hy : y ∈ O t) : δ ≤ ‖y‖ := by
  by_contra hlt
  push Not at hlt
  rcases h.outer t ht ⟨hy, mem_closedBall_zero_iff.2 hlt.le⟩ with rfl | rfl
  · exact hlt.ne (h.norm_of_mem_arc ht (h.left_mem t ht).2.2)
  · exact hlt.ne (h.norm_of_mem_arc ht (h.right_mem t ht).2.2)

theorem mem_arc_of_mem_wall (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ} (ht : t ∈ Icc 0 δ)
    {y : Fin 2 → ℝ} (hy : y ∈ W t) (hyQ : ‖y‖ ≤ δ) : y ∈ A t := by
  rw [h.W_eq t ht] at hy
  rcases hy with hy | hy
  · rcases h.outer t ht ⟨hy, mem_closedBall_zero_iff.2 hyQ⟩ with rfl | rfl
    · exact (h.left_mem t ht).2.2
    · exact (h.right_mem t ht).2.2
  · exact hy

theorem mem_wall_of_mem_arc (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ} (ht : t ∈ Icc 0 δ)
    {y : Fin 2 → ℝ} (hy : y ∈ A t) : y ∈ W t := by
  rw [h.W_eq t ht]; exact Or.inr hy

theorem mem_outer_of_mem_wall (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ} (ht : t ∈ Icc 0 δ)
    {y : Fin 2 → ℝ} (hy : y ∈ W t) (hyQ : δ < ‖y‖) : y ∈ O t := by
  rw [h.W_eq t ht] at hy
  rcases hy with hy | hy
  · exact hy
  · exact absurd (h.norm_of_mem_arc ht hy) hyQ.ne'

theorem mem_level_of_mem_outer (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ O t) : y ∈ P t := by
  rw [h.P_eq t ht]; exact Or.inl hy

theorem mem_level_of_mem_inner (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ K t) : y ∈ P t := by
  rw [h.P_eq t ht]; exact Or.inr hy

theorem eq_of_mem_level_of_norm_eq (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ P t) (hyδ : ‖y‖ = δ) : y = x t ∨ y = x' t := by
  rw [h.P_eq t ht] at hy
  rcases hy with hy | hy
  · exact h.outer t ht ⟨hy, mem_closedBall_zero_iff.2 hyδ.le⟩
  · exact h.inner_sphere t ht ⟨hy, mem_sphere_zero_iff_norm.2 hyδ⟩

theorem mem_outer_of_mem_level (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ P t) (hyδ : δ ≤ ‖y‖) : y ∈ O t := by
  have hy' := hy
  rw [h.P_eq t ht] at hy
  rcases hy with hy | hy
  · exact hy
  · have hyQ := mem_closedBall_zero_iff.1 (h.inner t ht hy)
    rcases h.eq_of_mem_level_of_norm_eq ht hy' (le_antisymm hyQ hyδ) with rfl | rfl
    · exact (h.left_mem t ht).1
    · exact (h.right_mem t ht).1

theorem mem_inner_of_mem_level (h : IsRunBox δ b D Dδ P W O K A x x') {t : ℝ}
    (ht : t ∈ Icc 0 δ) {y : Fin 2 → ℝ} (hy : y ∈ P t) (hyQ : ‖y‖ ≤ δ) : y ∈ K t := by
  rw [h.P_eq t ht] at hy
  rcases hy with hy | hy
  · rcases h.outer t ht ⟨hy, mem_closedBall_zero_iff.2 hyQ⟩ with rfl | rfl
    · exact (h.left_mem t ht).2.1
    · exact (h.right_mem t ht).2.1
  · exact hy

theorem zero_mem (h : IsRunBox δ b D Dδ P W O K A x x') : (0 : ℝ) ∈ Icc 0 δ :=
  ⟨le_rfl, h.pos.le⟩

theorem self_mem (h : IsRunBox δ b D Dδ P W O K A x x') : δ ∈ Icc 0 δ :=
  ⟨h.pos.le, le_rfl⟩

theorem arc_zero_subset (h : IsRunBox δ b D Dδ P W O K A x x') : A 0 ⊆ D :=
  h.bot_sphere ▸ inter_subset_left

theorem arc_self_subset (h : IsRunBox δ b D Dδ P W O K A x x') : A δ ⊆ Dδ :=
  h.top_sphere ▸ inter_subset_left

/-- The walled level `δ` lies in the top disk outside the open box. -/
theorem wall_subset (h : IsRunBox δ b D Dδ P W O K A x x') :
    W δ ⊆ Dδ \ ball (0 : Fin 2 → ℝ) δ := by
  intro y hy
  rw [h.W_eq δ h.self_mem] at hy
  rcases hy with hy | hy
  · exact ⟨h.top (h.mem_level_of_mem_outer h.self_mem hy), fun hb =>
      absurd (mem_ball_zero_iff.1 hb) (not_lt.2 (h.le_norm_of_mem_outer h.self_mem hy))⟩
  · exact ⟨h.arc_self_subset hy, fun hb =>
      absurd (mem_ball_zero_iff.1 hb) (not_lt.2 (h.norm_of_mem_arc h.self_mem hy).ge)⟩

/-- **The set identity of the excision.** The walled slab set over `[0, δ]` (capped by the
bottom and top disks minus the open box) and the capped slab set over `[δ, b]`, with the open
walled disk at the level `δ` removed, is the capped slab set over `[0, b]` minus the open cube,
closed up by the lid. -/
theorem sdiff_union_eq (h : IsRunBox δ b D Dδ P W O K A x x') (Ds : Set (Fin 2 → ℝ)) :
    (slabSphere 0 δ (D \ ball 0 δ) (Dδ \ ball 0 δ) W ∪ slabSphere δ b Dδ Ds P) \
        FCT.Geometry.prism {δ} ((Dδ \ ball 0 δ) \ W δ) =
      (slabSphere 0 b D Ds P \ ball 0 δ) ∪ runLid δ Dδ W := by
  have hδ := h.pos
  have hδb := h.lt
  ext p
  have hball : p ∈ ball (0 : Fin 3 → ℝ) δ ↔ |p 0| < δ ∧ ‖Fin.tail p‖ < δ := by
    rw [mem_ball_zero_iff, norm_lt_iff_three hδ]
  have hrm : p ∈ FCT.Geometry.prism {δ} ((Dδ \ ball 0 δ) \ W δ) ↔
      p 0 = δ ∧ (Fin.tail p ∈ Dδ ∧ δ ≤ ‖Fin.tail p‖) ∧ Fin.tail p ∉ W δ := by
    simp only [mem_prism, mem_singleton_iff, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
  have hlid : p ∈ runLid δ Dδ W ↔ (p 0 ∈ Icc 0 δ ∧ Fin.tail p ∈ W (p 0) ∧ ‖Fin.tail p‖ ≤ δ) ∨
      (p 0 = δ ∧ Fin.tail p ∈ Dδ ∧ ‖Fin.tail p‖ ≤ δ) := by
    simp only [runLid, mem_union, mem_ofPred_eq, mem_inter_iff, mem_prism, mem_singleton_iff,
      mem_closedBall_zero_iff]
  rw [Set.mem_sdiff, mem_union, mem_union, Set.mem_sdiff, hrm, hball, hlid, mem_slabSphere,
    mem_slabSphere, mem_slabSphere]
  set t := p 0
  set y := Fin.tail p
  -- the side of the walled slab
  have side : t ∈ Icc 0 δ → y ∈ W t →
      (((t = 0 ∧ y ∈ D) ∨ (t ∈ Icc 0 b ∧ y ∈ P t) ∨ (t = b ∧ y ∈ Ds)) ∧
          ¬(|t| < δ ∧ ‖y‖ < δ)) ∨
        (t ∈ Icc 0 δ ∧ y ∈ W t ∧ ‖y‖ ≤ δ) ∨ (t = δ ∧ y ∈ Dδ ∧ ‖y‖ ≤ δ) := fun ht hy => by
    by_cases hyQ : ‖y‖ ≤ δ
    · exact Or.inr (Or.inl ⟨ht, hy, hyQ⟩)
    · push Not at hyQ
      refine Or.inl ⟨Or.inr (Or.inl ⟨⟨ht.1, ht.2.trans hδb.le⟩,
        h.mem_level_of_mem_outer ht (h.mem_outer_of_mem_wall ht hy hyQ)⟩), fun hb => ?_⟩
      linarith [hb.2]
  constructor
  · rintro ⟨hS | hS, hnot⟩
    · rcases hS with ⟨ht, hy, hyb⟩ | ⟨ht, hy⟩ | ⟨ht, hy, hyb⟩
      · refine Or.inl ⟨Or.inl ⟨ht, hy⟩, fun hb => hyb (mem_ball_zero_iff.2 hb.2)⟩
      · exact side ht hy
      · have hyW : y ∈ W δ := by
          by_contra hyW
          exact hnot ⟨ht, ⟨hy, not_lt.1 fun hlt => hyb (mem_ball_zero_iff.2 hlt)⟩, hyW⟩
        rw [← ht] at hyW
        exact side (ht ▸ h.self_mem) hyW
    · rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩
      · by_cases hyQ : ‖y‖ ≤ δ
        · exact Or.inr (Or.inr ⟨ht, hy, hyQ⟩)
        · push Not at hyQ
          have hyW : y ∈ W δ := by
            by_contra hyW
            exact hnot ⟨ht, ⟨hy, hyQ.le⟩, hyW⟩
          rw [← ht] at hyW
          exact side (ht ▸ h.self_mem) hyW
      · refine Or.inl ⟨Or.inr (Or.inl ⟨⟨hδ.le.trans ht.1, ht.2⟩, hy⟩), fun hb => ?_⟩
        have := hb.1
        rw [abs_of_nonneg (hδ.le.trans ht.1)] at this
        linarith [ht.1]
      · refine Or.inl ⟨Or.inr (Or.inr ⟨ht, hy⟩), fun hb => ?_⟩
        have := hb.1
        rw [ht, abs_of_pos (hδ.trans hδb)] at this
        linarith
  · rintro (⟨hS, hnb⟩ | hL)
    · rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy⟩
      · have hyδ : δ ≤ ‖y‖ := not_lt.1 fun hlt => hnb ⟨by rw [ht, abs_zero]; exact hδ, hlt⟩
        refine ⟨Or.inl (Or.inl ⟨ht, hy, fun hb => absurd (mem_ball_zero_iff.1 hb)
          (not_lt.2 hyδ)⟩), fun ⟨ht', _⟩ => hδ.ne (ht.symm.trans ht')⟩
      · by_cases htδ : t < δ
        · have ht' : t ∈ Icc 0 δ := ⟨ht.1, htδ.le⟩
          have hyδ : δ ≤ ‖y‖ := not_lt.1 fun hlt =>
            hnb ⟨by rw [abs_of_nonneg ht.1]; exact htδ, hlt⟩
          refine ⟨Or.inl (Or.inr (Or.inl ⟨ht', ?_⟩)), fun ⟨ht'', _⟩ => htδ.ne ht''⟩
          rw [h.W_eq t ht']
          exact Or.inl (h.mem_outer_of_mem_level ht' hy hyδ)
        · push Not at htδ
          refine ⟨Or.inr (Or.inr (Or.inl ⟨⟨htδ, ht.2⟩, hy⟩)), ?_⟩
          rintro ⟨ht', ⟨-, hyδ⟩, hyW⟩
          rw [ht'] at hy
          rw [h.W_eq δ h.self_mem] at hyW
          exact hyW (Or.inl (h.mem_outer_of_mem_level h.self_mem hy hyδ))
      · exact ⟨Or.inr (Or.inr (Or.inr ⟨ht, hy⟩)), fun ⟨ht', _⟩ => hδb.ne (ht'.symm.trans ht)⟩
    · rcases hL with ⟨ht, hy, -⟩ | ⟨ht, hy, hyQ⟩
      · refine ⟨Or.inl (Or.inr (Or.inl ⟨ht, hy⟩)), ?_⟩
        rintro ⟨ht', -, hyW⟩
        rw [ht'] at hy
        exact hyW hy
      · refine ⟨Or.inr (Or.inl ⟨ht, hy⟩), ?_⟩
        rintro ⟨-, ⟨-, hyδ⟩, hyW⟩
        have hyA : y ∈ A δ := h.top_sphere ▸ ⟨hy, mem_sphere_zero_iff_norm.2 (le_antisymm hyQ hyδ)⟩
        exact hyW (h.mem_wall_of_mem_arc h.self_mem hyA)

/-- **The trace of the capped slab set on the cube boundary**, by levels: the inner chain at
height `δ`, the arc at height `0`, and the crossing points in between. -/
theorem mem_inter_sphere (h : IsRunBox δ b D Dδ P W O K A x x') (Ds : Set (Fin 2 → ℝ))
    (p : Fin 3 → ℝ) : p ∈ slabSphere 0 b D Ds P ∩ sphere 0 δ ↔
      (p 0 = δ ∧ Fin.tail p ∈ K δ) ∨ (p 0 = 0 ∧ Fin.tail p ∈ A 0) ∨
        (p 0 ∈ Icc 0 δ ∧ (Fin.tail p = x (p 0) ∨ Fin.tail p = x' (p 0))) := by
  have hδ := h.pos
  have hδb := h.lt
  rw [mem_inter_iff, mem_slabSphere, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hS, hp⟩
    have hle := norm_le_iff_three.1 hp.le
    rcases hS with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, -⟩
    · have hyδ := norm_tail_eq_of_norm_eq hδ hp (by rw [ht, abs_zero]; exact hδ)
      exact Or.inr (Or.inl ⟨ht, h.bot_sphere ▸ ⟨hy, mem_sphere_zero_iff_norm.2 hyδ⟩⟩)
    · have htδ : p 0 ≤ δ := (le_abs_self _).trans hle.1
      rcases htδ.lt_or_eq with htδ | htδ
      · have ht' : p 0 ∈ Icc 0 δ := ⟨ht.1, htδ.le⟩
        have hyδ := norm_tail_eq_of_norm_eq hδ hp (by rw [abs_of_nonneg ht.1]; exact htδ)
        exact Or.inr (Or.inr ⟨ht', h.eq_of_mem_level_of_norm_eq ht' hy hyδ⟩)
      · rw [htδ] at hy
        exact Or.inl ⟨htδ, h.mem_inner_of_mem_level h.self_mem hy hle.2⟩
    · have := hle.1
      rw [ht, abs_of_pos (hδ.trans hδb)] at this
      linarith
  · rintro (⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy | hy⟩)
    · refine ⟨Or.inr (Or.inl ⟨⟨by rw [ht]; exact hδ.le, by rw [ht]; exact hδb.le⟩, ?_⟩), ?_⟩
      · rw [ht]; exact h.mem_level_of_mem_inner h.self_mem hy
      · exact norm_eq_three (by rw [ht, abs_of_pos hδ]) (mem_closedBall_zero_iff.1
          (h.inner δ h.self_mem hy)) (Or.inl (by rw [ht, abs_of_pos hδ]))
    · refine ⟨Or.inl ⟨ht, h.arc_zero_subset hy⟩, ?_⟩
      exact norm_eq_three (by rw [ht, abs_zero]; exact hδ.le)
        (h.norm_of_mem_arc h.zero_mem hy).le (Or.inr (h.norm_of_mem_arc h.zero_mem hy))
    · have hxn := h.norm_of_mem_arc ht (h.left_mem _ ht).2.2
      refine ⟨Or.inr (Or.inl ⟨⟨ht.1, ht.2.trans hδb.le⟩, ?_⟩), ?_⟩
      · rw [hy]; exact h.mem_level_of_mem_outer ht (h.left_mem _ ht).1
      · rw [← hy] at hxn
        exact norm_eq_three (by rw [abs_of_nonneg ht.1]; exact ht.2) hxn.le (Or.inr hxn)
    · have hxn := h.norm_of_mem_arc ht (h.right_mem _ ht).2.2
      refine ⟨Or.inr (Or.inl ⟨⟨ht.1, ht.2.trans hδb.le⟩, ?_⟩), ?_⟩
      · rw [hy]; exact h.mem_level_of_mem_outer ht (h.right_mem _ ht).1
      · rw [← hy] at hxn
        exact norm_eq_three (by rw [abs_of_nonneg ht.1]; exact ht.2) hxn.le (Or.inr hxn)

/-- The lid lies on the cube boundary. -/
theorem runLid_subset_sphere (h : IsRunBox δ b D Dδ P W O K A x x') :
    runLid δ Dδ W ⊆ sphere 0 δ := by
  have hδ := h.pos
  rintro p (⟨ht, hy, hyQ⟩ | ⟨ht, hy, hyQ⟩)
  · have hyn := h.norm_of_mem_arc ht (h.mem_arc_of_mem_wall ht hy (mem_closedBall_zero_iff.1 hyQ))
    exact mem_sphere_zero_iff_norm.2 (norm_eq_three (by rw [abs_of_nonneg ht.1]; exact ht.2)
      hyn.le (Or.inr hyn))
  · rw [mem_singleton_iff] at ht
    exact mem_sphere_zero_iff_norm.2 (norm_eq_three (by rw [ht, abs_of_pos hδ])
      (mem_closedBall_zero_iff.1 hyQ) (Or.inl (by rw [ht, abs_of_pos hδ])))

/-- The trace lies in the lid. -/
theorem inter_sphere_subset_runLid (h : IsRunBox δ b D Dδ P W O K A x x') (Ds : Set (Fin 2 → ℝ)) :
    slabSphere 0 b D Ds P ∩ sphere 0 δ ⊆ runLid δ Dδ W := by
  intro p hp
  rcases (h.mem_inter_sphere Ds p).1 hp with ⟨ht, hy⟩ | ⟨ht, hy⟩ | ⟨ht, hy | hy⟩
  · exact Or.inr ⟨ht, h.top (h.mem_level_of_mem_inner h.self_mem hy), h.inner δ h.self_mem hy⟩
  · refine Or.inl ⟨by rw [ht]; exact h.zero_mem, ?_, ?_⟩
    · rw [ht]; exact h.mem_wall_of_mem_arc h.zero_mem hy
    · exact sphere_subset_closedBall (h.arc 0 h.zero_mem hy)
  · have hA := (h.left_mem _ ht).2.2
    rw [← hy] at hA
    exact Or.inl ⟨ht, h.mem_wall_of_mem_arc ht hA, sphere_subset_closedBall (h.arc _ ht hA)⟩
  · have hA := (h.right_mem _ ht).2.2
    rw [← hy] at hA
    exact Or.inl ⟨ht, h.mem_wall_of_mem_arc ht hA, sphere_subset_closedBall (h.arc _ ht hA)⟩

/-- At the level `δ`, the walled slab set is the walled disk. -/
theorem mem_prism_of_mem_walled (h : IsRunBox δ b D Dδ P W O K A x x') :
    ∀ p ∈ slabSphere 0 δ (D \ ball 0 δ) (Dδ \ ball 0 δ) W, p 0 = δ →
      p ∈ FCT.Geometry.prism {δ} (Dδ \ ball 0 δ) := by
  intro p hp ht
  rcases mem_slabSphere.1 hp with ⟨ht', -⟩ | ⟨-, hy⟩ | ⟨-, hy⟩
  · exact absurd (ht.symm.trans ht') h.pos.ne'
  · rw [ht] at hy
    exact ⟨ht, h.wall_subset hy⟩
  · exact ⟨ht, hy⟩

/-- A point of the top disk on the box boundary off the crossing points lies in the lid and off
the capped slab set. -/
theorem mem_runLid_notMem (h : IsRunBox δ b D Dδ P W O K A x x') (Ds : Set (Fin 2 → ℝ))
    {y : Fin 2 → ℝ} (hy : y ∈ Dδ) (hyδ : ‖y‖ = δ) (hyx : y ≠ x δ) (hyx' : y ≠ x' δ) :
    (Fin.cons δ y : Fin 3 → ℝ) ∈ runLid δ Dδ W ∧
      (Fin.cons δ y : Fin 3 → ℝ) ∉ slabSphere 0 b D Ds P := by
  refine ⟨Or.inr ⟨by simp, by simpa using hy, by simpa using hyδ.le⟩, fun hS => ?_⟩
  rcases mem_slabSphere.1 hS with ⟨ht, -⟩ | ⟨-, hy'⟩ | ⟨ht, -⟩
  · simp only [Fin.cons_zero] at ht
    exact h.pos.ne' ht
  · simp only [Fin.cons_zero, Fin.tail_cons] at hy'
    rcases h.eq_of_mem_level_of_norm_eq h.self_mem hy' hyδ with e | e
    · exact hyx e
    · exact hyx' e
  · simp only [Fin.cons_zero] at ht
    exact h.lt.ne ht

end IsRunBox

end RunBox

/-! ### The walled stack of a run on the left side -/

section Left

/-- The test point `(-δ, 0)`, the midpoint of the left side of the box, lies on the left open
arc. -/
theorem mem_boxArc_left_sdiff {x x' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hx1 : x 1 = δ)
    (hx'1 : x' 1 = -δ) : ![-δ, 0] ∈ boxArc x x' (-δ) δ \ {x, x'} := by
  refine ⟨?_, ?_⟩
  · rw [boxArc_eq]
    refine Or.inl (Or.inr (mem_segment_of_coord (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_))
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · rintro (h | h)
    · have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    · have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith

/-- **A planar set on the left of a box cut**, containing the cut points, meets the box boundary
in the left arc. -/
theorem IsBoxLeft.inter_sphere_eq {D : Set (Fin 2 → ℝ)} {x x' : Fin 2 → ℝ} {δ : ℝ}
    (hL : IsBoxLeft D x x' δ) (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) (hxD : x ∈ D) (hx'D : x' ∈ D) :
    D ∩ sphere (0 : Fin 2 → ℝ) δ = boxArc x x' (-δ) δ := by
  have hcL : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ]
  refine Subset.antisymm (fun y ⟨hyD, hys⟩ => ?_) fun y hy =>
    ⟨?_, boxArc_subset_sphere hδ hx1 hx0 hx'1 hx'0 hcL hy⟩
  · by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
    · rcases hyx with rfl | rfl
      · exact left_mem_boxArc _
      · exact right_mem_boxArc _
    · rcases sphere_subset_boxArc_union hδ hx1 hx0 hx'1 hx'0 hys with hR | hA
      · exact absurd hyD (hL.2 ⟨hR, hyx⟩)
      · exact hA
  · by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
    · rcases hyx with rfl | rfl
      · exact hxD
      · exact hx'D
    · exact interior_subset (hL.1 ⟨hy, hyx⟩)

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ}

/-- **The level data of the box cut of a run on the left side** (`IsRunBox`): the level
polygons, the walled polygons, the outer paths, the run chains and the left arcs of a run whose
box cuts (`IsWallBox`) have the bottom and level-`δ` fillings on the left. -/
theorem isRunBox_of_wallBox {δ b : ℝ} (hδ : 0 < δ) (hδb : δ < b)
    (hrun : ∀ i, k ≤ i → i < n → P i = 0) (hbox : ∀ t ∈ Icc 0 δ, IsWallBox n k P w δ t)
    {D Dδ : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ)
    (hL0 : IsBoxLeft D (wallCross P w k n δ 0) (wallCross' P w k n δ 0) δ)
    (hLδ : IsBoxLeft Dδ (wallCross P w k n δ δ) (wallCross' P w k n δ δ) δ) :
    IsRunBox δ b D Dδ (fun t => polygonSet (stackPolygon n P w t))
      (fun t => polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t))
      (fun t => pathSet (wallCross' P w k n δ t ::
        ((List.range k).map (stackVertex P w t) ++ [wallCross P w k n δ t])))
      (fun t => pathSet (wallCross P w k n δ t ::
        ((List.range (n - k)).map (fun i => stackVertex P w t (k + i)) ++
          [wallCross' P w k n δ t])))
      (fun t => boxArc (wallCross P w k n δ t) (wallCross' P w k n δ t) (-δ) δ)
      (wallCross P w k n δ) (wallCross' P w k n δ) := by
  have hcL : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ]
  have h0 := hbox 0 ⟨le_rfl, hδ.le⟩
  have hδ' := hbox δ ⟨hδ.le, le_rfl⟩
  have cutM := h0.isBoxCut_merged hδ hrun
  have cutδ := hδ'.isBoxCut hδ
  exact
    { pos := hδ
      lt := hδb
      P_eq := fun t ht => ((hbox t ht).isBoxCut hδ).eq
      W_eq := fun t ht => (hbox t ht).polygonSet_wall
      outer := fun t ht => ((hbox t ht).isBoxCut hδ).outer
      inner := fun t ht => ((hbox t ht).isBoxCut hδ).inner
      inner_sphere := fun t ht => ((hbox t ht).isBoxCut hδ).inner_sphere
      arc := fun t ht => boxArc_subset_sphere hδ (hbox t ht).x_one (hbox t ht).x_zero
        (hbox t ht).x'_one (hbox t ht).x'_zero hcL
      left_mem := fun t ht => ⟨((hbox t ht).isBoxCut hδ).left_mem,
        mem_pathSet_of_mem List.mem_cons_self, left_mem_boxArc _⟩
      right_mem := fun t ht => ⟨((hbox t ht).isBoxCut hδ).right_mem,
        mem_pathSet_of_mem (by simp), right_mem_boxArc _⟩
      bot := fun y hy => hD.subset (by rw [cutM.eq]; exact Or.inl hy)
      bot_sphere := hL0.inter_sphere_eq hδ h0.x_one h0.x_zero h0.x'_one h0.x'_zero
        (hD.subset cutM.mem_left) (hD.subset cutM.mem_right)
      top := hDδ.subset
      top_sphere := hLδ.inter_sphere_eq hδ hδ'.x_one hδ'.x_zero hδ'.x'_one hδ'.x'_zero
        (hDδ.subset cutδ.mem_left) (hDδ.subset cutδ.mem_right) }

/-- The fillings of the walled polygons at the two ends, on the left side: the fillings of the
cut polygons minus the open box (`IsBoxCut.sdiff_eq`). -/
theorem IsWallBox.isPLBallFilling_sdiff {δ t : ℝ} (h : IsWallBox n k P w δ t)
    {C O K : Set (Fin 2 → ℝ)}
    (hcut : IsBoxCut C O K (wallCross P w k n δ t) (wallCross' P w k n δ t) δ)
    (hO : O = pathSet (wallCross' P w k n δ t ::
        ((List.range k).map (stackVertex P w t) ++ [wallCross P w k n δ t])))
    {D : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 C D)
    (hL : IsBoxLeft D (wallCross P w k n δ t) (wallCross' P w k n δ t) δ) :
    IsPLBallFilling 2 (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t))
      (D \ ball 0 δ) := by
  obtain ⟨F, hF⟩ := h.simple.exists_isPLBallFilling
  obtain ⟨ψ⟩ := h.simple.nonempty_plHomeo
  have hW := h.polygonSet_wall
  rw [hW] at hF ψ
  subst hO
  have e := hcut.sdiff_eq hD hL.1 hL.2 hF ψ
  rw [e, hW]
  exact hF

end Left

/-! ### The left case -/

section LeftCase

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ}

/-- The origin is the pinch point of a capped run in normal form. -/
theorem zero_mem_stackSphere (hkn : k < n) (hrun : ∀ i, k ≤ i → i < n → P i = 0) {b : ℝ}
    {D Ds : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D) :
    (0 : Fin 3 → ℝ) ∈ stackSphere n P w 0 b D Ds := by
  have hv : stackVertex P w 0 k ∈ stackPolygon (k + 1) P w 0 :=
    List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩
  have h0 : stackVertex P w 0 k = 0 := by simp [stackVertex, hrun k le_rfl hkn]
  rw [h0] at hv
  exact Or.inl (Or.inl ⟨by simp, hD.subset (mem_polygonSet_of_mem hv)⟩)

/-- The tail map `ℝ³ → ℝ²` is continuous. -/
theorem continuous_tail_three : Continuous (Fin.tail : (Fin 3 → ℝ) → Fin 2 → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

/-- **The left case of the thin filling of a run.** In the normal form, let `δ` be small: the box
`[-δ, δ]²` cuts the slab `[0, δ]` (`IsWallBox`), the capped stack is conical in the cube
`[-δ, δ]³`, and the bottom filling and a level-`δ` filling lie on the left of the cuts. Then the
capped stack over `[0, b]` bounds a ball. -/
theorem exists_filling_of_boxLeft {b δ : ℝ} (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0) (hδ : 0 < δ) (hδb : δ < b)
    (hbox : ∀ t ∈ Icc 0 δ, IsWallBox n k P w δ t) {D Ds Dδ : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n P w b)) Ds)
    (hDδ : IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ)
    (hcone : stackSphere n P w 0 b D Ds ∩ closedBall 0 δ =
      insert 0 (convexJoin ℝ {0} (stackSphere n P w 0 b D Ds ∩ sphere 0 δ)))
    (hL0 : IsBoxLeft D (wallCross P w k n δ 0) (wallCross' P w k n δ 0) δ)
    (hLδ : IsBoxLeft Dδ (wallCross P w k n δ δ) (wallCross' P w k n δ δ) δ) :
    ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 b D Ds) B := by
  have hR := isRunBox_of_wallBox (b := b) hδ hδb hrun hbox hD hDδ hL0 hLδ
  have h0 := hbox 0 ⟨le_rfl, hδ.le⟩
  have hδ' := hbox δ ⟨hδ.le, le_rfl⟩
  have hk := h0.two_le
  -- the walled fillings and the walled ball
  have hF0 := h0.isPLBallFilling_sdiff (h0.isBoxCut_merged hδ hrun) rfl hD hL0
  have hFδ := hδ'.isPLBallFilling_sdiff (hδ'.isBoxCut hδ) rfl hDδ hLδ
  have h₁ : P (k - 1) 1 ≠ 0 := by
    have := h0.above
    simp only [stackVertex, zero_smul, add_zero] at this
    exact (hδ.trans this).ne'
  have h₂ : P 0 1 ≠ 0 := by
    have := h0.below
    simp only [stackVertex, zero_smul, add_zero] at this
    exact (this.trans (neg_lt_zero.2 hδ)).ne
  have hpl' := hpl.wall (by omega) hkn (hrun k le_rfl hkn) (hrun (n - 1) (by omega) (by omega))
    h₁ h₂ δ
  obtain ⟨BW, hBW⟩ := exists_stack_filling hδ (fun t ht => (hbox t ht).simple) hpl' hF0 hFδ
  obtain ⟨BU, hBU⟩ := exists_stack_filling hδb
    (fun t ht => hsimple t ⟨hδ.trans_le ht.1, ht.2⟩) hpl hDδ hDs
  rw [stackSphere_eq_slabSphere] at hBW hBU
  -- the excised set bounds a ball
  have hglue := IsPLBallFilling.union_level hBW hBU hFδ (c := δ)
    (fun p hp => (mem_Icc_of_mem_slabSphere hδ.le hp).2)
    (fun p hp => (mem_Icc_of_mem_slabSphere hδb.le hp).1) hR.mem_prism_of_mem_walled
    (fun p hp => Or.inr hp) (fun p hp => Or.inl (Or.inl ⟨hp.1, hp.2.1⟩))
  set S := stackSphere n P w 0 b D Ds with hSdef
  set Lid := runLid δ Dδ
    (fun t => polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t)) with hLiddef
  have hB : IsPLBallFilling 3 ((S \ ball 0 δ) ∪ Lid) (BW ∪ BU) := by
    rw [hSdef, stackSphere_eq_slabSphere, hLiddef, ← hR.sdiff_union_eq Ds]
    exact hglue
  -- the trace is a PL circle
  have htrace : S ∩ sphere 0 δ = polygonSet (traceList P w k n δ) := by
    ext p
    exact (hR.mem_inter_sphere Ds p).trans (mem_polygonSet_traceList hδ p).symm
  obtain ⟨φ⟩ := (h0.isSimplePolygon_traceList hδ' hδ (hsimple δ ⟨hδ, hδb.le⟩)).nonempty_plHomeo
  rw [← htrace] at φ
  -- the lid
  have hLid : Lid ⊆ sphere 0 δ := hR.runLid_subset_sphere
  have hLidc : IsClosed Lid := by
    have e : Lid = (stackSide (k + 4) (wallBase P k δ) (wallDir P w k n) 0 δ ∩
        Fin.tail ⁻¹' closedBall 0 δ) ∪ ((fun p : Fin 3 → ℝ => p 0) ⁻¹' {δ} ∩
          Fin.tail ⁻¹' (Dδ ∩ closedBall 0 δ)) := by
      ext p
      simp only [hLiddef, runLid, stackSide, mem_union, mem_ofPred_eq, mem_inter_iff,
        mem_preimage, mem_prism, and_assoc]
    rw [e]
    exact ((hpl'.isPolyhedralSet_stackSide 0 δ).isClosed.inter
      (isClosed_closedBall.preimage continuous_tail_three)).union
      ((isClosed_singleton.preimage (continuous_apply 0)).inter
        ((hDδ.isCompact.isClosed.inter isClosed_closedBall).preimage continuous_tail_three))
  have hout : ∃ y ∈ ball (0 : Fin 3 → ℝ) δ, y ∉ BW ∪ BU := by
    refine ⟨Fin.cons (-(δ / 2)) 0, mem_ball_zero_iff.2 (norm_cons_lt hδ (by
      rw [abs_neg, abs_of_pos (by positivity)]; linarith) (by simpa using hδ)), ?_⟩
    rintro (hp | hp)
    · have := hBW.ge_of_forall_ge (c := 0)
        (fun p hp => (mem_Icc_of_mem_slabSphere hδ.le hp).1) _ hp
      simp only [Fin.cons_zero] at this
      linarith
    · have := hBU.ge_of_forall_ge (c := δ)
        (fun p hp => (mem_Icc_of_mem_slabSphere hδb.le hp).1) _ hp
      simp only [Fin.cons_zero] at this
      linarith
  have hq : ∃ q ∈ sphere (0 : Fin 3 → ℝ) δ, q ∉ Lid := by
    refine ⟨Fin.cons (-δ) 0, mem_sphere_zero_iff_norm.2 (norm_eq_three (by simp [abs_of_pos hδ])
      (by simpa using hδ.le) (Or.inl (by simp [abs_of_pos hδ]))), ?_⟩
    rintro (⟨ht, -⟩ | ⟨ht, -⟩)
    · simp only [Fin.cons_zero] at ht
      linarith [ht.1]
    · simp only [Fin.cons_zero, mem_singleton_iff] at ht
      linarith
  have hne : ∃ p ∈ Lid, p ∉ S := by
    have hy := mem_boxArc_left_sdiff hδ hδ'.x_one hδ'.x'_one
    have hyn : ‖(![-δ, 0] : Fin 2 → ℝ)‖ = δ :=
      mem_sphere_zero_iff_norm.1 (boxArc_subset_sphere hδ hδ'.x_one hδ'.x_zero hδ'.x'_one
        hδ'.x'_zero (by rw [abs_neg, abs_of_pos hδ]) hy.1)
    obtain ⟨h1, h2⟩ := hR.mem_runLid_notMem Ds (interior_subset (hLδ.1 hy)) hyn
      (fun e => hy.2 (Or.inl e)) (fun e => hy.2 (Or.inr e))
    exact ⟨_, h1, h2⟩
  have hSc : IsClosed S := (isPolyhedralSet_stackSphere hpl 0 b hD hDs).isClosed
  obtain ⟨d, hd⟩ := IsPLBallFilling.exists_chart_lid hδ hSc hLid hLidc
    (hR.inter_sphere_subset_runLid Ds) φ hB hout hq hne
  exact ⟨_, IsPLBallFilling.boxExcision hδ d hLid (by rw [hd]; exact hcone)
    (fun p hp => by rw [hd]; exact ⟨hp.2, hLid hp.1⟩) hB hout⟩

end LeftCase

/-! ### The reflection and the normal form -/

section Reflect

/-- The reflection `(y₀, y₁) ↦ (-y₀, y₁)` of the plane. It preserves the normal form of a run and
swaps the two sides of the box cut. -/
noncomputable def reflectEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![-y 0, y 1]
  invFun y := ![-y 0, y 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c y := by
    ext i; fin_cases i <;> simp
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv y := by
    ext i; fin_cases i <;> simp

theorem reflectEquiv_apply (y : Fin 2 → ℝ) : reflectEquiv y = ![-y 0, y 1] := rfl

theorem norm_reflectEquiv (y : Fin 2 → ℝ) : ‖reflectEquiv y‖ = ‖y‖ := by
  have key : ∀ z : Fin 2 → ℝ, ‖reflectEquiv z‖ ≤ ‖z‖ := fun z => by
    have hz := (norm_le_iff_two (norm_nonneg z)).1 le_rfl
    refine (norm_le_iff_two (norm_nonneg z)).2 ⟨?_, ?_⟩
    · simpa [reflectEquiv_apply, abs_neg] using hz.1
    · simpa [reflectEquiv_apply] using hz.2
  refine le_antisymm (key y) ?_
  have := key (reflectEquiv y)
  rwa [show reflectEquiv (reflectEquiv y) = y from reflectEquiv.symm_apply_apply y] at this

end Reflect

section Main

/-- **The thin filling of a run, in the normal form** (`StackRunThinFillingNormal`): the capped
stack over `[0, b]` of a run in normal form bounds a ball. For small `δ` the box cut lies on one
side (`exists_wallBox_sides`); on the left this is `exists_filling_of_boxLeft`, and on the right
the reflection `reflectEquiv` moves it to the left (both cuts on the right is impossible: the
midpoint `(δ, 0)` of the right side is in the bottom filling, its mirror image `(-δ, 0)` is not in
the mirror image of that filling). -/
theorem stackRunThinFillingNormal : StackRunThinFillingNormal := by
  intro n k P w b hkn hb hpl hsimple hrun hM hd₁ hd₂ hw
  set R := reflectEquiv
  have hP : ∀ m τ, stackPolygon m (runBase P w 0 0 R) (runDir w 1 R) τ =
      (stackPolygon m P w τ).map (runChart R 0) := fun m τ => by
    rw [stackPolygon_run, div_one, zero_add]
  have hPi : ∀ i, runBase P w 0 0 R i = ![-P i 0, P i 1] := fun i => by
    simp [runBase, stackVertex, R, reflectEquiv_apply]
  have hpl' := hpl.run 0 0 R 1
  have hsimple' : ∀ t ∈ Ioc 0 b,
      IsSimplePolygon (stackPolygon n (runBase P w 0 0 R) (runDir w 1 R) t) := fun t ht => by
    rw [hP]; exact (hsimple t ht).map_runChart R 0
  have hrun' : ∀ i, k ≤ i → i < n → runBase P w 0 0 R i = 0 := fun i hki hin => by
    rw [hPi, hrun i hki hin]; ext j; fin_cases j <;> simp
  have hM' : IsSimplePolygon (stackPolygon (k + 1) (runBase P w 0 0 R) (runDir w 1 R) 0) := by
    rw [hP]; exact hM.map_runChart R 0
  have hd₁' : 4 * |runBase P w 0 0 R (k - 1) 0| ≤ runBase P w 0 0 R (k - 1) 1 := by
    simpa [hPi, abs_neg] using hd₁
  have hd₂' : 4 * |runBase P w 0 0 R 0 0| ≤ -runBase P w 0 0 R 0 1 := by
    simpa [hPi, abs_neg] using hd₂
  have hw' : ∀ i < n, 4 * ‖runDir w 1 R i‖ ≤ 1 := fun i hi => by
    rw [runDir, inv_one, one_smul, norm_reflectEquiv]; exact hw i hi
  obtain ⟨δ₁, hδ₁, hδ₁b, hside⟩ := exists_wallBox_sides hb hkn hpl hsimple hrun hM hd₁ hd₂ hw
  obtain ⟨δ₁', hδ₁', -, hside'⟩ :=
    exists_wallBox_sides hb hkn hpl' hsimple' hrun' hM' hd₁' hd₂' hw'
  refine ⟨b, ⟨hb, le_rfl⟩, fun D Ds hD hDs => ?_⟩
  have himg : ∀ m τ (E : Set (Fin 2 → ℝ)),
      IsPLBallFilling 2 (polygonSet (stackPolygon m P w τ)) E →
      IsPLBallFilling 2 (polygonSet (stackPolygon m (runBase P w 0 0 R) (runDir w 1 R) τ))
        (runChart R 0 '' E) := fun m τ E hE => by
    rw [hP, polygonSet_map_runChart]; exact hE.image _
  have hD' := himg _ _ _ hD
  have hDs' := himg _ _ _ hDs
  obtain ⟨δ₂, hδ₂, hcone⟩ :=
    exists_stackSphere_cone hpl 0 b hD hDs (zero_mem_stackSphere hkn hrun hD)
  obtain ⟨δ₂', hδ₂', hcone'⟩ :=
    exists_stackSphere_cone hpl' 0 b hD' hDs' (zero_mem_stackSphere hkn hrun' hD')
  set δ := min (min δ₁ δ₁') (min δ₂ δ₂') with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₁') (lt_min hδ₂ hδ₂')
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1' : δ ≤ δ₁' := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2' : δ ≤ δ₂' := (min_le_right _ _).trans (min_le_right _ _)
  have hδb : δ < b := hδ1.trans_lt hδ₁b
  obtain ⟨Dδ, hDδ⟩ := (hsimple δ ⟨hδ, hδb.le⟩).exists_isPLBallFilling
  have hDδ' := himg _ _ _ hDδ
  obtain ⟨hbox, hs⟩ := hside δ hδ hδ1
  obtain ⟨hbox', hs'⟩ := hside' δ hδ hδ1'
  rcases hs D Dδ hD hDδ with ⟨hL0, hLδ⟩ | ⟨hR0, -⟩
  · exact exists_filling_of_boxLeft hkn hpl hsimple hrun hδ hδb hbox hD hDs hDδ
      (hcone δ ⟨hδ, hδ2⟩) hL0 hLδ
  rcases hs' _ _ hD' hDδ' with ⟨hL0', hLδ'⟩ | ⟨hR0', -⟩
  · obtain ⟨B', hB'⟩ := exists_filling_of_boxLeft hkn hpl' hsimple' hrun' hδ hδb hbox' hD'
      hDs' hDδ' (hcone' δ ⟨hδ, hδ2'⟩) hL0' hLδ'
    refine ⟨(runChart3 1 one_pos.ne' R 0 0).symm '' B', ?_⟩
    have hS : (runChart3 1 one_pos.ne' R 0 0).symm '' stackSphere n (runBase P w 0 0 R)
        (runDir w 1 R) 0 b (runChart R 0 '' D) (runChart R 0 '' Ds) =
        stackSphere n P w 0 b D Ds := by
      rw [ContinuousAffineEquiv.image_symm,
        stackSphere_eq_preimage_run one_pos n P w 0 b 0 R D Ds, sub_zero, one_mul]
    rw [← hS]
    exact hB'.image _
  · exfalso
    have h0 := hbox 0 ⟨le_rfl, hδ.le⟩
    have h0' := hbox' 0 ⟨le_rfl, hδ.le⟩
    have hy := mem_boxArc_right_sdiff hδ h0.x_one h0.x'_one
    have hy' := mem_boxArc_left_sdiff hδ h0'.x_one h0'.x'_one
    refine hR0'.1 hy' ⟨![δ, 0], interior_subset (hR0.2 hy), ?_⟩
    rw [runChart_apply, sub_zero, reflectEquiv_apply]
    ext j; fin_cases j <;> simp

/-- **The thin filling of a stack with one run** (`StackRunThinFilling`). -/
theorem stackRunThinFilling : StackRunThinFilling :=
  stackRunThinFilling_of_normal stackRunThinFillingNormal

/-- **The rim-disk case** (`RimDiskFillingZero`). -/
theorem rimDiskFillingZero : RimDiskFillingZero :=
  rimDiskFillingZero_of_stackRunThinFilling stackRunThinFilling

/-- **The rim-cap case** (`RimCapFillingZero`). -/
theorem rimCapFillingZero : RimCapFillingZero :=
  rimCapFillingZero_of_rimDiskFilling rimDiskFillingZero

/-- **Alexander's theorem from the relaxed saddle pieces**: the stack reduction
(`AlexanderSaddleStackRunReduction`) without its first part, now proved (`stackRunThinFilling`).
At every saddle vertex, the relaxed petal-free pieces with touching caps and the blocked pieces,
each for some radius, suffice. -/
theorem ballFilling_three_of_saddleTouchFree_blocked
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_saddleStackRunReduction ⟨stackRunThinFilling, h⟩

/-- **Alexander's theorem from the touching rim case and the blocked pieces**: the rim-touch
reduction (`AlexanderSaddleRimTouchReduction`) without its first part, now proved
(`rimCapFillingZero`). -/
theorem ballFilling_three_of_rimTouch_blocked (hT : RimTouchFillingZero)
    (h : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) → ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRimTouchReduction ⟨rimCapFillingZero, hT, h⟩

end Main

end FCT.Geometry
