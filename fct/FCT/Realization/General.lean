module

public import FCT.Realization.CMsh

/-!
# Classifying meshes of general truss towers

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Constr 4.74 and Def 4.76
(entrance path truss bundles), Def 4.115 (classifying meshes of general `n`-trusses), Obs 4.121
(geometric realization is inverse to the entrance path truss construction); the versions over a
base poset are our extension; `docs/ReferenceResults.md` rows DD6 and DD8.

A general truss stage is realized by completing it fibrewise over the completed base
(`FCT.Truss.Bundle.stage`), realizing the closed completion, and restricting to the old strata over
the realization of the old base.  The restriction is modelled by a **partial cellular model**: a
stratified space embedded in `|Δ P|` onto the cells of a set `A ⊆ P`, strata going to dual cells
(`FCT.Mesh.PCellModel`).

* **`PCellModel.closureMeets_iff`**, **`PCellModel.entr_iff`**, **`PCellModel.fposIso`**: the
  entrance path poset of a partial cellular model by `(P, A)` is `A` with the order of `P`.
* **`MeshFamily.genStage`**: over a space with a partial cellular model by `(C, A)`, the
  realization of a closed 1-truss bundle `q : D → C` restricted to a set `O` of old elements,
  whose only new elements are fibre ends: the cuts are the sheet heights of the old singular
  elements, and an end is open where its frame end is new.  Its total space has a partial cellular
  model by `(D, O ∩ q⁻¹ A)` (**`MeshFamily.genCellModel`**).
* **`isOldPart_stage`**: the old elements of a completed stage are such a set `O`.
* **`MeshFamily.IsEntrBundle`**, **`MeshFamily.entrBundleGen`**: a 1-mesh family whose formal entrance
  paths over base arrows are bordisms has an entrance path 1-truss bundle; closed bundles do
  (`MeshFamily.isEntrBundle_of_isClosedBundle`), and so does any family identified with a truss bundle
  through its entrance path posets (**`MeshFamily.EntrIso.isEntrBundle`**, **`EntrIso.isoOver`**).
* **`entrIso_stageMesh`**: the realization of a general stage is identified with the stage.
* **`FCT.Mesh.ETrsGen`** (agreeing with `ETrs` on closed towers, `eTrsGen_eq_eTrs`),
  **`FCT.Mesh.CMshGenAux`**, **`FCT.Mesh.CMshGen`**, **`FCT.Mesh.CMshGenOver`**, and
  **`etrsCMshGenIso`**, **`etrsCMshGenOverIso`**: `ETrs (CMsh T) ≅ T` for general `n`-trusses and
  for general truss towers over a finite poset.  Check: `Tests.supp_CMshGen_openOne` (a lone
  regular element realizes to an open interval).
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry FCT.Truss FCT.Truss.Bundle

namespace FCT.Mesh

universe u v w

/-! ### Partial cellular models -/

/-- A **partial cellular model** of `(X, τ)` by `(P, A)`: an embedding into `|Δ P|` onto the cells
of `A`, carrying strata to dual cells through a labelling injective on `A`. -/
structure PCellModel {X : Type u} [TopologicalSpace X] {I : Type v} (τ : X → I) (P : Type w)
    [PartialOrder P] (A : Set P) where
  /-- The embedding into the realization. -/
  φ : X → OrdReal P
  isEmbedding : IsEmbedding φ
  range_eq : range φ = cellsOf A
  /-- The label of the stratum realizing a cell. -/
  ι : P → I
  injOn : InjOn ι A
  label : ∀ x, τ x = ι (OrdReal.leastVertex (φ x))

namespace PCellModel

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
  [PartialOrder P] {A : Set P} (M : PCellModel τ P A)

lemma leastVertex_mem (x : X) : OrdReal.leastVertex (M.φ x) ∈ A := by
  have : M.φ x ∈ cellsOf A := M.range_eq ▸ mem_range_self x
  exact this

lemma exists_pt {a : P} (ha : a ∈ A) : ∃ x, M.φ x = AbstractSimplicialComplex.vertex _ a := by
  have : AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) a ∈
      range M.φ := by
    rw [M.range_eq]
    change OrdReal.leastVertex _ ∈ A
    rw [show OrdReal.leastVertex _ = a from vertex_mem_dualCell a]; exact ha
  exact this

/-- The vertex of a cell of `A`, as a point of `X`. -/
def pt {a : P} (ha : a ∈ A) : X := (M.exists_pt ha).choose

lemma φ_pt {a : P} (ha : a ∈ A) : M.φ (M.pt ha) = AbstractSimplicialComplex.vertex _ a :=
  (M.exists_pt ha).choose_spec

lemma leastVertex_pt {a : P} (ha : a ∈ A) : OrdReal.leastVertex (M.φ (M.pt ha)) = a := by
  rw [M.φ_pt]; exact vertex_mem_dualCell a

lemma label_pt {a : P} (ha : a ∈ A) : τ (M.pt ha) = M.ι a := by rw [M.label, M.leastVertex_pt]

lemma preimage_label {a : P} (ha : a ∈ A) : τ ⁻¹' {M.ι a} = M.φ ⁻¹' dualCell a := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, M.label]
  exact ⟨fun h ↦ M.injOn (M.leastVertex_mem x) ha h, fun h ↦ congrArg M.ι h⟩

lemma nonempty_iff {i : I} : (τ ⁻¹' {i}).Nonempty ↔ ∃ a ∈ A, M.ι a = i := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, M.leastVertex_mem x, (M.label x).symm.trans hx⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨M.pt ha, M.label_pt ha⟩

lemma closure_preimage_label {a : P} (ha : a ∈ A) :
    closure (τ ⁻¹' {M.ι a}) = M.φ ⁻¹' spanned (Ici a) := by
  rw [M.preimage_label ha, M.isEmbedding.closure_eq_preimage_closure_image,
    image_preimage_eq_inter_range, M.range_eq]
  have hsub : dualCell a ⊆ cellsOf A := fun y (hy : OrdReal.leastVertex y = a) ↦
    (show OrdReal.leastVertex y ∈ A from hy ▸ ha)
  rw [inter_eq_left.2 hsub, closure_dualCell]

/-- **Formal entrance paths between cells are the order.** -/
theorem closureMeets_iff {a b : P} (ha : a ∈ A) (hb : b ∈ A) :
    ClosureMeets τ (M.ι a) (M.ι b) ↔ a ≤ b := by
  constructor
  · rintro ⟨x, hx, hxb⟩
    rw [M.closure_preimage_label ha] at hx
    rw [M.preimage_label hb] at hxb
    have hb' : b ∈ (M.φ x).val.support := hxb ▸ OrdReal.leastVertex_mem _
    exact hx hb'
  · intro hab
    refine ⟨M.pt hb, ?_, M.label_pt hb⟩
    rw [M.closure_preimage_label ha]
    intro c hc
    rw [M.φ_pt] at hc
    simp only [AbstractSimplicialComplex.support_vertex, Finset.coe_singleton,
      mem_singleton_iff] at hc
    exact hc ▸ hab

lemma exists_of_closureMeets {i j : I} (h : ClosureMeets τ i j) :
    ∃ a ∈ A, ∃ b ∈ A, M.ι a = i ∧ M.ι b = j ∧ a ≤ b := by
  obtain ⟨a, ha, rfl⟩ := M.nonempty_iff.1 h.nonempty_left
  obtain ⟨b, hb, rfl⟩ := M.nonempty_iff.1 h.nonempty_right
  exact ⟨a, ha, b, hb, rfl, rfl, (M.closureMeets_iff ha hb).1 h⟩

/-- **Chains of formal entrance paths out of a cell** end at the cells of `A` above it. -/
theorem entr_iff {a : P} (ha : a ∈ A) {j : I} :
    Entr τ (M.ι a) j ↔ ∃ b ∈ A, M.ι b = j ∧ a ≤ b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a, ha, rfl, le_rfl⟩
    | tail _ hjk ih =>
      obtain ⟨b, hb, rfl, hab⟩ := ih
      obtain ⟨b', hb', c, hc, hbb, rfl, hbc⟩ := M.exists_of_closureMeets hjk
      obtain rfl := M.injOn hb' hb hbb
      exact ⟨c, hc, rfl, hab.trans hbc⟩
  · rintro ⟨b, hb, rfl, hab⟩
    exact .single ((M.closureMeets_iff ha hb).2 hab)

theorem entr_label_iff {a b : P} (ha : a ∈ A) (hb : b ∈ A) :
    Entr τ (M.ι a) (M.ι b) ↔ a ≤ b := by
  rw [M.entr_iff ha]
  exact ⟨fun ⟨c, hc, hcb, hac⟩ ↦ M.injOn hc hb hcb ▸ hac, fun h ↦ ⟨b, hb, rfl, h⟩⟩

include M in
/-- **The entrance path order of a partial regular cell stratification is antisymmetric.** -/
theorem isEntrAntisymm : IsEntrAntisymm τ := by
  intro i j hij hji
  by_cases hi : ∃ a ∈ A, M.ι a = i
  · obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl, hab⟩ := (M.entr_iff ha).1 hij
    obtain rfl := le_antisymm hab ((M.entr_label_iff hb ha).1 hji)
    rfl
  · refine (hij.eq_of_closureMeets fun v hv ↦ ?_).symm
    exact absurd (M.nonempty_iff.1 hv.nonempty_left) hi

include M in
lemma fact : Fact (IsEntrAntisymm τ) := ⟨M.isEntrAntisymm⟩

/-- The cell of a nonempty stratum. -/
def cell (t : FPos τ) : A := ⟨OrdReal.leastVertex (M.φ t.2.some), M.leastVertex_mem _⟩

lemma ι_cell (t : FPos τ) : M.ι (M.cell t) = t.1 :=
  (M.label _).symm.trans t.2.some_mem

lemma cell_eq {t : FPos τ} {a : P} (ha : a ∈ A) (h : M.ι a = t.1) : (M.cell t : P) = a :=
  M.injOn (M.cell t).2 ha ((M.ι_cell t).trans h.symm)

/-- The nonempty stratum of a cell. -/
def stratum (a : A) : FPos τ := ⟨M.ι a, M.nonempty_iff.2 ⟨a, a.2, rfl⟩⟩

/-- **The entrance path poset of a partial regular cell stratification is its set of cells.** -/
def fposIso [Fact (IsEntrAntisymm τ)] : FPos τ ≃o A where
  toFun := M.cell
  invFun := M.stratum
  left_inv t := Subtype.ext (M.ι_cell t)
  right_inv a := Subtype.ext (M.cell_eq a.2 rfl)
  map_rel_iff' {s t} := by
    rw [FPos.le_def, ← M.ι_cell s, ← M.ι_cell t, M.entr_label_iff (M.cell s).2 (M.cell t).2]
    rfl

@[simp] lemma fposIso_apply [Fact (IsEntrAntisymm τ)] (t : FPos τ) : M.fposIso t = M.cell t :=
  rfl

/-- A function of cells, read on labels (`d` off the labels of `A`). -/
def lift {α : Type*} (f : P → α) (d : α) (s : I) : α :=
  open Classical in if h : ∃ b ∈ A, M.ι b = s then f h.choose else d

lemma lift_ι {α : Type*} (f : P → α) (d : α) {b : P} (hb : b ∈ A) : M.lift f d (M.ι b) = f b := by
  have h : ∃ b' ∈ A, M.ι b' = M.ι b := ⟨b, hb, rfl⟩
  rw [lift, dite_eq_left_of_eq_true (eq_true h), M.injOn h.choose_spec.1 hb h.choose_spec.2]

lemma lift_label {α : Type*} (f : P → α) (d : α) (x : X) :
    M.lift f d (τ x) = f (OrdReal.leastVertex (M.φ x)) := by
  rw [M.label, M.lift_ι _ _ (M.leastVertex_mem x)]

end PCellModel

/-! ### Heights from comparisons with cuts -/

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

/-- **A height is determined by comparisons with the cuts.** -/
theorem height_eq_of_cuts {b : B} {y : ℝ} {k : ℕ} (hk : k ≤ 2 * F.ncut (σ b))
    (h₁ : ∀ j < F.ncut (σ b), 2 * j + 1 ≤ k → F.cut (σ b) j b ≤ y)
    (h₂ : ∀ j < F.ncut (σ b), 2 * j + 1 < k → F.cut (σ b) j b < y)
    (h₃ : ∀ j < F.ncut (σ b), k ≤ 2 * j + 1 → y ≤ F.cut (σ b) j b)
    (h₄ : ∀ j < F.ncut (σ b), k < 2 * j + 1 → y < F.cut (σ b) j b) :
    F.height b y = k := by
  have hmax := height_le_two_ncut (F := F) b y
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hlo : 2 * m ≤ F.height b y := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · have hj : m - 1 < F.ncut (σ b) := by omega
        have := (F.le_cut_iff_height hj).not.1 (not_le.2 (h₂ _ hj (by omega)))
        omega
    have hhi : F.height b y ≤ 2 * m := by
      rcases Nat.lt_or_ge m (F.ncut (σ b)) with hm | hm
      · have := (F.cut_le_iff_height hm).not.1 (not_le.2 (h₄ _ hm (by omega)))
        omega
      · omega
    omega
  · have hm : m < F.ncut (σ b) := by omega
    have := (F.cut_le_iff_height hm).1 (h₁ _ hm le_rfl)
    have := (F.le_cut_iff_height hm).1 (h₃ _ hm le_rfl)
    omega

end MeshFamily

/-! ### The realization of a closed bundle, restricted to old elements -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {C D : Type w} [PartialOrder C] [PartialOrder D]
  (q : Bundle C D) {A : Set C} (M : PCellModel τ C A) (O : Set D)

/-- The frame-first element over `c`. -/
abbrev bot (c : C) : D := ((q.fibre c).fmin).1

/-- The frame-last element over `c`. -/
abbrev top (c : C) : D := ((q.fibre c).fmax).1

open Classical in
/-- `1` if the lower end over `c` is new. -/
def loN (c : C) : ℕ := if bot q c ∈ O then 0 else 1

open Classical in
/-- `1` if the upper end over `c` is new. -/
def hiN (c : C) : ℕ := if top q c ∈ O then 0 else 1

/-- **Old parts** of a closed bundle over `A`: the new elements over `A` are frame ends, and a
fibre with a single element is old. -/
structure IsOldPart (q : Bundle C D) (A : Set C) (O : Set D) : Prop where
  ends : ∀ e, q.proj e ∈ A → e ∉ O → e = bot q (q.proj e) ∨ e = top q (q.proj e)
  single : ∀ c ∈ A, bot q c = top q c → bot q c ∈ O

variable {q O}

lemma loN_eq_zero {c : C} : loN q O c = 0 ↔ bot q c ∈ O := by
  unfold loN; split_ifs with h <;> simp [h]

lemma hiN_eq_zero {c : C} : hiN q O c = 0 ↔ top q c ∈ O := by
  unfold hiN; split_ifs with h <;> simp [h]

lemma loN_le (c : C) : loN q O c ≤ 1 := by unfold loN; split_ifs <;> simp

lemma hiN_le (c : C) : hiN q O c ≤ 1 := by unfold hiN; split_ifs <;> simp

lemma fpos_bot (c : C) : q.fpos (bot q c) = 0 := fpos_fmin c

lemma fpos_top (c : C) : q.fpos (top q c) = q.fcard c - 1 := fpos_fmax c

lemma bot_eq_top_iff {c : C} : bot q c = top q c ↔ q.fcard c = 1 := by
  have := fcard_pos (p := q) c
  constructor
  · intro h
    have h' := congrArg q.fpos h
    rw [fpos_bot, fpos_top] at h'
    omega
  · intro h
    exact eq_of_fpos_eq (by rw [((q.fibre c).fmin).2, ((q.fibre c).fmax).2])
      (by rw [fpos_bot, fpos_top]; omega)

/-- Fibres with a new end have at least three elements. -/
lemma three_le_fcard (hc : ∀ y, (q.fibre y).IsClosed) (hO : IsOldPart q A O) {c : C} (hcA : c ∈ A)
    (h : loN q O c = 1 ∨ hiN q O c = 1) : 3 ≤ q.fcard c := by
  have hodd := fmax_fcard_odd hc c
  have hne : q.fcard c ≠ 1 := by
    intro h1
    have hb := hO.single c hcA (bot_eq_top_iff.2 h1)
    rcases h with h | h
    · rw [loN_eq_zero.2 hb] at h; exact absurd h (by decide)
    · rw [hiN_eq_zero.2 (bot_eq_top_iff.2 h1 ▸ hb)] at h; exact absurd h (by decide)
  have := fcard_pos (p := q) c
  omega

lemma sheetHeight_bot [DecidableEq C] (hc : ∀ y, (q.fibre y).IsClosed) {y : OrdReal C} {c : C}
    (hy : OrdReal.leastVertex y = c) : q.sheetHeight q.fh (bot q c) y = 0 :=
  sheetHeight_fmin hc fun _ h ↦ hy ▸ OrdReal.leastVertex_le y h

lemma sheetHeight_top [DecidableEq C] (hc : ∀ y, (q.fibre y).IsClosed) {y : OrdReal C} {c : C}
    (hy : OrdReal.leastVertex y = c) : q.sheetHeight q.fh (top q c) y = q.topHeight q.fh y :=
  sheetHeight_fmax hc fun _ h ↦ hy ▸ OrdReal.leastVertex_le y h

/-- Sheet heights of the singular elements over the least vertex are strictly ordered by frame
position. -/
lemma sheetHeight_elt_lt [DecidableEq C] (hc : ∀ y, (q.fibre y).IsClosed) {y : OrdReal C} {c : C}
    (hy : OrdReal.leastVertex y = c) {a b : ℕ}
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hab : a < b) (hbc : b < q.fcard c) :
    q.sheetHeight q.fh (q.elt c a) y < q.sheetHeight q.fh (q.elt c b) y := by
  subst hy
  have hodd := fmax_fcard_odd hc (OrdReal.leastVertex y)
  obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i := ⟨a / 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  exact sheetHeight_lt_sheetHeight hc isHeight_fpos (by rw [proj_elt, proj_elt])
    (dim_elt_two_mul hc (by omega)) (dim_elt_two_mul hc (by omega)) (by rw [proj_elt])
    (by rw [fh, fh, fpos_elt (by omega), fpos_elt (by omega)]; exact_mod_cast hab)

lemma elt_zero_eq_bot (c : C) : q.elt c 0 = bot q c := elt_zero_eq_fmin c

lemma elt_last_eq_top (c : C) : q.elt c (q.fcard c - 1) = top q c := elt_last_eq_fmax c

variable [Fintype C] [DecidableEq C]

variable (q O) in
variable (hc : ∀ y, (q.fibre y).IsClosed) (hO : IsOldPart q A O) in
/-- **The realization of a closed 1-truss bundle restricted to its old elements**, over a space
with a partial cellular model of the base (DD Def 4.115, over a base poset): the cuts over the cell of
`c` are the sheet heights of the old singular elements over `c`, and an end is open where the
corresponding frame end is new. -/
def genStage : MeshFamily τ where
  lo _ := 0
  hi x := q.topHeight q.fh (M.φ x)
  loClosed := M.lift (fun c ↦ bot q c ∈ O) False
  hiClosed := M.lift (fun c ↦ top q c ∈ O) False
  ncut := M.lift (fun c ↦ (q.fcard c + 1) / 2 - loN q O c - hiN q O c) 0
  cut s i x := M.lift (fun c ↦ q.sheetHeight q.fh (q.elt c (2 * (i + loN q O c))) (M.φ x)) 0 s
  lo_le_hi x := Finset.sum_nonneg fun _ hb ↦
    mul_nonneg (coords_pos hb).le (isHeight_fpos.nonneg _)
  closed_of_eq x h := by
    rw [M.lift_label, M.lift_label]
    have hA := M.leastVertex_mem x
    generalize hcx : OrdReal.leastVertex (M.φ x) = c at hA ⊢
    have hbt : bot q c = top q c := by
      by_contra hne
      have hlt := fcard_pos (p := q) c
      have h1 : q.fcard c ≠ 1 := fun h1 ↦ hne (bot_eq_top_iff.2 h1)
      have := sheetHeight_elt_lt hc hcx (a := 0) (b := q.fcard c - 1)
        (by omega) (by have := fmax_fcard_odd hc c; omega) (by omega) (by omega)
      rw [elt_zero_eq_bot, elt_last_eq_top, sheetHeight_bot hc hcx, sheetHeight_top hc hcx] at this
      exact this.ne h
    have hb := hO.single c hA hbt
    exact ⟨hb, hbt ▸ hb⟩
  cut_lt x {i j} hij hj := by
    rw [M.lift_label] at hj ⊢
    rw [M.lift_label]
    generalize hcx : OrdReal.leastVertex (M.φ x) = c at hj ⊢
    have hodd := fmax_fcard_odd hc c
    have := hiN_le (q := q) (O := O) c
    exact sheetHeight_elt_lt hc hcx (by omega) (by omega) (by omega) (by omega)
  cut_mem x {i} hi := by
    rw [M.lift_label] at hi
    rw [M.lift_label, M.lift_label, M.lift_label]
    generalize hcx : OrdReal.leastVertex (M.φ x) = c at hi ⊢
    have hodd := fmax_fcard_odd hc c
    have hl := loN_le (q := q) (O := O) c
    have hh := hiN_le (q := q) (O := O) c
    have hlt : 2 * (i + loN q O c) < q.fcard c := by omega
    have hd : q.dim (q.elt c (2 * (i + loN q O c))) = 0 := dim_elt_two_mul hc (by omega)
    constructor
    · by_cases hbO : bot q c ∈ O
      · exact (sheetHeight_nonneg isHeight_fpos _ _).lt_or_eq.imp id fun h ↦ ⟨hbO, h.symm⟩
      · have h1 : loN q O c = 1 := by unfold loN; simp [hbO]
        left
        have := sheetHeight_elt_lt hc hcx (a := 0) (b := 2 * (i + loN q O c))
          (by omega) (by omega) (by omega) hlt
        rwa [elt_zero_eq_bot, sheetHeight_bot hc hcx] at this
    · by_cases htO : top q c ∈ O
      · exact (sheetHeight_le_topHeight hc isHeight_fpos hd fun c' h ↦ by
          rw [proj_elt, ← hcx]; exact OrdReal.leastVertex_le _ h).lt_or_eq.imp id
            fun h ↦ ⟨htO, h⟩
      · have h1 : hiN q O c = 1 := by unfold hiN; simp [htO]
        left
        have := sheetHeight_elt_lt hc hcx (a := 2 * (i + loN q O c))
          (b := q.fcard c - 1) (by omega) (by omega) (by omega) (by omega)
        rwa [elt_last_eq_top, sheetHeight_top hc hcx] at this
  lo_cut x h := by
    rw [M.lift_label] at h
    rw [M.lift_label, M.lift_label]
    have hA := M.leastVertex_mem x
    generalize hcx : OrdReal.leastVertex (M.φ x) = c at h hA ⊢
    have h0 : loN q O c = 0 := loN_eq_zero.2 h
    refine ⟨?_, ?_⟩
    · have hh := hiN_le (q := q) (O := O) c
      have := fcard_pos (p := q) c
      rcases Nat.eq_zero_or_pos (hiN q O c) with h' | h'
      · omega
      · have := three_le_fcard hc hO hA (Or.inr (by omega)); omega
    · rw [h0, Nat.add_zero, Nat.mul_zero, elt_zero_eq_bot, sheetHeight_bot hc hcx]
  hi_cut x h := by
    rw [M.lift_label] at h
    rw [M.lift_label, M.lift_label]
    have hA := M.leastVertex_mem x
    generalize hcx : OrdReal.leastVertex (M.φ x) = c at h hA ⊢
    have h0 : hiN q O c = 0 := hiN_eq_zero.2 h
    have hodd := fmax_fcard_odd hc c
    have hl := loN_le (q := q) (O := O) c
    have := fcard_pos (p := q) c
    have h3 : loN q O c = 1 → 3 ≤ q.fcard c := fun h' ↦ three_le_fcard hc hO hA (Or.inl h')
    have hidx : 2 * ((q.fcard c + 1) / 2 - loN q O c - hiN q O c - 1 + loN q O c) =
        q.fcard c - 1 := by
      rcases Nat.eq_zero_or_pos (loN q O c) with h' | h'
      · omega
      · have := h3 (by omega); omega
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (loN q O c) with h' | h'
      · omega
      · have := h3 (by omega); omega
    · rw [hidx, elt_last_eq_top, sheetHeight_top hc hcx]
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := by
    refine Continuous.continuousOn ?_
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.isEmbedding.continuous).mul
        continuous_const
  continuousOn_cut s i _ := by
    refine Continuous.continuousOn ?_
    unfold PCellModel.lift
    split_ifs
    · exact (continuous_sheetHeight _).comp M.isEmbedding.continuous
    · exact continuous_const

variable {M} {hc : ∀ y, (q.fibre y).IsClosed} {hO : IsOldPart q A O}

lemma genStage_lift_ncut {c : C} (hcA : c ∈ A) :
    (genStage q M O hc hO).ncut (M.ι c) = (q.fcard c + 1) / 2 - loN q O c - hiN q O c := by
  unfold genStage; exact M.lift_ι (fun c ↦ (q.fcard c + 1) / 2 - loN q O c - hiN q O c) 0 hcA

lemma mem_supp_genStage {x : X} {t : ℝ} :
    t ∈ (genStage q M O hc hO).supp x ↔
      (0 < t ∨ (bot q (OrdReal.leastVertex (M.φ x)) ∈ O ∧ t = 0)) ∧
      (t < q.topHeight q.fh (M.φ x) ∨
        (top q (OrdReal.leastVertex (M.φ x)) ∈ O ∧ t = q.topHeight q.fh (M.φ x))) := by
  unfold supp genStage
  simp only [mem_ofPred_eq, M.lift_label]

variable [Fintype D]

variable (q M O hc hO) in
/-- The realization restricted to old elements sits in the realization over all of `|Δ C|`. -/
def genEmb (z : (genStage q M O hc hO).total) :
    (realStage q hc (CellModel.ordReal C)).total :=
  ⟨(M.φ z.1.1, z.1.2), by
    change _ ∈ (realStage q hc (CellModel.ordReal C)).supp _
    rw [mem_supp_realStage]
    exact ⟨(genStage q M O hc hO).lo_le_of_mem z.2, (genStage q M O hc hO).le_hi_of_mem z.2⟩⟩

omit [Fintype D] in
lemma isEmbedding_genEmb : IsEmbedding (genEmb q M O hc hO) :=
  ((M.isEmbedding.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal).codRestrict _ _

variable (q M O hc hO) in
/-- The point of `|Δ D|` of a point of the restricted realization. -/
def genPt (z : (genStage q M O hc hO).total) : OrdReal D :=
  realHomeo q hc (CellModel.ordReal C) (genEmb q M O hc hO z)

lemma genEmb_eq (z : (genStage q M O hc hO).total) :
    genEmb q M O hc hO z = realPt q hc (CellModel.ordReal C) (genPt q M O hc hO z) :=
  ((realHomeo q hc (CellModel.ordReal C)).symm_apply_apply _).symm

lemma φ_eq_map (z : (genStage q M O hc hO).total) :
    M.φ z.1.1 = OrdReal.map q.proj (genPt q M O hc hO z) :=
  congrArg (fun z' ↦ z'.1.1) (genEmb_eq z)

lemma snd_eq_height (z : (genStage q M O hc hO).total) :
    z.1.2 = Bundle.height q.fh (genPt q M O hc hO z) :=
  congrArg (fun z' ↦ z'.1.2) (genEmb_eq z)

variable (q M O) in
/-- The label of the sheet realizing an old element. -/
def genLabel (e : D) : S × ℕ := (M.ι (q.proj e), q.fpos e + 1 - 2 * loN q O (q.proj e))

omit [Fintype C] [DecidableEq C] [Fintype D] in
lemma fpos_pos_of_loN {e : D} (heO : e ∈ O) (h : loN q O (q.proj e) = 1) : 1 ≤ q.fpos e := by
  by_contra h0
  have he : e = bot q (q.proj e) :=
    eq_of_fpos_eq (by rw [((q.fibre _).fmin).2]) (by rw [fpos_bot]; omega)
  simp [loN, ← he, heO] at h

omit [Fintype C] [DecidableEq C] [Fintype D] in
lemma fpos_lt_of_hiN {e : D} (heO : e ∈ O) (h : hiN q O (q.proj e) = 1) :
    q.fpos e + 2 ≤ q.fcard (q.proj e) := by
  have hlt := fpos_lt (p := q) e
  have hodd := fmax_fcard_odd (p := q)
  by_contra h0
  have he : e = top q (q.proj e) :=
    eq_of_fpos_eq (by rw [((q.fibre _).fmax).2]) (by rw [fpos_top]; omega)
  simp [hiN, ← he, heO] at h

/-- **The sheets of the restricted realization are the dual cells of old elements.** -/
theorem genStage_tot (z : (genStage q M O hc hO).total) :
    (genStage q M O hc hO).tot z = genLabel q M O (OrdReal.leastVertex (genPt q M O hc hO z)) ∧
      OrdReal.leastVertex (genPt q M O hc hO z) ∈ O ∧
      q.proj (OrdReal.leastVertex (genPt q M O hc hO z)) ∈ A := by
  set w := genPt q M O hc hO z
  set e := OrdReal.leastVertex w
  set c := q.proj e
  have hx := φ_eq_map z
  have ht := snd_eq_height z
  have hcx : OrdReal.leastVertex (M.φ z.1.1) = c := by rw [hx, OrdReal.leastVertex_map]
  have hcy : OrdReal.leastVertex (OrdReal.map q.proj w) = c := by rw [OrdReal.leastVertex_map]
  have hA : c ∈ A := hcx ▸ M.leastVertex_mem z.1.1
  have hpos := isPositioned_leastVertex hc isHeight_fpos w
  have hmem := mem_supp_genStage.1 z.2
  rw [hcx, hx] at hmem
  have hbd : q.dim (bot q c) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).1
  have htd : q.dim (top q c) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).2
  have hbp : q.proj (bot q c) = q.proj e := ((q.fibre c).fmin).2
  have htp : q.proj (top q c) = q.proj e := ((q.fibre c).fmax).2
  have heO : e ∈ O := by
    by_contra heO
    rcases hO.ends e hA heO with he | he
    · have h1 := (hpos _ hbp hbd).2.2.1 (by rw [← he])
      rw [sheetHeight_bot hc hcy, ← ht] at h1
      rcases hmem.1 with h2 | ⟨h2, -⟩
      · linarith
      · exact heO (he ▸ h2)
    · have h1 := (hpos _ htp htd).1 (by rw [← he])
      rw [sheetHeight_top hc hcy, ← ht] at h1
      rcases hmem.2 with h2 | ⟨h2, -⟩
      · linarith
      · exact heO (he ▸ h2)
  refine ⟨Prod.ext ?_ ?_, heO, hA⟩
  · change τ z.1.1 = M.ι c
    rw [M.label, hcx]
  · change (genStage q M O hc hO).height z.1.1 z.1.2 = q.fpos e + 1 - 2 * loN q O c
    have hn : (genStage q M O hc hO).ncut (τ z.1.1) =
        (q.fcard c + 1) / 2 - loN q O c - hiN q O c := by
      show M.lift (fun c ↦ (q.fcard c + 1) / 2 - loN q O c - hiN q O c) 0 (τ z.1.1) = _
      rw [M.lift_label, hcx]
    have hcut (j : ℕ) : (genStage q M O hc hO).cut (τ z.1.1) j z.1.1 =
        q.sheetHeight q.fh (q.elt c (2 * (j + loN q O c))) (OrdReal.map q.proj w) := by
      show M.lift (fun c ↦ q.sheetHeight q.fh (q.elt c (2 * (j + loN q O c))) (M.φ z.1.1)) 0
        (τ z.1.1) = _
      rw [M.lift_label, hcx, hx]
    have hlt : q.fpos e < q.fcard c := fpos_lt (p := q) e
    have hodd := fmax_fcard_odd hc c
    have hl := loN_le (q := q) (O := O) c
    have hh := hiN_le (q := q) (O := O) c
    have hl1 : loN q O c = 1 → 1 ≤ q.fpos e := fpos_pos_of_loN heO
    have hh1 : hiN q O c = 1 → q.fpos e + 2 ≤ q.fcard c := fpos_lt_of_hiN heO
    have hs (j : ℕ) (hj : j < (genStage q M O hc hO).ncut (τ z.1.1)) :
        q.proj (q.elt c (2 * (j + loN q O c))) = q.proj e ∧
          q.dim (q.elt c (2 * (j + loN q O c))) = 0 ∧
          q.fh (q.elt c (2 * (j + loN q O c))) = ((2 * (j + loN q O c) : ℕ) : ℝ) := by
      rw [hn] at hj
      exact ⟨proj_elt _ _, dim_elt_two_mul hc (by omega), by rw [fh, fpos_elt (by omega)]⟩
    have hfe : q.fh e = (q.fpos e : ℝ) := rfl
    refine (genStage q M O hc hO).height_eq_of_cuts (by rw [hn]; omega) (fun j hj hk ↦ ?_)
      (fun j hj hk ↦ ?_) (fun j hj hk ↦ ?_) (fun j hj hk ↦ ?_)
    all_goals obtain ⟨h1, h2, h3⟩ := hs j hj
    all_goals rw [hcut, ht]
    · exact (hpos _ h1 h2).1 (by rw [h3, hfe]; exact_mod_cast (by omega))
    · exact (hpos _ h1 h2).2.1 (by rw [h3, hfe]; exact_mod_cast (by omega))
    · exact (hpos _ h1 h2).2.2.1 (by rw [h3, hfe]; exact_mod_cast (by omega))
    · exact (hpos _ h1 h2).2.2.2 (by rw [h3, hfe]; exact_mod_cast (by omega))

omit [Fintype C] [DecidableEq C] [Fintype D] in
lemma genLabel_injOn : InjOn (genLabel q M O) (O ∩ q.proj ⁻¹' A) := by
  rintro e ⟨heO, heA⟩ e' ⟨heO', heA'⟩ h
  simp only [genLabel, Prod.mk.injEq] at h
  have hc : q.proj e = q.proj e' := M.injOn heA heA' h.1
  have h2 := h.2
  rw [← hc] at h2
  have hl := loN_le (q := q) (O := O) (q.proj e)
  have h1 : loN q O (q.proj e) = 1 → 1 ≤ q.fpos e := fpos_pos_of_loN heO
  have h1' : loN q O (q.proj e) = 1 → 1 ≤ q.fpos e' := fun h ↦ fpos_pos_of_loN heO' (hc ▸ h)
  exact eq_of_fpos_eq hc (by omega)

/-- The point of the restricted realization over a point of `|Δ D|` on an old cell over `A`. -/
lemma exists_genPt {w : OrdReal D} (hw : OrdReal.leastVertex w ∈ O ∩ q.proj ⁻¹' A) :
    ∃ z, genPt q M O hc hO z = w := by
  obtain ⟨heO, heA⟩ := hw
  set e := OrdReal.leastVertex w
  set c := q.proj e
  have hcy : OrdReal.leastVertex (OrdReal.map q.proj w) = c := OrdReal.leastVertex_map _ _
  obtain ⟨x, hx⟩ : OrdReal.map q.proj w ∈ range M.φ := by
    rw [M.range_eq]; change OrdReal.leastVertex _ ∈ A; rw [hcy]; exact heA
  have hcx : OrdReal.leastVertex (M.φ x) = c := by rw [hx, hcy]
  have hpos := isPositioned_leastVertex hc isHeight_fpos w
  have hI := height_mem_Icc (p := q) isHeight_fpos w
  have hbd : q.dim (bot q c) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).1
  have htd : q.dim (top q c) = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).2
  have hbp : q.proj (bot q c) = q.proj e := ((q.fibre c).fmin).2
  have htp : q.proj (top q c) = q.proj e := ((q.fibre c).fmax).2
  have hlt : q.fpos e < q.fcard c := fpos_lt (p := q) e
  have hmem : Bundle.height q.fh w ∈ (genStage q M O hc hO).supp x := by
    rw [mem_supp_genStage, hcx, hx]
    refine ⟨?_, ?_⟩
    · by_cases hb : bot q c ∈ O
      · rcases hI.1.lt_or_eq with h | h
        · exact .inl h
        · exact .inr ⟨hb, h.symm⟩
      · left
        have hne : e ≠ bot q c := fun h ↦ hb (h ▸ heO)
        have h0 : 0 < q.fpos e := by
          by_contra h0
          exact hne (eq_of_fpos_eq hbp.symm (by rw [fpos_bot]; omega))
        have := (hpos _ hbp hbd).2.1 (by
          change (q.fpos (bot q c) : ℝ) < q.fpos e
          rw [fpos_bot]; exact_mod_cast h0)
        rwa [sheetHeight_bot hc hcy] at this
    · by_cases ht : top q c ∈ O
      · rcases hI.2.lt_or_eq with h | h
        · exact .inl h
        · exact .inr ⟨ht, h⟩
      · left
        have hne : e ≠ top q c := fun h ↦ ht (h ▸ heO)
        have h0 : q.fpos e < q.fcard c - 1 := by
          by_contra h0
          exact hne (eq_of_fpos_eq htp.symm (by rw [fpos_top]; omega))
        have := (hpos _ htp htd).2.2.2 (by
          change (q.fpos e : ℝ) < q.fpos (top q c)
          rw [fpos_top]; exact_mod_cast h0)
        rwa [sheetHeight_top hc hcy] at this
  refine ⟨⟨(x, Bundle.height q.fh w), hmem⟩, ?_⟩
  have h : genEmb q M O hc hO ⟨(x, Bundle.height q.fh w), hmem⟩ =
      realPt q hc (CellModel.ordReal C) w := Subtype.ext (Prod.ext hx rfl)
  unfold genPt
  rw [h, ← realHomeo_symm_apply, Homeomorph.apply_symm_apply]

theorem range_genPt : range (genPt q M O hc hO) = cellsOf (O ∩ q.proj ⁻¹' A) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨-, h1, h2⟩ := genStage_tot z
    exact ⟨h1, h2⟩
  · exact exists_genPt

variable (q M O hc hO) in
/-- **The restricted realization is a partial cellular model of its total stratification**, by
the old elements over `A`. -/
def genCellModel : PCellModel (genStage q M O hc hO).tot D (O ∩ q.proj ⁻¹' A) where
  φ := genPt q M O hc hO
  isEmbedding := (realHomeo q hc (CellModel.ordReal C)).isEmbedding.comp isEmbedding_genEmb
  range_eq := range_genPt
  ι := genLabel q M O
  injOn := genLabel_injOn
  label z := (genStage_tot z).1

@[simp] lemma genCellModel_φ : (genCellModel q M O hc hO).φ = genPt q M O hc hO := rfl

@[simp] lemma genCellModel_ι : (genCellModel q M O hc hO).ι = genLabel q M O := rfl

end MeshFamily

end FCT.Mesh

/-! ### Completed stages: old elements -/

namespace FCT.Truss.Bundle

open OneTrussStr OneTrussStr.Cpl

universe w

variable {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)

lemma fibre_fLE_congr {x x' : B} (hx : x = x') {f g : E} (hf : p.proj f = x) (hg : p.proj g = x) :
    (p.fibre x).FLE ⟨f, hf⟩ ⟨g, hg⟩ ↔ (p.fibre x').FLE ⟨f, hf.trans hx⟩ ⟨g, hg.trans hx⟩ := by
  subst hx; rfl

lemma fibre_dim_congr {x x' : B} (hx : x = x') {f : E} (hf : p.proj f = x) :
    (p.fibre x).dim ⟨f, hf⟩ = (p.fibre x').dim ⟨f, hf.trans hx⟩ := by
  subst hx; rfl

/-- Old elements keep their dimension in the completed stage. -/
lemma stage_dim_stageIncl (f : E) : (p.stage r).dim (p.stageIncl r i hri f) = p.dim f :=
  fibre_dim_congr p (hri (p.proj f)) _

omit [PartialOrder B] in
lemma cpl_fLE_cplIncl {F : Type w} [PartialOrder F] (q : Bundle C F) {c : C} {a b : F}
    (ha : q.proj a = c) (hb : q.proj b = c) :
    (q.cpl.fibre c).FLE ⟨q.cplIncl a, ha⟩ ⟨q.cplIncl b, hb⟩ ↔ (q.fibre c).FLE ⟨a, ha⟩ ⟨b, hb⟩ := by
  have e1 := toCpl_cplIncl (p := q) a ha
  have e2 := toCpl_cplIncl (p := q) b hb
  change (q.fibre c).cpl.FLE (toCpl (q.cplIncl a) c ha) (toCpl (q.cplIncl b) c hb) ↔ _
  simp only [e1, e2, fLE_old_old]

/-- Old elements keep their frame order in the completed stage. -/
lemma stage_fLE_stageIncl {f g : E} (hfg : p.proj f = p.proj g) :
    ((p.stage r).fibre (i (p.proj f))).FLE ⟨p.stageIncl r i hri f, rfl⟩
        ⟨p.stageIncl r i hri g, by rw [stage_proj_stageIncl, hfg]⟩ ↔
      (p.fibre (p.proj f)).FLE ⟨f, rfl⟩ ⟨g, hfg.symm⟩ := by
  have hg : (p.pullback r).proj (⟨(i (p.proj g), g), hri _⟩ : p.PullTotal r) = i (p.proj f) := by
    change i (p.proj g) = _; rw [hfg]
  refine (cpl_fLE_cplIncl (p.pullback r) rfl hg).trans ?_
  exact fibre_fLE_congr p (hri (p.proj f)) (f := f) (g := g) (hri _).symm (by rw [hri, hfg])

end FCT.Truss.Bundle

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle OneTrussStr OneTrussStr.Cpl

universe w

variable {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] (p : Bundle B E)
  {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)

/-- **The old part of a completed stage**: over the old base, the new elements are the new frame
ends, and a fibre with a single element is old. -/
theorem isOldPart_stage :
    MeshFamily.IsOldPart (p.stage r) (range i) (range (p.stageIncl r i hri)) where
  ends := by
    rintro ⟨⟨c, w⟩, hw⟩ ⟨b, hb⟩ hz
    rcases w with _ | ⟨⟨c', f⟩, ha⟩ | _
    · left
      exact congrArg Subtype.val (eq_fmin (X := (p.stage r).fibre c)
        (a := ⟨⟨(c, .lft), hw⟩, rfl⟩) fun t ↦ (fLE_lft :
        ((p.pullback r).fibre c).cpl.FLE (lft hw) ((p.pullback r).cplFibreIso c t)))
    · exfalso
      change c' = c at hw
      change i b = c at hb
      subst hw hb
      have hf : p.proj f = b := ha.symm.trans (hri b)
      subst hf
      exact hz ⟨f, rfl⟩
    · right
      exact congrArg Subtype.val (eq_fmax (X := (p.stage r).fibre c)
        (a := ⟨⟨(c, .rgt), hw⟩, rfl⟩) fun t ↦ (fLE_rgt :
        ((p.pullback r).fibre c).cpl.FLE ((p.pullback r).cplFibreIso c t) (rgt hw)))
  single := by
    rintro _ ⟨b, rfl⟩ h
    obtain ⟨⟨g, hg⟩⟩ := (p.fibre b).nonempty
    subst hg
    have h1 := MeshFamily.bot_eq_top_iff.1 h
    have hlt := fpos_lt (p := p.stage r) (p.stageIncl r i hri g)
    rw [stage_proj_stageIncl] at hlt
    have he : MeshFamily.bot (p.stage r) (i (p.proj g)) = p.stageIncl r i hri g :=
      eq_of_fpos_eq (by rw [((((p.stage r).fibre _).fmin)).2, stage_proj_stageIncl])
        (by rw [MeshFamily.fpos_bot]; omega)
    exact ⟨g, he.symm⟩

end FCT.Mesh

/-! ### Entrance path truss bundles of general 1-mesh bundles -/

namespace FCT.Truss.OneTrussStr

universe u u'

/-- A 1-truss structure is the transport of another along an order isomorphism which identifies
frame orders and dimensions. -/
lemma eq_ofOrderIso {T : Type u} [PartialOrder T] {T' : Type u'} [PartialOrder T']
    (X' : OneTrussStr T') (X : OneTrussStr T) (e : T' ≃o T)
    (hf : ∀ a b, X'.FLE a b ↔ X.FLE (e a) (e b)) (hd : ∀ a, X'.dim a = X.dim (e a)) :
    X' = X.ofOrderIso e := by
  obtain ⟨fr, d, _, _, _, _⟩ := X'
  have h1 : fr = (X.ofOrderIso e).frame := LinearOrder.ext fun a b ↦ hf a b
  have h2 : d = (X.ofOrderIso e).dim := funext hd
  unfold ofOrderIso at h1 h2 ⊢
  subst h1 h2
  rfl

end FCT.Truss.OneTrussStr

namespace FCT.Mesh

open FCT.Truss

universe u v w

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)
  [Fact (IsEntrAntisymm σ)]

/-- A 1-mesh family has a **entrance path truss bundle** if formal entrance paths between the
fibres over every base arrow form a bordism.  Closed 1-mesh bundles do
(`MeshFamily.isEntrBundle_of_isClosedBundle`); the realizations of general truss bundles do
(`MeshFamily.isEntrBundle_of_iso`). -/
def IsEntrBundle : Prop :=
  ∀ ⦃x y : FPos σ⦄, x ≤ y → IsBordism (F.fibStr x) (F.fibStr y) (fun a b ↦ a.1 ≤ b.1)

variable {F} in
theorem isEntrBundle_of_isClosedBundle (hF : F.IsClosedBundle) : F.IsEntrBundle :=
  (F.entrBundle hF).arrow

/-- **The entrance path 1-truss bundle of a general 1-mesh bundle** (DD Constr 4.74): the
projection of entrance path posets, with fibres ordered by height. -/
def entrBundleGen (hF : F.IsEntrBundle) : Truss.Bundle (FPos σ) (FPos F.tot) where
  proj := F.fproj
  fibre := F.fibStr
  arrow := hF

@[simp] lemma entrBundleGen_proj (hF : F.IsEntrBundle) : (F.entrBundleGen hF).proj = F.fproj := rfl

@[simp] lemma entrBundleGen_fibre (hF : F.IsEntrBundle) : (F.entrBundleGen hF).fibre = F.fibStr := rfl

section Transport

variable {B' : Type w} [PartialOrder B'] {E' : Type w} [PartialOrder E'] (p : Truss.Bundle B' E')
  {α : FPos σ ≃o B'} {β : FPos F.tot ≃o E'}

/-- Identifications of the entrance path posets with a truss bundle, compatible with projections,
frame orders and dimensions. -/
structure EntrIso (α : FPos σ ≃o B') (β : FPos F.tot ≃o E') : Prop where
  proj_apply : ∀ t, p.proj (β t) = α (F.fproj t)
  frame_iff : ∀ {x : FPos σ} (s t : F.Fib x),
    (p.fibre (α x)).FLE ⟨β s.1, by rw [proj_apply, s.2]⟩ ⟨β t.1, by rw [proj_apply, t.2]⟩ ↔
      (F.fibStr x).FLE s t
  dim_eq : ∀ t, p.dim (β t) = (F.fibStr (F.fproj t)).dim ⟨t, rfl⟩

variable {F p}

/-- The fibre of the entrance path poset, identified with a fibre of the truss bundle. -/
def EntrIso.fibIso (h : F.EntrIso p α β) (x : FPos σ) :
    F.Fib x ≃o {e : E' // p.proj e = α x} where
  toFun s := ⟨β s.1, by rw [h.proj_apply, s.2]⟩
  invFun e := ⟨β.symm e.1, α.injective (by rw [← h.proj_apply, β.apply_symm_apply, e.2])⟩
  left_inv s := Subtype.ext (β.symm_apply_apply _)
  right_inv e := Subtype.ext (β.apply_symm_apply _)
  map_rel_iff' {s t} := β.le_iff_le

theorem EntrIso.fibStr_eq (h : F.EntrIso p α β) (x : FPos σ) :
    F.fibStr x = (p.fibre (α x)).ofOrderIso (h.fibIso x) := by
  refine OneTrussStr.eq_ofOrderIso _ _ _ (fun s t ↦ (h.frame_iff s t).symm) fun s ↦ ?_
  have hd := h.dim_eq s.1
  obtain ⟨s, rfl⟩ := s
  rw [hd.symm]
  exact Truss.Bundle.dim_mk (p := p) (h.fibIso _ ⟨s, rfl⟩)

/-- **Entrance path truss bundles transport along identifications with a truss bundle.** -/
theorem EntrIso.isEntrBundle (h : F.EntrIso p α β) : F.IsEntrBundle := by
  intro x y hxy
  rw [h.fibStr_eq x, h.fibStr_eq y]
  exact ((p.arrow (α.monotone hxy)).comap (h.fibIso x) (h.fibIso y)).congr fun a b ↦
    β.le_iff_le

/-- The identification of the entrance path bundle with the truss bundle. -/
def EntrIso.isoOver (h : F.EntrIso p α β) : (F.entrBundleGen h.isEntrBundle).IsoOver p α where
  toOrderIso := β
  proj_apply := h.proj_apply
  frame_iff := h.frame_iff
  dim_eq := h.dim_eq

end Transport

end MeshFamily

end FCT.Mesh

/-! ### The realization of a completed stage, restricted to the old stage -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-- The identification of a poset with the image of a section of a retraction. -/
def orderIsoRangeOfRetr {B C : Type*} [PartialOrder B] [PartialOrder C] (i : B →o C) (r : C →o B)
    (hri : ∀ x, r (i x) = x) : B ≃o range i where
  toFun b := ⟨i b, b, rfl⟩
  invFun a := r a
  left_inv := hri
  right_inv := by rintro ⟨_, b, rfl⟩; simp [hri]
  map_rel_iff' {a b} := ⟨fun h ↦ by simpa [hri] using r.monotone h, fun h ↦ i.monotone h⟩

@[simp] lemma orderIsoRangeOfRetr_symm_apply {B C : Type*} [PartialOrder B] [PartialOrder C]
    (i : B →o C) (r : C →o B) (hri : ∀ x, r (i x) = x) (a : range i) :
    (orderIsoRangeOfRetr i r hri).symm a = r a := rfl

/-- A partial cellular model by an equal set of cells. -/
def PCellModel.ofEq {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
    [PartialOrder P] {A A' : Set P} (M : PCellModel τ P A) (h : A = A') : PCellModel τ P A' where
  φ := M.φ
  isEmbedding := M.isEmbedding
  range_eq := h ▸ M.range_eq
  ι := M.ι
  injOn := h ▸ M.injOn
  label := M.label

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {B E C : Type w} [PartialOrder B] [PartialOrder E] [PartialOrder C] [Fintype C] [DecidableEq C]
  (p : Bundle B E) {r : C →o B} {i : B →o C} (hri : ∀ x, r (i x) = x)
  (M : PCellModel τ C (range i))

variable (r) in
/-- **The realization of a general stage** over a partial cellular model of the old base inside a
completed base: the realization of the completed stage, restricted to the old elements. -/
def stageMesh : MeshFamily τ :=
  MeshFamily.genStage (p.stage r) M (range (p.stageIncl r i hri))
    (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)

omit [Fintype C] [DecidableEq C] in
lemma range_stageIncl_subset :
    range (p.stageIncl r i hri) ⊆ (p.stage r).proj ⁻¹' range i := by
  rintro _ ⟨f, rfl⟩
  exact ⟨p.proj f, (stage_proj_stageIncl p hri f).symm⟩

variable [Fintype (p.pullback r).CplTot]

variable (r) in
/-- The partial cellular model of the total space of the realization of a general stage, by the
old elements of the completed stage. -/
def stageModel : PCellModel (stageMesh p r hri M).tot (p.pullback r).CplTot
    (range (p.stageIncl r i hri)) :=
  (MeshFamily.genCellModel (p.stage r) M (range (p.stageIncl r i hri))
    (fun c ↦ p.stage_fibre_isClosed c) (isOldPart_stage p hri)).ofEq
    (inter_eq_left.2 (range_stageIncl_subset p hri))

omit [Fintype C] [DecidableEq C] [Fintype (p.pullback r).CplTot] in
lemma stageIncl_stageRetr_of_mem {z : (p.pullback r).CplTot}
    (hz : z ∈ range (p.stageIncl r i hri)) :
    p.stageIncl r i hri (p.stageRetr r z) = z := by
  obtain ⟨f, rfl⟩ := hz; rfl

omit [Fintype C] [DecidableEq C] [Fintype (p.pullback r).CplTot] in
lemma stage_fpos_le_iff {f g : E} (hfg : p.proj f = p.proj g) :
    (p.stage r).fpos (p.stageIncl r i hri f) ≤ (p.stage r).fpos (p.stageIncl r i hri g) ↔
      p.fpos f ≤ p.fpos g :=
  (fpos_le_fpos_iff (s := ⟨p.stageIncl r i hri f, rfl⟩)
    (t := ⟨p.stageIncl r i hri g, by simp only [stage_proj_stageIncl, hfg]⟩)).trans
    ((stage_fLE_stageIncl p hri hfg).trans
      (fpos_le_fpos_iff (s := ⟨f, rfl⟩) (t := ⟨g, hfg.symm⟩)).symm)

variable [Fact (IsEntrAntisymm τ)]

/-- The entrance path poset of the base, identified with the old base. -/
def baseIso : FPos τ ≃o B := M.fposIso.trans (orderIsoRangeOfRetr i r hri).symm

variable (r) in
/-- The entrance path poset of the total space, identified with the old total poset. -/
def totIso : FPos (stageMesh p r hri M).tot ≃o E :=
  (stageModel p r hri M).fposIso.trans
    (orderIsoRangeOfRetr (p.stageIncl r i hri) (p.stageRetr r) (stageRetr_stageIncl p hri)).symm

omit [Fact (IsEntrAntisymm τ)] in
lemma stageModel_cell_fst (t : FPos (stageMesh p r hri M).tot) :
    M.ι ((p.stage r).proj ((stageModel p r hri M).cell t)) = t.1.1 :=
  congrArg Prod.fst ((stageModel p r hri M).ι_cell t)

omit [Fact (IsEntrAntisymm τ)] in
lemma stageModel_cell_snd (t : FPos (stageMesh p r hri M).tot) :
    (p.stage r).fpos ((stageModel p r hri M).cell t) + 1 -
        2 * MeshFamily.loN (p.stage r) (range (p.stageIncl r i hri))
          ((p.stage r).proj ((stageModel p r hri M).cell t)) = t.1.2 :=
  congrArg Prod.snd ((stageModel p r hri M).ι_cell t)

lemma stage_proj_cell (t : FPos (stageMesh p r hri M).tot) :
    (p.stage r).proj ((stageModel p r hri M).cell t) =
      M.cell ((stageMesh p r hri M).fproj t) :=
  (M.cell_eq (range_stageIncl_subset p hri ((stageModel p r hri M).cell t).2)
    (stageModel_cell_fst p hri M t)).symm

lemma totIso_apply (t : FPos (stageMesh p r hri M).tot) :
    totIso p r hri M t = p.stageRetr r ((stageModel p r hri M).cell t) := rfl

lemma stageIncl_totIso (t : FPos (stageMesh p r hri M).tot) :
    p.stageIncl r i hri (totIso p r hri M t) = (stageModel p r hri M).cell t :=
  stageIncl_stageRetr_of_mem p hri ((stageModel p r hri M).cell t).2

/-- **The entrance path bundle of the realization of a general stage is the stage** (DD Obs 4.121,
one stage). -/
theorem entrIso_stageMesh :
    (stageMesh p r hri M).EntrIso p (baseIso hri M) (totIso p r hri M) where
  proj_apply t := by
    rw [totIso_apply, proj_stageRetr, stage_proj_cell]; rfl
  frame_iff {x} s t := by
    rw [← fpos_le_fpos_iff]
    change p.fpos (totIso p r hri M s.1) ≤ p.fpos (totIso p r hri M t.1) ↔ s.1.1.2 ≤ t.1.1.2
    have hst : p.proj (totIso p r hri M s.1) = p.proj (totIso p r hri M t.1) := by
      rw [totIso_apply, totIso_apply, proj_stageRetr, proj_stageRetr, stage_proj_cell,
        stage_proj_cell, s.2, t.2]
    rw [← stage_fpos_le_iff p hri hst, stageIncl_totIso, stageIncl_totIso,
      ← stageModel_cell_snd p hri M s.1, ← stageModel_cell_snd p hri M t.1]
    have hc : (p.stage r).proj ((stageModel p r hri M).cell s.1) =
        (p.stage r).proj ((stageModel p r hri M).cell t.1) := by
      rw [stage_proj_cell, stage_proj_cell, s.2, t.2]
    rw [hc]
    have hl := MeshFamily.loN_le (q := p.stage r) (O := range (p.stageIncl r i hri))
      ((p.stage r).proj ((stageModel p r hri M).cell t.1))
    have h1 := MeshFamily.fpos_pos_of_loN (q := p.stage r) ((stageModel p r hri M).cell t.1).2
    have h2 := MeshFamily.fpos_pos_of_loN (q := p.stage r) ((stageModel p r hri M).cell s.1).2
    rw [hc] at h2
    omega
  dim_eq t := by
    have h := dim_eq_fpos_mod (p := p.stage r) ((stageModel p r hri M).cell t)
      (p.stage_fibre_isClosed _)
    have h' := stageModel_cell_snd p hri M t
    have hl := MeshFamily.loN_le (q := p.stage r) (O := range (p.stageIncl r i hri))
      ((p.stage r).proj ((stageModel p r hri M).cell t))
    have h1 := MeshFamily.fpos_pos_of_loN (q := p.stage r) ((stageModel p r hri M).cell t).2
    rw [← stage_dim_stageIncl p hri, stageIncl_totIso]
    change (p.stage r).dim ((stageModel p r hri M).cell t) = if t.1.2 % 2 = 0 then 1 else 0
    split_ifs with he <;> ext <;> simp only [Fin.val_one, Fin.val_zero] <;> omega

end FCT.Mesh

/-! ### General towers -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

namespace MeshTower

/-- Every stage of a mesh tower has an entrance path truss bundle (`MeshFamily.IsEntrBundle`). -/
def HasEntrBundles : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → MeshTower n σ → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, ⟨F, T⟩ => F.IsEntrBundle ∧ HasEntrBundles T

/-- Closed towers have entrance path truss bundles. -/
theorem hasEntrBundles_of_isClosedTower : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) →
    T.IsClosedTower → T.HasEntrBundles
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩ =>
    ⟨MeshFamily.isEntrBundle_of_isClosedBundle hF, hasEntrBundles_of_isClosedTower T hT⟩

end MeshTower

/-- **The entrance path truss** `ETrs` of a general `n`-mesh bundle whose stages have entrance path
truss bundles (DD Def 4.76): the tower of entrance path 1-truss bundles of its stages. -/
def ETrsGen : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → T.HasEntrBundles →
    Truss.Tower n (PartOrd.of (FPos σ))
  | 0, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩ =>
    ⟨PartOrd.of (FPos F.tot), F.entrBundleGen hF, ETrsGen T hT⟩

/-- On closed towers, `ETrsGen` is `ETrs`. -/
theorem eTrsGen_eq_eTrs : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.IsClosedTower) →
    ETrsGen T (MeshTower.hasEntrBundles_of_isClosedTower T hT) = ETrs T hT
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, σ, _, ⟨F, T⟩, ⟨hF, hT⟩ => by
    change (⟨PartOrd.of (FPos F.tot), F.entrBundleGen _, ETrsGen T _⟩ :
        Truss.Tower (n + 1) (PartOrd.of (FPos σ))) =
      ⟨PartOrd.of (FPos F.tot), F.entrBundle hF, ETrs T hT⟩
    rw [eTrsGen_eq_eTrs T hT]
    rfl

/-- **The classifying mesh of a general truss tower** (DD Def 4.115, over a base) over a space with
a partial cellular model of the base by the image of a section `i` of a retraction `r`: each stage
is the realization of the completed stage over the completed base, restricted to the old elements,
over the total space of the previous stage with its partial cellular model. -/
def CMshGenAux : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) → {C : Type w} →
    [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) → (r : C →o B) →
    (∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] → {S : Type v} → {τ : X → S} →
    PCellModel τ C (range i) → MeshTower n τ
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨stageMesh p r hri M, CMshGenAux t (p.stageIncl r i hri) (p.stageRetr r)
      (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

/-- Every stage of the realization of a general tower has an entrance path truss bundle. -/
theorem hasEntrBundles_CMshGenAux : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) → {C : Type w} →
    [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) → (r : C →o B) →
    (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] → {S : Type v} →
    {τ : X → S} → (M : PCellModel τ C (range i)) → [Fact (IsEntrAntisymm τ)] →
    (CMshGenAux T i r hri M).HasEntrBundles
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M, _ =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨(entrIso_stageMesh p hri M).isEntrBundle, hasEntrBundles_CMshGenAux t (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

/-- **`ETrs (CMsh T) ≅ T`** for general truss towers (DD Obs 4.121) over a partial cellular model
of the base: the entrance path truss of the realization is the tower, over the identification of the
entrance path poset of the base with the old base. -/
def etrsCMshGenAuxIso : {n : ℕ} → {B : PartOrd.{w}} → (T : Truss.Tower n B) → {C : Type w} →
    [PartialOrder C] → [Fintype C] → [DecidableEq C] → (i : B →o C) → (r : C →o B) →
    (hri : ∀ x, r (i x) = x) → {X : Type u} → [TopologicalSpace X] → {S : Type v} →
    {τ : X → S} → (M : PCellModel τ C (range i)) → [Fact (IsEntrAntisymm τ)] →
    Tower.Iso (ETrsGen (CMshGenAux T i r hri M) (hasEntrBundles_CMshGenAux T i r hri M)) T
      (baseIso hri M)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩, _, _, _, _, i, r, hri, _, _, _, _, M, _ =>
    letI := (p.stage r).fintypeTotal
    letI : DecidableEq (p.pullback r).CplTot := Classical.decEq _
    ⟨(entrIso_stageMesh p hri M).isoOver, etrsCMshGenAuxIso t (p.stageIncl r i hri)
      (p.stageRetr r) (stageRetr_stageIncl p hri) (stageModel p r hri M)⟩

end FCT.Mesh

/-! ### Over the realization of the base, and over the point -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-- A cellular model is a partial cellular model by all cells. -/
def CellModel.toPCell {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} {P : Type w}
    [PartialOrder P] (M : CellModel τ P) : PCellModel τ P (range (OrderHom.id : P →o P)) where
  φ := M.φ
  isEmbedding := M.φ.isEmbedding
  range_eq := by
    rw [M.φ.range_coe, show range (OrderHom.id : P →o P) = univ from range_id, cellsOf_univ]
  ι := M.ι
  injOn := M.injective.injOn
  label := M.label

/-- **The classifying mesh bundle of a general truss tower** over a finite poset `B`, over `|Δ B|`
stratified by dual cells (Def 4.115 over a base poset; our extension). -/
def CMshGenOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B] (T : Truss.Tower n B) :
    MeshTower n (OrdReal.leastVertex : OrdReal B → B) :=
  CMshGenAux T OrderHom.id OrderHom.id (fun _ ↦ rfl) (CellModel.ordReal B).toPCell

theorem hasEntrBundles_CMshGenOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) : (CMshGenOver T).HasEntrBundles :=
  hasEntrBundles_CMshGenAux T _ _ _ _

/-- **`ETrs (CMsh T) ≅ T`** for general truss towers over a finite poset, realized over `|Δ B|`
(Obs 4.121 over a base poset; our extension). -/
def etrsCMshGenOverIso {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) :
    Tower.Iso (ETrsGen (CMshGenOver T) (hasEntrBundles_CMshGenOver T)) T
      (baseIso (r := OrderHom.id) (fun _ ↦ rfl) (CellModel.ordReal B).toPCell) :=
  etrsCMshGenAuxIso T _ _ _ _

/-- **The classifying mesh `CMsh`** of a general `n`-truss (DD Def 4.115): an `n`-mesh with
simplexwise linear heights, open where the truss is open. -/
def CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) : NMesh n :=
  CMshGenAux (B := PartOrd.of PUnit.{1}) T OrderHom.id OrderHom.id (fun _ ↦ rfl)
    pointModel.{0, 0, 0}.toPCell

theorem hasEntrBundles_CMshGen {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) :
    (CMshGen T).HasEntrBundles :=
  hasEntrBundles_CMshGenAux (B := PartOrd.of PUnit.{1}) T _ _ _ _

/-- **`ETrs (CMsh T) ≅ T`** for general `n`-trusses (DD Obs 4.121). -/
def etrsCMshGenIso {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) :
    Tower.Iso (ETrsGen (CMshGen T) (hasEntrBundles_CMshGen T)) T
      (baseIso (B := PartOrd.of PUnit.{1}) (r := OrderHom.id) (fun _ ↦ rfl)
        pointModel.{0, 0, 0}.toPCell) :=
  etrsCMshGenAuxIso (B := PartOrd.of PUnit.{1}) T _ _ _ _

end FCT.Mesh

/-! ### Checks -/

namespace FCT.Mesh.Tests

open FCT.Truss FCT.Truss.Bundle FCT.Truss.LSTower

/-- A lone regular element, as a tower over the point. -/
def openOne : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 1 1))
    (pointBundle (Coord.str 1 1))

lemma dim_openOne (f : Coord 1 1) : (pointBundle (Coord.str 1 1)).dim f = 1 := by
  obtain ⟨i⟩ := f
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- **A lone regular element realizes to an open interval.** -/
theorem supp_CMshGen_openOne :
    ∃ h : ℝ, 0 < h ∧ (CMshGen openOne).1.supp PUnit.unit = Ioo 0 h := by
  set p := pointBundle (Coord.str 1 1)
  set q := p.stage (OrderHom.id : PUnit.{1} →o PUnit.{1})
  set O := range (p.stageIncl OrderHom.id OrderHom.id fun _ ↦ rfl)
  have hc : ∀ c, (q.fibre c).IsClosed := fun c ↦ p.stage_fibre_isClosed c
  have hO := isOldPart_stage p (i := OrderHom.id) (r := OrderHom.id) fun _ ↦ rfl
  have hnew (c : PUnit.{1}) (e : (p.pullback OrderHom.id).CplTot) (he : q.dim e = 0) : e ∉ O := by
    rintro ⟨f, rfl⟩
    rw [stage_dim_stageIncl, dim_openOne] at he
    exact absurd he (by decide)
  have hb (c : PUnit.{1}) : MeshFamily.bot q c ∉ O := hnew c _ (by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).1)
  have ht (c : PUnit.{1}) : MeshFamily.top q c ∉ O := hnew c _ (by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc c)).2)
  have h3 (c : PUnit.{1}) : 3 ≤ q.fcard c :=
    MeshFamily.three_le_fcard hc hO ⟨c, rfl⟩ (.inl (by
      unfold MeshFamily.loN; split_ifs with h; exacts [absurd h (hb c), rfl]))
  refine ⟨q.topHeight q.fh (pointModel.{0, 0, 0}.toPCell.φ PUnit.unit), ?_, ?_⟩
  · rw [ordReal_punit_eq (pointModel.{0, 0, 0}.toPCell.φ PUnit.unit)]
    unfold Bundle.topHeight
    rw [AbstractSimplicialComplex.support_vertex, Finset.sum_singleton]
    simp only [coords, AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same, one_mul,
      Bundle.fh, Bundle.fpos_fmax]
    have := h3 PUnit.unit
    exact_mod_cast (by omega : 0 < q.fcard PUnit.unit - 1)
  · ext t
    refine (MeshFamily.mem_supp_genStage (q := q) (M := pointModel.{0, 0, 0}.toPCell) (O := O)
      (hc := hc) (hO := hO)).trans ?_
    simp only [hb, ht, false_and, or_false, mem_Ioo]

/-- `ETrs (CMsh T) ≅ T` for the lone regular element. -/
example : Tower.Iso (ETrsGen (CMshGen openOne) (hasEntrBundles_CMshGen _)) openOne
    (baseIso (B := PartOrd.of PUnit.{1}) (r := OrderHom.id) (fun _ ↦ rfl)
      pointModel.{0, 0, 0}.toPCell) :=
  etrsCMshGenIso _

end FCT.Mesh.Tests
