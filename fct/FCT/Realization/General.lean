module

public import FCT.Realization.CMsh

/-!
# Mesh realizations of general truss towers

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Constr 4.2.52 (mesh realizations
of general `n`-trusses), Constr 4.2.71 (realization of general truss bundles), Obs 4.2.62 (mesh
realization is right inverse to the fundamental truss); `docs/ReferenceResults.md` rows DD6 and
DD8.

A general truss bundle is realized by adding its missing ends fibrewise, realizing the closed
completion, and restricting to the original strata.  The restriction is modelled by a **partial
cellular model**: a stratified space embedded in `|Δ P|` onto the cells of a set `A ⊆ P`, strata
going to dual cells (`FCT.Mesh.PCellModel`).

* **`PCellModel.closureMeets_iff`**, **`PCellModel.entr_iff`**, **`PCellModel.fposIso`**: the
  fundamental poset of a partial cellular model by `(P, A)` is `A` with the order of `P`.
* **`MeshFamily.genStage`**: over a space with a partial cellular model by `(C, A)`, the
  realization of a closed 1-truss bundle `q : D → C` restricted to a set `O` of old elements,
  whose only new elements are fibre ends: the cuts are the sheet heights of the old singular
  elements, and an end is open where its frame end is new.  Its total space has a partial cellular
  model by `(D, O ∩ q⁻¹ A)` (**`MeshFamily.genCellModel`**).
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
  have : AbstractSimplicialComplex.vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) a ∈ range M.φ := by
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
/-- **The fundamental order of a partial cellular stratification is antisymmetric.** -/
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

/-- **The fundamental poset of a partial cellular stratification is its set of cells.** -/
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
with a partial cellular model of the base (DD Constr 4.2.52, 4.2.71): the cuts over the cell of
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
    have hn : (genStage q M O hc hO).ncut (τ z.1.1) = (q.fcard c + 1) / 2 - loN q O c - hiN q O c := by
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
    refine (genStage q M O hc hO).height_eq_of_cuts (by rw [hn]; omega) (fun j hj hk ↦ ?_) (fun j hj hk ↦ ?_)
      (fun j hj hk ↦ ?_) (fun j hj hk ↦ ?_)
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
      exact congrArg Subtype.val (eq_fmin (X := (p.stage r).fibre c) (a := ⟨⟨(c, .lft), hw⟩, rfl⟩) fun t ↦ (fLE_lft :
        ((p.pullback r).fibre c).cpl.FLE (lft hw) ((p.pullback r).cplFibreIso c t)))
    · exfalso
      change c' = c at hw
      change i b = c at hb
      subst hw hb
      have hf : p.proj f = b := ha.symm.trans (hri b)
      subst hf
      exact hz ⟨f, rfl⟩
    · right
      exact congrArg Subtype.val (eq_fmax (X := (p.stage r).fibre c) (a := ⟨⟨(c, .rgt), hw⟩, rfl⟩) fun t ↦ (fLE_rgt :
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
