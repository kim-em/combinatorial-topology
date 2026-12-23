module

public import FCT.Realization.Cellular
public import FCT.Geometry.ClosedCells
public import FCT.Geometry.ClosedLift
public import FCT.Realization.TowerIso
public import FCT.Truss.StratifiedTruss

/-!
# Classifying meshes of closed truss towers

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): Constr 4.103 (classifying
1-mesh bundles of closed 1-truss bundles), Def 4.105 (classifying meshes of closed `n`-trusses),
Obs 4.108 (entrance path trusses of classifying meshes);
`docs/ReferenceResults.md` rows DD6 and DD8.

A closed 1-truss bundle `p : E → B` over a finite poset is realized over `|Δ B|` with
**simplexwise linear heights**: an element `e` gets the height `fpos e`, its frame position in its
fibre, and a point of `|Δ E|` the weighted sum of the heights of its support.  The realization is
the 1-mesh family over `|Δ B|`, stratified by dual cells, whose cuts over the dual cell of `b` are
the sheet heights of the singular elements over `b` (`FCT.Truss.Bundle.sheetHeight`): the
weighted heights of the sheet through them.  It is closed, with lower bound `0` and upper bound
the sheet height of the frame-last elements.

* **`MeshFamily.realStage`**: the realization of `p` over any space `X` with a cellular model by
  `B` (`FCT.Mesh.CellModel`), and **`MeshFamily.isClosedBundle_realStage`**: it is a closed 1-mesh
  bundle.  Constructibility is the unique singular lift of the truss bundle, read through the
  model.
* **`MeshFamily.realStage_cellModel`**: the total space is a cellular model by `E`.  The map
  `|Δ E| → X × ℝ` by base point and height is a homeomorphism onto the total space
  (`FCT.Truss.Bundle.eq_of_map_eq_of_height_eq`, `exists_height_eq`), and a point lies in the
  sheet of height `fpos e + 1` over the base stratum of `proj e` exactly when its least vertex is
  `e` (`FCT.Truss.Bundle.isPositioned_leastVertex`).
* **`FCT.Mesh.CMsh`**: the classifying mesh of a closed `n`-truss tower over the point, built stage
  by stage over the previous total space, and **`FCT.Mesh.isClosedTower_CMsh`**.
-/

@[expose] public section

noncomputable section

open Set Topology FCT.Geometry

/-! ### Frame positions -/

namespace FCT.Truss.Bundle

universe w

variable {B E : Type w} [PartialOrder B] [PartialOrder E] (p : Bundle B E)

/-- The **frame position** of an element in its fibre. -/
def fpos (e : E) : ℕ := ((p.fibre (p.proj e)).pos ((p.fibre (p.proj e)).toFr ⟨e, rfl⟩)).val

/-- The number of elements of the fibre over `b`. -/
def fcard (b : B) : ℕ := (p.fibre b).card

/-- The element at frame position `r` over `b` (the last one if `r` is too large). -/
def elt (b : B) (r : ℕ) : E :=
  ((p.fibre b).toFr.symm ((p.fibre b).pos.symm ⟨min r ((p.fibre b).card - 1), by
    have := (p.fibre b).card_pos; omega⟩)).1

variable {p}

lemma fpos_eq {e : E} {b : B} (h : p.proj e = b) :
    p.fpos e = ((p.fibre b).pos ((p.fibre b).toFr ⟨e, h⟩)).val := by
  subst h; rfl

lemma fpos_lt (e : E) : p.fpos e < p.fcard (p.proj e) := (Fin.is_lt _)

lemma fcard_pos (b : B) : 0 < p.fcard b := (p.fibre b).card_pos

lemma proj_elt (b : B) (r : ℕ) : p.proj (p.elt b r) = b := ((p.fibre b).toFr.symm _).2

lemma fpos_elt {b : B} {r : ℕ} (hr : r < p.fcard b) : p.fpos (p.elt b r) = r := by
  rw [fpos_eq (proj_elt b r)]
  have : (p.fibre b).toFr (⟨p.elt b r, proj_elt b r⟩ : {e : E // p.proj e = b}) =
      (p.fibre b).pos.symm ⟨min r ((p.fibre b).card - 1), by
        have := (p.fibre b).card_pos; omega⟩ := rfl
  rw [this, OrderIso.apply_symm_apply]
  simp only
  unfold fcard at hr
  omega

lemma elt_fpos (e : E) : p.elt (p.proj e) (p.fpos e) = e := by
  have h1 : min (p.fpos e) ((p.fibre (p.proj e)).card - 1) = p.fpos e := by
    have := fpos_lt (p := p) e; unfold fcard at this; omega
  unfold elt
  simp only [h1]
  change ((p.fibre (p.proj e)).toFr.symm ((p.fibre (p.proj e)).pos.symm
    ((p.fibre (p.proj e)).pos ((p.fibre (p.proj e)).toFr ⟨e, rfl⟩)))).1 = e
  rw [OrderIso.symm_apply_apply]
  rfl

lemma eq_of_fpos_eq {e e' : E} (hp : p.proj e = p.proj e') (h : p.fpos e = p.fpos e') : e = e' := by
  rw [← elt_fpos (p := p) e, ← elt_fpos (p := p) e', hp, h]

lemma fpos_lt_fpos_iff {b : B} {s t : {e : E // p.proj e = b}} :
    p.fpos s.1 < p.fpos t.1 ↔ (p.fibre b).FLT s t := by
  rw [fpos_eq s.2, fpos_eq t.2, Fin.val_fin_lt]
  exact (p.fibre b).pos.lt_iff_lt

lemma fpos_le_fpos_iff {b : B} {s t : {e : E // p.proj e = b}} :
    p.fpos s.1 ≤ p.fpos t.1 ↔ (p.fibre b).FLE s t := by
  rw [fpos_eq s.2, fpos_eq t.2, Fin.val_fin_le]
  exact (p.fibre b).pos.le_iff_le

lemma fpos_fmin (b : B) : p.fpos ((p.fibre b).fmin).1 = 0 := by
  have h := fpos_le_fpos_iff.2 ((p.fibre b).fmin_fLE ⟨p.elt b 0, proj_elt b 0⟩)
  rw [fpos_elt (fcard_pos b)] at h
  omega

lemma fpos_fmax (b : B) : p.fpos ((p.fibre b).fmax).1 = p.fcard b - 1 := by
  have hlt := fpos_lt (p := p) ((p.fibre b).fmax).1
  rw [((p.fibre b).fmax).2] at hlt
  have hle : p.fcard b - 1 ≤ p.fpos ((p.fibre b).fmax).1 := by
    have h := fpos_le_fpos_iff.2 ((p.fibre b).fLE_fmax ⟨p.elt b (p.fcard b - 1), proj_elt b _⟩)
    rwa [fpos_elt (by have := fcard_pos (p := p) b; omega)] at h
  omega

/-- The frame-position heights. -/
def fh (p : Bundle B E) (e : E) : ℝ := p.fpos e

/-- **Frame positions are heights.** -/
theorem isHeight_fpos : IsHeight p p.fh :=
  ⟨fun _ _ _ h ↦ by unfold fh; exact_mod_cast fpos_lt_fpos_iff.2 h, fun b ↦ by simp [fh, fpos_fmin]⟩

/-- In a closed fibre, dimensions alternate from a singular start. -/
lemma dim_eq_fpos_mod (e : E) (hc : (p.fibre (p.proj e)).IsClosed) :
    (p.dim e).val = p.fpos e % 2 := by
  set X := p.fibre (p.proj e)
  have h0 : X.initDim = 0 := by
    have hm : X.toFr.symm (X.pos.symm ⟨0, X.card_pos⟩) = X.fmin := by
      apply X.toFr.injective
      apply X.pos.injective
      rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
      ext
      have := fpos_fmin (p := p) (p.proj e)
      rw [fpos_eq X.fmin.2] at this
      exact this.symm
    unfold OneTrussStr.initDim
    rw [hm]
    exact ((OneTrussStr.isClosed_iff X).1 hc).1
  have h := X.dim_pos_symm (X.pos (X.toFr ⟨e, rfl⟩))
  rw [OrderIso.symm_apply_apply, Equiv.symm_apply_apply, h0] at h
  rw [Bundle.dim, ← fpos_eq rfl] at *
  simpa using h

lemma fmax_fcard_odd (hc : ∀ y, (p.fibre y).IsClosed) (b : B) : p.fcard b % 2 = 1 := by
  have h := dim_eq_fpos_mod (p := p) ((p.fibre b).fmax).1 (by rw [((p.fibre b).fmax).2]; exact hc b)
  have h0 : p.dim ((p.fibre b).fmax).1 = 0 := by
    have := ((OneTrussStr.isClosed_iff _).1 (hc b)).2
    rw [← dim_mk] at this
    exact this
  rw [h0, fpos_fmax] at h
  have := fcard_pos (p := p) b
  simp at h
  omega

lemma two_mul_lt_fcard (hc : ∀ y, (p.fibre y).IsClosed) {b : B} {i : ℕ}
    (hi : i < (p.fcard b + 1) / 2) : 2 * i < p.fcard b := by
  have := fmax_fcard_odd hc b; omega

lemma dim_elt_two_mul (hc : ∀ y, (p.fibre y).IsClosed) {b : B} {i : ℕ}
    (hi : i < (p.fcard b + 1) / 2) : p.dim (p.elt b (2 * i)) = 0 := by
  have h := dim_eq_fpos_mod (p := p) (p.elt b (2 * i)) (by rw [proj_elt]; exact hc b)
  rw [fpos_elt (two_mul_lt_fcard hc hi)] at h
  ext; simp only [Fin.val_zero]; omega

lemma elt_zero_eq_fmin (b : B) : p.elt b 0 = ((p.fibre b).fmin).1 :=
  eq_of_fpos_eq (by rw [proj_elt, ((p.fibre b).fmin).2])
    (by rw [fpos_elt (fcard_pos b), fpos_fmin])

lemma elt_last_eq_fmax (b : B) : p.elt b (p.fcard b - 1) = ((p.fibre b).fmax).1 :=
  eq_of_fpos_eq (by rw [proj_elt, ((p.fibre b).fmax).2])
    (by rw [fpos_elt (by have := fcard_pos (p := p) b; omega), fpos_fmax])

lemma sheetHeight_fmin [DecidableEq B] (hc : ∀ y, (p.fibre y).IsClosed) {b : B} {y : OrdReal B}
    (hy : ∀ c ∈ y.val.support, b ≤ c) : p.sheetHeight p.fh ((p.fibre b).fmin).1 y = 0 := by
  refine Finset.sum_eq_zero fun c hc' ↦ ?_
  have hd : p.dim ((p.fibre b).fmin).1 = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc b)).1
  have := eq_up hc hd (fmin_le_fmin hc (hy c hc'))
  rw [((p.fibre c).fmin).2] at this
  rw [← this, fh, fpos_fmin]
  simp

lemma sheetHeight_fmax [DecidableEq B] (hc : ∀ y, (p.fibre y).IsClosed) {b : B} {y : OrdReal B}
    (hy : ∀ c ∈ y.val.support, b ≤ c) :
    p.sheetHeight p.fh ((p.fibre b).fmax).1 y = p.topHeight p.fh y := by
  refine Finset.sum_congr rfl fun c hc' ↦ ?_
  have hd : p.dim ((p.fibre b).fmax).1 = 0 := by
    rw [dim_mk]; exact ((OneTrussStr.isClosed_iff _).1 (hc b)).2
  have hb : p.proj ((p.fibre b).fmax).1 ≤ c := by rw [((p.fibre b).fmax).2]; exact hy c hc'
  obtain ⟨h1, h2⟩ := up_spec hc hd hb
  have := eq_fmax_of_fmax_le hc h2
  rw [h1] at this
  rw [this]

end FCT.Truss.Bundle

/-! ### The realization of one closed stage -/

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

namespace CellModel

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S} {P : Type w}
  [PartialOrder P] (M : CellModel τ P)

open Classical in
/-- A function of cells, read on labels (`d` off the labels of cells). -/
def lift {α : Type*} (f : P → α) (d : α) (s : S) : α :=
  if h : ∃ b, M.ι b = s then f h.choose else d

lemma lift_ι {α : Type*} (f : P → α) (d : α) (b : P) : M.lift f d (M.ι b) = f b := by
  have h : ∃ b', M.ι b' = M.ι b := ⟨b, rfl⟩
  rw [lift, dite_eq_left_of_eq_true (eq_true h), M.injective h.choose_spec]

lemma lift_label {α : Type*} (f : P → α) (d : α) (x : X) :
    M.lift f d (τ x) = f (OrdReal.leastVertex (M.φ x)) := by
  rw [M.label, lift_ι]

end CellModel

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {B E : Type w} [PartialOrder B] [PartialOrder E] [Fintype B] [DecidableEq B]
  (p : Bundle B E) (hc : ∀ y, (p.fibre y).IsClosed) (M : CellModel τ B)

/-- **The realization of a closed 1-truss bundle** over a space with a cellular model of its base
(DD Constr 4.103, with simplexwise linear heights): over the dual cell of `b` the cuts are the
sheet heights of the singular elements over `b`, between `0` and the top height. -/
def realStage : MeshFamily τ where
  lo _ := 0
  hi x := p.topHeight p.fh (M.φ x)
  loClosed _ := True
  hiClosed _ := True
  ncut := M.lift (fun b ↦ (p.fcard b + 1) / 2) 0
  cut s i x := M.lift (fun b ↦ p.sheetHeight p.fh (p.elt b (2 * i)) (M.φ x)) 0 s
  lo_le_hi x := Finset.sum_nonneg fun _ hb ↦
    mul_nonneg (coords_pos hb).le (isHeight_fpos.nonneg _)
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt x {i j} hij hj := by
    rw [M.lift_label] at hj ⊢
    rw [M.lift_label]
    set b := OrdReal.leastVertex (M.φ x)
    exact sheetHeight_lt_sheetHeight hc isHeight_fpos (by rw [proj_elt, proj_elt])
      (dim_elt_two_mul hc (hij.trans hj)) (dim_elt_two_mul hc hj) (by rw [proj_elt])
      (by unfold fh; rw [fpos_elt (two_mul_lt_fcard hc (hij.trans hj)),
        fpos_elt (two_mul_lt_fcard hc hj)]; exact_mod_cast (by omega : 2 * i < 2 * j))
  cut_mem x {i} hi := by
    rw [M.lift_label] at hi ⊢
    have hy : ∀ c ∈ (M.φ x).val.support, p.proj (p.elt (OrdReal.leastVertex (M.φ x)) (2 * i)) ≤ c :=
      fun c hc' ↦ by rw [proj_elt]; exact OrdReal.leastVertex_le _ hc'
    refine ⟨(sheetHeight_nonneg isHeight_fpos _ _).lt_or_eq.imp id fun h ↦ ⟨trivial, h.symm⟩,
      (sheetHeight_le_topHeight hc isHeight_fpos (dim_elt_two_mul hc hi) hy).lt_or_eq.imp id
        fun h ↦ ⟨trivial, h⟩⟩
  lo_cut x _ := by
    rw [M.lift_label, M.lift_label]
    refine ⟨by have := fcard_pos (p := p) (OrdReal.leastVertex (M.φ x)); omega, ?_⟩
    rw [Nat.mul_zero, elt_zero_eq_fmin]
    exact sheetHeight_fmin hc fun c hc' ↦ OrdReal.leastVertex_le _ hc'
  hi_cut x _ := by
    rw [M.lift_label, M.lift_label]
    set b := OrdReal.leastVertex (M.φ x)
    refine ⟨by have := fcard_pos (p := p) b; omega, ?_⟩
    have := fmax_fcard_odd hc b
    rw [show 2 * ((p.fcard b + 1) / 2 - 1) = p.fcard b - 1 by omega, elt_last_eq_fmax]
    exact sheetHeight_fmax hc fun c hc' ↦ OrdReal.leastVertex_le _ hc'
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := by
    refine Continuous.continuousOn ?_
    simp_rw [topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.φ.continuous).mul
        continuous_const
  continuousOn_cut s i _ := by
    refine Continuous.continuousOn ?_
    unfold CellModel.lift
    split_ifs
    · exact (continuous_sheetHeight _).comp M.φ.continuous
    · exact continuous_const

variable {p hc M}

lemma mem_supp_realStage {x : X} {t : ℝ} :
    t ∈ (realStage p hc M).supp x ↔ 0 ≤ t ∧ t ≤ p.topHeight p.fh (M.φ x) := by
  simp only [supp, realStage, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt ge_of_eq, h₂.elim le_of_lt le_of_eq⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp id Eq.symm, h₂.lt_or_eq⟩

lemma realStage_lift_ncut (b : B) :
    (realStage p hc M).ncut (M.ι b) = (p.fcard b + 1) / 2 := by
  unfold realStage; exact M.lift_ι (fun b ↦ (p.fcard b + 1) / 2) 0 b

lemma realStage_ncut (x : X) :
    (realStage p hc M).ncut (τ x) = (p.fcard (OrdReal.leastVertex (M.φ x)) + 1) / 2 := by
  unfold realStage; exact M.lift_label (fun b ↦ (p.fcard b + 1) / 2) 0 x

lemma realStage_cut (x : X) (i : ℕ) :
    (realStage p hc M).cut (τ x) i x =
      p.sheetHeight p.fh (p.elt (OrdReal.leastVertex (M.φ x)) (2 * i)) (M.φ x) := by
  unfold realStage; exact M.lift_label (fun b ↦ p.sheetHeight p.fh (p.elt b (2 * i)) (M.φ x)) _ x

variable [Fintype E]

variable (p hc M) in
/-- The point of the realization with a given point of `|Δ E|`: its base point and height. -/
def realPt (w : OrdReal E) : (realStage p hc M).total :=
  ⟨(M.φ.symm (OrdReal.map p.proj w), Bundle.height p.fh w), by
    change _ ∈ (realStage p hc M).supp _
    rw [mem_supp_realStage, Homeomorph.apply_symm_apply]
    exact height_mem_Icc isHeight_fpos w⟩

lemma continuous_realPt : Continuous (realPt p hc M) := by
  refine Continuous.subtype_mk ((M.φ.symm.continuous.comp (OrdReal.map p.proj).continuous).prodMk
    ?_) _
  exact (continuous_finsetSum _ fun e _ ↦
    ((continuous_apply e).comp OrdReal.continuous_coords).mul continuous_const).congr
      fun w ↦ (height_eq_sum_univ (h := p.fh) w).symm

omit [Fintype E] in
lemma realPt_injective : Function.Injective (realPt p hc M) := by
  intro w w' h
  have h' := congrArg Subtype.val h
  simp only [realPt, Prod.mk.injEq, M.φ.symm.injective.eq_iff] at h'
  exact eq_of_map_eq_of_height_eq isHeight_fpos h'.1 h'.2

omit [Fintype E] in
lemma realPt_surjective : Function.Surjective (realPt p hc M) := by
  rintro ⟨⟨x, t⟩, hz⟩
  have hz' : t ∈ (realStage p hc M).supp x := hz
  rw [mem_supp_realStage] at hz'
  obtain ⟨w, hw, hwt⟩ := exists_height_eq hc isHeight_fpos (M.φ x) hz'.1 hz'.2
  exact ⟨w, Subtype.ext (Prod.ext (by simp [realPt, hw]) hwt)⟩

variable (p hc M) in
/-- **The realization is homeomorphic to `|Δ E|`**, by base point and height. -/
def realHomeo : (realStage p hc M).total ≃ₜ OrdReal E :=
  haveI : T2Space X := M.φ.isEmbedding.t2Space
  (continuous_realPt (p := p) (hc := hc) (M := M)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨realPt_injective, realPt_surjective⟩) |>.symm

lemma realHomeo_symm_apply (w : OrdReal E) : (realHomeo p hc M).symm w = realPt p hc M w := rfl

omit [Fintype E] in
lemma leastVertex_realPt (w : OrdReal E) :
    OrdReal.leastVertex (M.φ (realPt p hc M w).1.1) = p.proj (OrdReal.leastVertex w) := by
  simp only [realPt, Homeomorph.apply_symm_apply, OrdReal.leastVertex_map]

omit [Fintype E] in
/-- **The sheet of a point of the realization is read off its least vertex**: it has height
`fpos e + 1` over the base point, for `e` the least vertex of the point of `|Δ E|`. -/
theorem height_realPt (w : OrdReal E) :
    (realStage p hc M).height (realPt p hc M w).1.1 (realPt p hc M w).1.2 =
      p.fpos (OrdReal.leastVertex w) + 1 := by
  set F := realStage p hc M
  set x := (realPt p hc M w).1.1
  set t := (realPt p hc M w).1.2
  set g := OrdReal.leastVertex w
  set b := p.proj g
  change F.height x t = p.fpos g + 1
  have hb : OrdReal.leastVertex (M.φ x) = b := leastVertex_realPt w
  have hy : M.φ x = OrdReal.map p.proj w := by simp [x, realPt]
  have hpos := isPositioned_leastVertex hc isHeight_fpos w
  have ht : t = Bundle.height p.fh w := rfl
  rw [← ht] at hpos
  have hn : F.ncut (τ x) = (p.fcard b + 1) / 2 := by rw [realStage_ncut, hb]
  have hcut (i : ℕ) :
      F.cut (τ x) i x = p.sheetHeight p.fh (p.elt b (2 * i)) (OrdReal.map p.proj w) := by
    rw [realStage_cut, hb, hy]
  have hlt : p.fpos g < p.fcard b := fpos_lt g
  have hodd := fmax_fcard_odd hc b
  have hs (i : ℕ) (hi : i < F.ncut (τ x)) :
      p.proj (p.elt b (2 * i)) = p.proj g ∧ p.dim (p.elt b (2 * i)) = 0 ∧
        p.fh (p.elt b (2 * i)) = (2 * i : ℕ) := by
    rw [hn] at hi
    exact ⟨proj_elt _ _, dim_elt_two_mul hc hi, by rw [fh, fpos_elt (two_mul_lt_fcard hc hi)]⟩
  have hg : p.fh g = (p.fpos g : ℕ) := rfl
  rcases Nat.even_or_odd' (p.fpos g) with ⟨i, hi | hi⟩
  · have hin : i < F.ncut (τ x) := by rw [hn]; omega
    obtain ⟨h1, h2, h3⟩ := hs i hin
    have hle := (hpos _ h1 h2).1 (by rw [h3, hg, hi])
    have hge := (hpos _ h1 h2).2.2.1 (by rw [h3, hg, hi])
    rw [← hcut] at hle hge
    have := (F.cut_le_iff_height hin).1 hle
    have := (F.le_cut_iff_height hin).1 hge
    omega
  · have hin : i < F.ncut (τ x) := by rw [hn]; omega
    have hin' : i + 1 < F.ncut (τ x) := by rw [hn]; omega
    obtain ⟨h1, h2, h3⟩ := hs i hin
    obtain ⟨h1', h2', h3'⟩ := hs (i + 1) hin'
    have hlt₁ := (hpos _ h1 h2).2.1
      (by rw [h3, hg, hi]; exact_mod_cast (by omega : 2 * i < 2 * i + 1))
    have hlt₂ := (hpos _ h1' h2').2.2.2
      (by rw [h3', hg, hi]; exact_mod_cast (by omega : 2 * i + 1 < 2 * (i + 1)))
    rw [← hcut] at hlt₁ hlt₂
    have := (F.le_cut_iff_height hin).not.1 (not_le.2 hlt₁)
    have := (F.cut_le_iff_height hin').not.1 (not_le.2 hlt₂)
    omega

variable (p M) in
/-- The label of the sheet realizing an element. -/
def realLabel (e : E) : S × ℕ := (M.ι (p.proj e), p.fpos e + 1)

omit [Fintype B] [DecidableEq B] [Fintype E] in
lemma realLabel_injective : Function.Injective (realLabel p M) := by
  intro e e' h
  simp only [realLabel, Prod.mk.injEq, add_left_inj] at h
  exact eq_of_fpos_eq (M.injective h.1) h.2

variable (p hc M) in
/-- **The realization of a closed stage is a cellular model of its total stratification.** -/
def realCellModel : CellModel (realStage p hc M).tot E where
  φ := realHomeo p hc M
  ι := realLabel p M
  injective := realLabel_injective
  label z := by
    obtain ⟨w, rfl⟩ : ∃ w, realPt p hc M w = z :=
      ⟨realHomeo p hc M z, (realHomeo p hc M).symm_apply_apply z⟩
    rw [← realHomeo_symm_apply, Homeomorph.apply_symm_apply, realHomeo_symm_apply]
    refine Prod.ext ?_ (height_realPt w)
    change τ _ = _
    rw [M.label, leastVertex_realPt]
    rfl

@[simp] lemma realCellModel_ι (e : E) :
    (realCellModel p hc M).ι e = (M.ι (p.proj e), p.fpos e + 1) := rfl

omit [Fintype E] in
/-- The singular sheets of the realization are the sheets of singular elements. -/
lemma isSing_realLabel (e : E) : (realStage p hc M).IsSing (realLabel p M e) ↔ p.dim e = 0 := by
  have hd := dim_eq_fpos_mod (p := p) e (hc _)
  have hlt := fpos_lt (p := p) e
  have hodd := fmax_fcard_odd hc (p.proj e)
  simp only [IsSing, realLabel, realStage_lift_ncut]
  constructor
  · rintro ⟨i, -, hi⟩
    ext; rw [hd, Fin.val_zero]; omega
  · intro h
    rw [h, Fin.val_zero] at hd
    exact ⟨p.fpos e / 2, by omega, by omega⟩

/-- **The realization of a closed 1-truss bundle is a closed 1-mesh bundle.**  Constructibility
is the unique singular lift of the truss bundle (`FCT.Truss.Bundle.existsUnique_up`), read
through the cellular model of the total space. -/
theorem isBundle_realStage : (realStage p hc M).IsBundle where
  continuous_lo := continuous_const
  continuous_hi := by
    simp_rw [realStage, topHeight_eq_sum_univ]
    exact continuous_finsetSum _ fun b _ ↦
      (((continuous_apply b).comp OrdReal.continuous_coords).comp M.φ.continuous).mul
        continuous_const
  constructible r s hrs z hz hsing := by
    set M' := realCellModel p hc M
    set g := OrdReal.leastVertex (M'.φ z)
    have hzl : (realStage p hc M).tot z = realLabel p M g := M'.label z
    have hr : r = M.ι (p.proj g) := by
      rw [← hz]; exact congrArg Prod.fst hzl
    subst hr
    obtain ⟨b', rfl, hgb⟩ := M.entr_iff.1 hrs
    rw [hzl, isSing_realLabel] at hsing
    obtain ⟨hup₁, hup₂⟩ := up_spec hc hsing hgb
    refine ⟨realLabel p M (p.up g b'), ⟨by simp [realLabel, hup₁], ?_, ?_⟩, ?_⟩
    · rw [hzl]; exact M'.entr_label_iff.2 hup₂
    · exact (isSing_realLabel _).2 (dim_up hc hsing hgb)
    · intro v hv hzv
      rw [hzl] at hzv
      obtain ⟨e, rfl, hge⟩ := M'.entr_iff.1 hzv
      have hpe : p.proj e = b' := M.injective hv
      rw [(existsUnique_up hc hsing hgb).unique ⟨hpe, hge⟩ ⟨hup₁, hup₂⟩]
      rfl

theorem isClosedBundle_realStage : (realStage p hc M).IsClosedBundle :=
  ⟨isBundle_realStage, fun _ ↦ ⟨trivial, trivial⟩⟩

end MeshFamily

/-! ### The entrance path truss of a realized stage -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {S : Type v} {τ : X → S}
  {B E : Type w} [PartialOrder B] [PartialOrder E] [Fintype B] [DecidableEq B] [Fintype E]
  {p : Bundle B E} {hc : ∀ y, (p.fibre y).IsClosed} {M : CellModel τ B}

lemma realCellModel_cell_fst (e : FPos (realStage p hc M).tot) :
    M.ι (p.proj ((realCellModel p hc M).cell e)) = e.1.1 :=
  congrArg Prod.fst ((realCellModel p hc M).ι_cell e)

lemma realCellModel_cell_snd (e : FPos (realStage p hc M).tot) :
    p.fpos ((realCellModel p hc M).cell e) + 1 = e.1.2 :=
  congrArg Prod.snd ((realCellModel p hc M).ι_cell e)

variable [Fact (IsEntrAntisymm τ)]

variable (p hc M) in
/-- **The entrance path 1-truss bundle of the realization is the truss bundle** (DD Obs 4.108, one
stage): over the cellular models, the entrance path poset of the total stratification is `E`, its
projection is `p`, frame orders are heights and dimensions are parities. -/
def realIsoOver :
    ((realStage p hc M).fundBundle isClosedBundle_realStage).IsoOver p M.fposIso where
  toOrderIso := (realCellModel p hc M).fposIso
  proj_apply e := by
    change p.proj ((realCellModel p hc M).cell e) = M.cell _
    exact (M.cell_eq (realCellModel_cell_fst e)).symm
  frame_iff {b} s t := by
    rw [← fpos_le_fpos_iff]
    change p.fpos ((realCellModel p hc M).cell s.1) ≤ p.fpos ((realCellModel p hc M).cell t.1) ↔
      s.1.1.2 ≤ t.1.1.2
    rw [← realCellModel_cell_snd s.1, ← realCellModel_cell_snd t.1]
    omega
  dim_eq e := by
    have h := dim_eq_fpos_mod (p := p) ((realCellModel p hc M).cell e) (hc _)
    have h' := realCellModel_cell_snd e
    change p.dim ((realCellModel p hc M).cell e) = if e.1.2 % 2 = 0 then 1 else 0
    split_ifs with he <;> ext <;> simp only [Fin.val_one, Fin.val_zero] <;> omega

end MeshFamily

end FCT.Mesh

/-! ### Closed truss towers -/

namespace FCT.Truss

universe w

/-- A tower is **closed** if every fibre of every stage is a closed 1-truss. -/
def Tower.IsClosed : {n : ℕ} → {B : PartOrd.{w}} → Tower n B → Prop
  | 0, _, _ => True
  | _ + 1, _, ⟨_, p, t⟩ => (∀ x, (p.fibre x).IsClosed) ∧ t.IsClosed

lemma Bundle.finite_total' {B E : Type w} [PartialOrder B] [PartialOrder E] [Finite B]
    (p : Bundle B E) : Finite E :=
  haveI : ∀ b, Finite {e : E // p.proj e = b} := fun b ↦ (p.fibre b).finite
  Finite.of_equiv _ (Equiv.sigmaFiberEquiv p.proj)

/-- The total poset of a bundle over a finite base, as a fintype. -/
@[instance_reducible] def Bundle.fintypeTotal {B E : Type w} [PartialOrder B] [PartialOrder E]
    [Finite B]
    (p : Bundle B E) : Fintype E :=
  haveI := p.finite_total'; Fintype.ofFinite E

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss

universe u v w

/-- **The classifying mesh of a closed truss tower** (DD Def 4.105) over a space with a cellular
model of the base: each stage is the realization of the closed 1-truss bundle over the total space
of the previous stage, with its cellular model. -/
def CMshAux : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → T.IsClosed → {X : Type u} → [TopologicalSpace X] → {S : Type v} →
    {τ : X → S} → CellModel τ B → MeshTower n τ
  | 0, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, M =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    ⟨MeshFamily.realStage p hc M, CMshAux t ht (MeshFamily.realCellModel p hc M)⟩

/-- **Classifying meshes of closed towers are closed towers.** -/
theorem isClosedTower_CMshAux : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type v} → {τ : X → S} → (M : CellModel τ B) → (CMshAux T hT M).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨_, ht⟩, _, _, _, _, _ =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    ⟨MeshFamily.isClosedBundle_realStage, isClosedTower_CMshAux t ht _⟩

/-- **`ETrs (CMsh T) ≅ T`** (DD Obs 4.108) over a cellular model of the base: the entrance path truss
of the classifying mesh of a closed tower is isomorphic to the tower, over the identification of
the entrance path poset of the base with its poset of cells. -/
def etrsCMshAuxIso : {n : ℕ} → {B : PartOrd.{w}} → [Fintype B] → [DecidableEq B] →
    (T : Truss.Tower n B) → (hT : T.IsClosed) → {X : Type u} → [TopologicalSpace X] →
    {S : Type w} → {τ : X → S} → (M : CellModel τ B) → [Fact (IsEntrAntisymm τ)] →
    Tower.Iso (ETrs (CMshAux T hT M) (isClosedTower_CMshAux T hT M)) T M.fposIso
  | 0, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, _, _, _, _, M, _ =>
    letI := p.fintypeTotal
    letI : DecidableEq E := Classical.decEq _
    ⟨MeshFamily.realIsoOver p hc M, etrsCMshAuxIso t ht (MeshFamily.realCellModel p hc M)⟩

/-! ### Over the realization of the base -/

/-- `|Δ P|`, stratified by dual cells, is its own cellular model. -/
def CellModel.ordReal (P : Type w) [PartialOrder P] :
    CellModel (OrdReal.leastVertex : OrdReal P → P) P where
  φ := Homeomorph.refl _
  ι := id
  injective := Function.injective_id
  label _ := rfl

instance (P : Type w) [PartialOrder P] :
    Fact (IsEntrAntisymm (OrdReal.leastVertex : OrdReal P → P)) :=
  (CellModel.ordReal P).fact

/-- **The classifying mesh bundle of a closed truss tower** over a finite poset `B`, over
`|Δ B|` stratified by dual cells (Def 4.105 over a base poset; our extension). -/
def CMshOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B] (T : Truss.Tower n B)
    (hT : T.IsClosed) : MeshTower n (OrdReal.leastVertex : OrdReal B → B) :=
  CMshAux T hT (CellModel.ordReal B)

theorem isClosedTower_CMshOver {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B]
    (T : Truss.Tower n B) (hT : T.IsClosed) : (CMshOver T hT).IsClosedTower :=
  isClosedTower_CMshAux T hT _

/-- **`ETrs (CMsh T) ≅ T`** for closed truss towers over a finite poset, realized over `|Δ B|`
(Obs 4.108 over a base poset; our extension). -/
def etrsCMshOverIso {n : ℕ} {B : PartOrd.{w}} [Fintype B] [DecidableEq B] (T : Truss.Tower n B)
    (hT : T.IsClosed) :
    Tower.Iso (ETrs (CMshOver T hT) (isClosedTower_CMshOver T hT)) T
      (CellModel.ordReal B).fposIso :=
  etrsCMshAuxIso T hT _

/-! ### Over the point -/

lemma ordReal_punit_eq (x : OrdReal PUnit.{w + 1}) :
    x = AbstractSimplicialComplex.vertex _ PUnit.unit := by
  refine AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x ?_
  obtain ⟨a, ha⟩ := AbstractSimplicialComplex.support_nonempty _ x
  exact Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun _ _ ↦ rfl⟩

/-- The point is its own cellular model. -/
def pointModel : CellModel pointStrat.{u, v} PUnit.{w + 1} where
  φ :=
    { toFun _ := AbstractSimplicialComplex.vertex _ PUnit.unit
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv x := (ordReal_punit_eq x).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  ι _ := PUnit.unit
  injective _ _ _ := rfl
  label _ := rfl

/-- **The classifying mesh `CMsh`** of a closed `n`-truss (DD Def 4.105): a closed `n`-mesh with
simplexwise linear heights. -/
def CMsh {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) (hT : T.IsClosed) : NMesh n :=
  CMshAux (B := PartOrd.of PUnit.{1}) T hT pointModel.{0, 0, 0}

theorem isClosedTower_CMsh {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) (hT : T.IsClosed) :
    (CMsh T hT).IsClosedTower :=
  isClosedTower_CMshAux (B := PartOrd.of PUnit.{1}) T hT pointModel.{0, 0, 0}

/-- **`ETrs (CMsh T) ≅ T`** for closed `n`-trusses (DD Obs 4.108). -/
def etrsCMshIso {n : ℕ} (T : Truss.Tower n (PartOrd.of PUnit.{1})) (hT : T.IsClosed) :
    Tower.Iso (ETrs (CMsh T hT) (isClosedTower_CMsh T hT)) T pointModel.{0, 0, 0}.fposIso :=
  etrsCMshAuxIso (B := PartOrd.of PUnit.{1}) T hT pointModel.{0, 0, 0}

/-! ### Checks -/

namespace Tests

open FCT.Truss FCT.Truss.LSTower

lemma isClosed_str_three : (Coord.str 3 0).IsClosed := by
  unfold OneTrussStr.IsClosed
  decide

/-- The closed 1-truss `s ≺ r ≺ s`, as a tower over the point. -/
def closedThree : Truss.Tower 1 (PartOrd.of PUnit.{1}) :=
  Tower.ofBundle (B := PartOrd.of PUnit.{1}) (E := PartOrd.of (Coord 3 0))
    (pointBundle (Coord.str 3 0))

lemma isClosed_closedThree : closedThree.IsClosed :=
  ⟨fun _ ↦ (OneTrussStr.isClosed_ofOrderIso _).2 isClosed_str_three, trivial⟩

lemma fcard_closedThree (b : PUnit.{1}) : (pointBundle (Coord.str 3 0)).fcard b = 3 := by
  unfold Bundle.fcard OneTrussStr.card
  rw [Fintype.card_congr ((pointBundle (Coord.str 3 0)).fibre b).toFr.symm,
    Fintype.card_congr (pointFibreIso (Coord 3 0) b).toEquiv]
  rfl

/-- **The closed interval realizes to `[0, 2]`**, with its two cuts at the ends. -/
theorem supp_CMsh_closedThree :
    (CMsh closedThree isClosed_closedThree).1.supp PUnit.unit = Icc 0 2 ∧
      (CMsh closedThree isClosed_closedThree).1.ncut PUnit.unit = 2 := by
  have htop : ∀ y : OrdReal PUnit.{1}, (pointBundle (Coord.str 3 0)).topHeight
      (pointBundle (Coord.str 3 0)).fh y = 2 := by
    intro y
    rw [ordReal_punit_eq y]
    unfold Bundle.topHeight
    rw [AbstractSimplicialComplex.support_vertex, Finset.sum_singleton]
    simp only [coords, AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same, one_mul,
      Bundle.fh, Bundle.fpos_fmax, fcard_closedThree]
    norm_num
  constructor
  · ext t
    exact (MeshFamily.mem_supp_realStage (p := pointBundle (Coord.str 3 0))
      (hc := isClosed_closedThree.1)).trans
      (by rw [htop]; rfl)
  · exact MeshFamily.realStage_lift_ncut (p := pointBundle (Coord.str 3 0))
      (hc := isClosed_closedThree.1) (M := pointModel) PUnit.unit |>.trans
      (by rw [fcard_closedThree])

/-- `ETrs (CMsh T) ≅ T` for the closed interval. -/
example : Tower.Iso (ETrs (CMsh closedThree isClosed_closedThree)
    (isClosedTower_CMsh _ _)) closedThree pointModel.fposIso :=
  etrsCMshIso _ _

end Tests

end FCT.Mesh
