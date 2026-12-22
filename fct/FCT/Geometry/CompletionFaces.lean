module

public import FCT.Geometry.Realisation
public import FCT.Tangle.Sides

/-!
# The end faces and the lateral wall of a completed tower

Wei's thesis, Def 6.1 and Conj 6.4 (TT `FramingEndFaces.lateralCells`, `markedEndFace`,
`LateralBoundaryFaces.endCells`, `face_cells`, `SingularityCuts.markedBoundary`; statements only).
The new cells of the cubical completion of a tower of positive height fall into three families:

* the **end cells** `endCells T e`, whose coordinate in the first (bottom) level is the new
  `e`-end of its completed fibre (the two end faces, over the source and the target);
* the **lateral cells** `lateralCells T`, with a new end in some higher level (the lateral wall).

**`STower.compl_range_incl`**: a cell of the completion is new exactly when it is an end cell or a
lateral cell (W `face_cells`, `boundary_cover`).  A cell may be both: the two seams, where the wall
meets the end faces.  Natively a fibre point is an end only when it is a *new* end
(`CplPt.IsEnd`), so the cover holds for every tower; W states it for open towers, where every end
of a completed fibre is new.

For a Boolean-labelled tower the realised faces are the closed subcomplexes spanned by these sets
(W `inducedSpace`): `LSTower.endFace`, `LSTower.lateralWall`, the marked end faces
`LSTower.markedEndFace` (W `markedEndFace`) and the compact marked boundary
`LSTower.markedBoundary` (W `markedBoundary`).
-/

@[expose] public section

open Set FCT.Geometry

namespace FCT.Geometry

/-- The subcomplex spanned by an intersection is the intersection of the subcomplexes. -/
lemma spanned_inter {P : Type*} [PartialOrder P] (S S' : Set P) :
    spanned (S ∩ S') = spanned S ∩ spanned S' :=
  ext fun _ => subset_inter_iff

end FCT.Geometry

namespace FCT.Truss

universe u

/-- A point of a completed fibre is the **new `e`-end**: `lft` for `lower`, `rgt` for `upper`. -/
def CplPt.IsEnd {F : Type u} : FrameEnd → CplPt F → Prop
  | .lower, .lft => True
  | .upper, .rgt => True
  | _, _ => False

/-- An old point is not an end. -/
@[simp] lemma CplPt.not_isEnd_old {F : Type u} (e : FrameEnd) (f : F) : ¬ (CplPt.old f).IsEnd e := by
  cases e <;> exact id

namespace Bundle

variable {E : Type u} [PartialOrder E] {F : Type u} [PartialOrder F] {p : Bundle E F}
  {C : Type u} [PartialOrder C] {r : C →o E}

/-- **A point of a completed stage is old** exactly when it lies over an old point and is old in
its fibre. -/
theorem mem_range_stageIncl {i : E →o C} (hri : ∀ x, r (i x) = x) (z : (p.pullback r).CplTot) :
    z ∈ range (p.stageIncl r i hri) ↔
      z.1.1 ∈ range i ∧ ¬ z.1.2.IsEnd .lower ∧ ¬ z.1.2.IsEnd .upper := by
  obtain ⟨⟨c, w⟩, hw⟩ := z
  rcases w with _ | ⟨⟨c', f⟩, hcf⟩ | _
  · refine iff_of_false (fun ⟨g, hg⟩ => ?_) (fun h => h.2.1 trivial)
    have h := congrArg (fun z : (p.pullback r).CplTot => z.1.2) hg
    change CplPt.old _ = CplPt.lft at h
    cases h
  · change c' = c at hw
    subst hw
    simp only [CplPt.not_isEnd_old, not_false_eq_true, and_true]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨p.proj g, congrArg (fun z : (p.pullback r).CplTot => z.1.1) hg⟩
    · rintro ⟨y, rfl⟩
      have hy : p.proj f = y := hcf.symm.trans (hri y)
      subst hy
      exact ⟨f, rfl⟩
  · refine iff_of_false (fun ⟨g, hg⟩ => ?_) (fun h => h.2.2 trivial)
    have h := congrArg (fun z : (p.pullback r).CplTot => z.1.2) hg
    change CplPt.old _ = CplPt.rgt at h
    cases h

/-- **New ends propagate upwards** in the completion of a bundle with open fibres: a point above a
new `e`-end is a new `e`-end. -/
theorem isEnd_of_le (hO : ∀ x, (p.fibre x).IsOpen) {z w : p.CplTot} (h : z ≤ w) (e : FrameEnd)
    (hz : z.1.2.IsEnd e) : w.1.2.IsEnd e := by
  obtain ⟨⟨x, c⟩, hc⟩ := z
  obtain ⟨⟨y, d⟩, hd⟩ := w
  obtain ⟨hxy, r⟩ := h
  have hY := (OneTrussStr.isOpen_iff _).1 (hO y)
  rcases e with _ | _ <;> rcases c with _ | _ | _ <;> simp only [CplPt.IsEnd] at hz
  · have r' : (p.arrow hxy).singMap.cpl.rel (.lft hc) (toCpl ⟨(y, d), hd⟩ y rfl) := r
    have hw := ((p.arrow hxy).singMap.cpl_rel_sing (z := .lft hc) rfl _).1 r'
    change _ = OneTrussStr.Cpl.bot _ at hw
    rw [OneTrussStr.Cpl.bot_eq_lft hY.1] at hw
    rcases d with _ | _ | _
    · trivial
    · change OneTrussStr.Cpl.old _ = OneTrussStr.Cpl.lft _ at hw
      cases hw
    · change OneTrussStr.Cpl.rgt _ = OneTrussStr.Cpl.lft _ at hw
      cases hw
  · have r' : (p.arrow hxy).singMap.cpl.rel (.rgt hc) (toCpl ⟨(y, d), hd⟩ y rfl) := r
    have hw := ((p.arrow hxy).singMap.cpl_rel_sing (z := .rgt hc) rfl _).1 r'
    change _ = OneTrussStr.Cpl.top _ at hw
    rw [OneTrussStr.Cpl.top_eq_rgt hY.2] at hw
    rcases d with _ | _ | _
    · change OneTrussStr.Cpl.lft _ = OneTrussStr.Cpl.rgt _ at hw
      cases hw
    · change OneTrussStr.Cpl.old _ = OneTrussStr.Cpl.rgt _ at hw
      cases hw
    · trivial

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- The **end cells** of the completion of a tower of positive height: the cells whose coordinate in
the first level is the new `e`-end of its completed fibre (W `endCells`). -/
def endCells : {N : ℕ} → {F : PartOrd.{u}} → (T : STower B N F) → FrameEnd →
    Set T.completion.top
  | _, _, base, _ => ∅
  | _, _, snoc base p, e =>
    {z | (z : (p.pullback (base : STower B 0 B).completion.retr).CplTot).1.2.IsEnd e}
  | _, _, snoc (snoc T q) p, e =>
    {z | (z : (p.pullback (snoc T q).completion.retr).CplTot).1.1 ∈ endCells (snoc T q) e}

/-- The **lateral cells** of the completion: the cells with a new end in some level above the
first (W `lateralCells`). -/
def lateralCells : {N : ℕ} → {F : PartOrd.{u}} → (T : STower B N F) → Set T.completion.top
  | _, _, base => ∅
  | _, _, snoc base _ => ∅
  | _, _, snoc (snoc T q) p =>
    {z | (z : (p.pullback (snoc T q).completion.retr).CplTot).1.1 ∈ lateralCells (snoc T q) ∨
      (z : (p.pullback (snoc T q).completion.retr).CplTot).1.2.IsEnd .lower ∨
      (z : (p.pullback (snoc T q).completion.retr).CplTot).1.2.IsEnd .upper}

/-- **The new cells of a completion of positive height are the end cells and the lateral cells**
(W `face_cells`, `boundary_cover`). -/
theorem compl_range_incl : {N : ℕ} → {F : PartOrd.{u}} → (T : STower B N F) → 0 < N →
    (range T.completion.incl)ᶜ = T.endCells .lower ∪ T.endCells .upper ∪ T.lateralCells
  | _, _, base, h => absurd h (lt_irrefl 0)
  | _, _, snoc base p, _ => by
    ext z
    have h := Bundle.mem_range_stageIncl (p := p) (r := (base : STower B 0 B).completion.retr)
      (i := (base : STower B 0 B).completion.incl) (base : STower B 0 B).completion.retr_incl z
    have h' : z ∈ range (snoc base p).completion.incl ↔ _ := h
    rw [mem_compl_iff]
    refine (not_congr h').trans ?_
    change _ ↔ (_ ∨ _) ∨ False
    simp only [or_false]
    constructor
    · intro hz
      by_contra hc
      push Not at hc
      exact hz ⟨⟨z.1.1, rfl⟩, hc.1, hc.2⟩
    · rintro hz ⟨-, h1, h2⟩
      exact hz.elim h1 h2
  | _, _, snoc (snoc T q) p, _ => by
    ext z
    have h := Bundle.mem_range_stageIncl (p := p) (r := (snoc T q).completion.retr)
      (i := (snoc T q).completion.incl) (snoc T q).completion.retr_incl z
    have ih := Set.ext_iff.1 (compl_range_incl (snoc T q) (Nat.succ_pos _))
      (z : (p.pullback (snoc T q).completion.retr).CplTot).1.1
    have h' : z ∈ range (snoc (snoc T q) p).completion.incl ↔ _ := h
    rw [mem_compl_iff]
    refine (not_congr h').trans ?_
    change _ ↔ (_ ∨ _) ∨ (_ ∨ _ ∨ _)
    simp only [mem_compl_iff, mem_union] at ih
    constructor
    · intro hz
      by_cases h0 : (z : (p.pullback (snoc T q).completion.retr).CplTot).1.1 ∈
          range (snoc T q).completion.incl
      · by_contra hc
        push Not at hc
        exact hz ⟨h0, hc.2.2.1, hc.2.2.2⟩
      · rcases ih.1 h0 with (h1 | h1) | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl h1)
    · rintro hz ⟨h0, h1, h2⟩
      rcases hz with (hz | hz) | hz | hz | hz
      · exact ih.2 (Or.inl (Or.inl hz)) h0
      · exact ih.2 (Or.inl (Or.inr hz)) h0
      · exact ih.2 (Or.inr hz) h0
      · exact h1 hz
      · exact h2 hz

/-- **The end cells of a fibrewise open tower form an upper set** (a closed set of cells; W
`face_cells`). -/
theorem isUpperSet_endCells : {N : ℕ} → {F : PartOrd.{u}} → (T : STower B N F) → T.IsFibOpen →
    ∀ e, IsUpperSet (T.endCells e)
  | _, _, base, _, _ => isUpperSet_empty
  | _, _, snoc base _, hT, e => fun _ _ hzw hz =>
    Bundle.isEnd_of_le (fun _ => (OneTrussStr.isOpen_ofOrderIso _).2 (hT.2 _)) hzw e hz
  | _, _, snoc (snoc T q) _, hT, e => fun _ _ hzw hz =>
    isUpperSet_endCells (snoc T q) hT.1 e hzw.1 hz

/-- **The lateral cells of a fibrewise open tower form an upper set** (W `face_cells`). -/
theorem isUpperSet_lateralCells : {N : ℕ} → {F : PartOrd.{u}} → (T : STower B N F) →
    T.IsFibOpen → IsUpperSet T.lateralCells
  | _, _, base, _ => isUpperSet_empty
  | _, _, snoc base _, _ => isUpperSet_empty
  | _, _, snoc (snoc T q) p, hT => by
    have hO : ∀ c, ((p.pullback (snoc T q).completion.retr).fibre c).IsOpen := fun c =>
      (OneTrussStr.isOpen_ofOrderIso _).2 (hT.2 _)
    rintro _ _ hzw (hz | hz | hz)
    · exact Or.inl (isUpperSet_lateralCells (snoc T q) hT.1 hzw.1 hz)
    · exact Or.inr (Or.inl (Bundle.isEnd_of_le hO hzw .lower hz))
    · exact Or.inr (Or.inr (Bundle.isEnd_of_le hO hzw .upper hz))

end STower

namespace LSTower

open STower.Completion

variable {B : PartOrd.{u}} {N : ℕ}

/-- The realised **end face** of the completion over the `e`-end of the first level. -/
noncomputable def endFace (A : LSTower B N Bool) (e : FrameEnd) : Set A.tower.completion.space :=
  spanned (A.tower.endCells e)

/-- The realised **lateral wall** of the completion. -/
noncomputable def lateralWall (A : LSTower B N Bool) : Set A.tower.completion.space :=
  spanned A.tower.lateralCells

/-- The realised **marked end face** (W `markedEndFace`): the subcomplex spanned by the marked end
cells. -/
noncomputable def markedEndFace (A : LSTower B N Bool) (e : FrameEnd) : Set A.tower.completion.space :=
  spanned (A.tower.completion.retr ⁻¹' marked A.label ∩ A.tower.endCells e)

/-- The realised **marked lateral wall**: the subcomplex spanned by the marked lateral cells. -/
noncomputable def markedWall (A : LSTower B N Bool) : Set A.tower.completion.space :=
  spanned (A.tower.completion.retr ⁻¹' marked A.label ∩ A.tower.lateralCells)

/-- The realised **compact marked boundary** (W `markedBoundary`): the subcomplex spanned by the
marked new cells. -/
noncomputable def markedBoundary (A : LSTower B N Bool) : Set A.tower.completion.space :=
  spanned (A.tower.completion.retr ⁻¹' marked A.label ∩ (range A.tower.completion.incl)ᶜ)

/-- **The realised new part of a fibrewise open tower of positive height is covered by the two
end faces and the lateral wall** (W `boundary_cover`). -/
theorem spanned_compl_range_incl (A : LSTower B N Bool) (hN : 0 < N) (hA : A.tower.IsFibOpen) :
    spanned (range A.tower.completion.incl)ᶜ = A.endFace .lower ∪ A.endFace .upper ∪ A.lateralWall := by
  rw [endFace, endFace, lateralWall, ← cellsOf_eq_spanned (A.tower.isUpperSet_endCells hA _),
    ← cellsOf_eq_spanned (A.tower.isUpperSet_endCells hA _),
    ← cellsOf_eq_spanned (A.tower.isUpperSet_lateralCells hA),
    ← cellsOf_eq_spanned (A.tower.isLowerSet_range_completion_incl hA).compl,
    A.tower.compl_range_incl hN]
  rfl

/-- The marked boundary is the part of the realised marked set in the realised new part. -/
lemma markedBoundary_eq (A : LSTower B N Bool) :
    A.markedBoundary = A.tower.completion.extMarkedImage (marked A.label) ∩
      spanned (range A.tower.completion.incl)ᶜ := by
  rw [markedBoundary, spanned_inter, extMarkedImage, cellsOf_eq_spanned
    (A.tower.completion.isUpperSet_retr_preimage (isUpperSet_marked _))]

end LSTower

end FCT.Truss
