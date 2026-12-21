module

public import FCT.Geometry.Completion
public import FCT.Geometry.OrderCells

/-!
# Realisation of a completed tower

Wei's transfer thesis, Def 3.3 and Prop 3.7 (geometric part); `docs/ReferenceResults.md` row GE2.
A completion `c : T.Completion` of a snoc tower (`FCT.Geometry.Completion`) is realised as the
geometric realisation `|Δ c.top|` of the Tau Ceti order complex of its completed total poset
(`Completion.space`).  A cell `z` of the completion is realised by its dual cell (the points whose
least support vertex is `z`, `FCT.Geometry.dualCell`), so

* the **stratum image** of an old cell `x : F` is the dual cell of `i x` (`stratumImage`);
* the **old part** is the union of the stratum images, the cells of `range i` (`oldPart`);
* the **marked image** of a set `Q ⊆ F` of marked cells is the cells of `i '' Q` (`markedImage`);
* the **extended marked image** is the cells of `r⁻¹ Q` (`extMarkedImage`), the realised marked
  set of the extended labelling.

For a Boolean labelling `L : F ⥤ Bool` the marked cells `{x | L.obj x = true}` form an upper set
(a closed set of cells), and the extended labelling `c.label L` of `FCT.Geometry.Completion`
marks exactly `r⁻¹` of them (`marked_label`).

## Main results

* **`extMarkedImage_inter_oldPart`**: restricting the extended marked image to the old part
  recovers the marked image, `cells (r⁻¹ Q) ∩ cells (range i) = cells (i '' Q)`; for a Boolean
  labelling, `realised_label_inter_oldPart`.
* `iUnion_stratumImage`, `iUnion_stratumImage_mem`: the old part and the marked image are the
  unions of their stratum images, which are pairwise disjoint (`stratumImage_disjoint`).
* For an upper set `Q` (`realised_marking`, the geometric half of Prop 3.7): the extended marked
  image is the realisation of the full subcomplex on `r⁻¹ Q`, it is closed, it is the closure
  of the marked image (`closure_markedImage`), the marked image is closed in the old part and
  dense in the extended marked image, and, when `range i` is a lower set (a fibrewise open tower,
  `STower.isLowerSet_range_completion_incl`), the old part is open and the marked image is open
  in the extended marked image.  The extended marked image is compact when `c.top` is finite.
-/

@[expose] public section

namespace FCT.Truss.STower.Completion

open Set Topology CategoryTheory FCT.Geometry

universe u

variable {B : PartOrd.{u}} {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} (c : T.Completion)

/-- The **realisation** of a completion: the geometric realisation of the order complex of the
completed total poset. -/
abbrev space : Type u := OrdReal c.top

/-- The **stratum image** of an old cell: the dual cell of its image. -/
noncomputable def stratumImage (x : F) : Set c.space := dualCell (c.incl x)

/-- The **old part** of the realisation: the cells of `range i`. -/
noncomputable def oldPart : Set c.space := cellsOf (range c.incl)

/-- The **marked image** of a set of old cells. -/
noncomputable def markedImage (Q : Set F) : Set c.space := cellsOf (c.incl '' Q)

/-- The **extended marked image**: the cells of `r⁻¹ Q`. -/
noncomputable def extMarkedImage (Q : Set F) : Set c.space := cellsOf (c.retr ⁻¹' Q)

/-! ### Strata -/

lemma stratumImage_disjoint {x y : F} (h : x ≠ y) :
    Disjoint (c.stratumImage x) (c.stratumImage y) :=
  dualCell_disjoint (c.incl_injective.ne h)

lemma iUnion_stratumImage_mem (Q : Set F) : ⋃ x ∈ Q, c.stratumImage x = c.markedImage Q := by
  ext z
  simp [stratumImage, markedImage, dualCell, eq_comm]

lemma iUnion_stratumImage : ⋃ x, c.stratumImage x = c.oldPart := by
  ext z
  simp [stratumImage, oldPart, dualCell, eq_comm]

lemma stratumImage_subset_markedImage {Q : Set F} {x : F} (hx : x ∈ Q) :
    c.stratumImage x ⊆ c.markedImage Q :=
  fun _ hz => ⟨x, hx, hz.symm⟩

lemma markedImage_subset_oldPart (Q : Set F) : c.markedImage Q ⊆ c.oldPart :=
  cellsOf_mono (image_subset_range _ _)

lemma markedImage_subset_extMarkedImage (Q : Set F) : c.markedImage Q ⊆ c.extMarkedImage Q :=
  cellsOf_mono (by rintro _ ⟨x, hx, rfl⟩; simpa [mem_preimage, c.retr_incl] using hx)

/-! ### Restriction to the old part -/

/-- **Restricting the extended marked image to the old part recovers the marked image.** -/
theorem extMarkedImage_inter_oldPart (Q : Set F) :
    c.extMarkedImage Q ∩ c.oldPart = c.markedImage Q := by
  rw [extMarkedImage, oldPart, ← cellsOf_inter, c.retr_preimage_inter_range, markedImage]

/-! ### Boolean labellings -/

/-- The cells marked by a Boolean labelling. -/
def marked {X : Type u} [Preorder X] (L : X ⥤ Bool) : Set X := {x | L.obj x = true}

/-- The cells marked by a Boolean labelling form an upper set (a closed set of cells). -/
lemma isUpperSet_marked {X : Type u} [Preorder X] (L : X ⥤ Bool) : IsUpperSet (marked L) := by
  intro x y h hx
  have := leOfHom (L.map (homOfLE h))
  change L.obj x = true at hx
  change L.obj y = true
  rw [hx] at this
  revert this
  cases L.obj y <;> decide

/-- The extended labelling marks the preimage of the marked cells. -/
lemma marked_label (L : F ⥤ Bool) : marked (c.label L) = c.retr ⁻¹' marked L := rfl

/-- **For a Boolean labelling, restricting the realised marking of the extended labelling to the
old part recovers the marked image.** -/
theorem realised_label_inter_oldPart (L : F ⥤ Bool) :
    cellsOf (marked (c.label L)) ∩ c.oldPart = c.markedImage (marked L) := by
  rw [marked_label]
  exact c.extMarkedImage_inter_oldPart _

/-! ### Topology of the marked images -/

variable {c}

/-- For a closed marking the extended marked image is the realisation of the full subcomplex on
`r⁻¹ Q`. -/
lemma extMarkedImage_eq_spanned {Q : Set F} (hQ : IsUpperSet Q) :
    c.extMarkedImage Q = spanned (c.retr ⁻¹' Q) :=
  cellsOf_eq_spanned (c.isUpperSet_retr_preimage hQ)

lemma isClosed_extMarkedImage {Q : Set F} (hQ : IsUpperSet Q) : IsClosed (c.extMarkedImage Q) :=
  isClosed_cellsOf (c.isUpperSet_retr_preimage hQ)

lemma isCompact_extMarkedImage [Finite c.top] {Q : Set F} (hQ : IsUpperSet Q) :
    IsCompact (c.extMarkedImage Q) :=
  (isClosed_extMarkedImage hQ).isCompact

/-- **The extended marked image is the closure of the marked image.** -/
theorem closure_markedImage {Q : Set F} (hQ : IsUpperSet Q) :
    closure (c.markedImage Q) = c.extMarkedImage Q := by
  refine (closure_minimal (c.markedImage_subset_extMarkedImage Q)
    (isClosed_extMarkedImage hQ)).antisymm ?_
  intro y hy
  rw [extMarkedImage_eq_spanned hQ] at hy
  set q := OrdReal.leastVertex y
  have hq : c.retr q ∈ Q := hy (OrdReal.leastVertex_mem y)
  have hsub : y ∈ spanned (Ici (c.incl (c.retr q))) := fun w hw =>
    (c.incl_retr_le q).trans (OrdReal.leastVertex_le y hw)
  exact closure_mono (c.stratumImage_subset_markedImage hq)
    (spanned_Ici_subset_closure_dualCell _ hsub)

/-- **The old part is dense.** -/
theorem closure_oldPart : closure c.oldPart = univ := by
  have := closure_markedImage (c := c) (Q := univ) isUpperSet_univ
  rwa [markedImage, image_univ, extMarkedImage, preimage_univ, cellsOf_univ] at this

/-- For an open completion (`range i` a lower set) the old part is open. -/
lemma isOpen_oldPart (hlow : IsLowerSet (range c.incl)) : IsOpen c.oldPart :=
  isOpen_cellsOf hlow

/-- **The geometric half of Prop 3.7.**  For a closed marking `Q` of the old cells, with
`M` the marked image, `X` the old part and `Y` the extended marked image: `Y` is the
realisation of the full subcomplex on `r⁻¹ Q` and is closed, `closure M = Y`, `M = Y ∩ X`, `M` is
closed in `X` and dense in `Y`, and, if `range i` is a lower set, `X` is open and `M` is open in
`Y`. -/
theorem realised_marking {Q : Set F} (hQ : IsUpperSet Q) :
    c.extMarkedImage Q = spanned (c.retr ⁻¹' Q) ∧ IsClosed (c.extMarkedImage Q) ∧
    closure (c.markedImage Q) = c.extMarkedImage Q ∧
    c.markedImage Q = c.extMarkedImage Q ∩ c.oldPart ∧
    IsClosed ((↑) ⁻¹' c.markedImage Q : Set c.oldPart) ∧
    Dense ((↑) ⁻¹' c.markedImage Q : Set (c.extMarkedImage Q)) ∧
    (IsLowerSet (range c.incl) → IsOpen c.oldPart ∧
      IsOpen ((↑) ⁻¹' c.markedImage Q : Set (c.extMarkedImage Q))) := by
  have hM := (c.extMarkedImage_inter_oldPart Q).symm
  refine ⟨extMarkedImage_eq_spanned hQ, isClosed_extMarkedImage hQ, closure_markedImage hQ, hM,
    ?_, ?_, fun hlow => ⟨isOpen_oldPart hlow, ?_⟩⟩
  · rw [hM, preimage_inter, Subtype.coe_preimage_self, inter_univ]
    exact (isClosed_extMarkedImage hQ).preimage continuous_subtypeVal
  · rw [dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2
        (c.markedImage_subset_extMarkedImage Q), closure_markedImage hQ,
      Subtype.coe_preimage_self]
  · rw [hM, preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact (isOpen_oldPart hlow).preimage continuous_subtypeVal

/-- `realised_marking` for the cubical completion of a fibrewise open tower. -/
theorem completion_realised_marking (hT : T.IsFibOpen) {Q : Set F} (hQ : IsUpperSet Q) :
    closure (T.completion.markedImage Q) = T.completion.extMarkedImage Q ∧
    T.completion.markedImage Q = T.completion.extMarkedImage Q ∩ T.completion.oldPart ∧
    IsOpen T.completion.oldPart ∧
    IsOpen ((↑) ⁻¹' T.completion.markedImage Q : Set (T.completion.extMarkedImage Q)) := by
  obtain ⟨-, -, h1, h2, -, -, h3⟩ := realised_marking (c := T.completion) hQ
  exact ⟨h1, h2, h3 (T.isLowerSet_range_completion_incl hT)⟩

end FCT.Truss.STower.Completion

/-! ### Checks -/

namespace FCT.Truss

open Set CategoryTheory FCT.Geometry STower STower.Completion

/-- **The lone open regular element is realised as an open dense, non-closed part** of the
realisation of its completion (a closed interval `s ≺ r ≺ s`): its old part is the single stratum
image of the regular element. -/
example : IsOpen loneTower.completion.oldPart ∧ closure loneTower.completion.oldPart = univ ∧
    loneTower.completion.oldPart = loneTower.completion.stratumImage ⟨0⟩ ∧
    loneTower.completion.oldPart ≠ univ := by
  have hlow := loneTower.isLowerSet_range_completion_incl ⟨trivial, pointBundle_isOpen (k := 0)⟩
  have hrange : range loneTower.completion.incl = {loneTower.completion.incl ⟨0⟩} := by
    ext z
    constructor
    · rintro ⟨⟨i⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · intro hz
      exact ⟨_, (mem_singleton_iff.1 hz).symm⟩
  refine ⟨isOpen_oldPart hlow, closure_oldPart, by rw [oldPart, hrange]; rfl, fun h => ?_⟩
  have hr : range loneTower.completion.incl = univ :=
    cellsOf_injective (h.trans cellsOf_univ.symm)
  let e := (pointCplIso 0 PUnit.unit).toOrderIso
  have hsub (a b : Coord 3 0) : a = b := by
    apply e.symm.injective
    apply Subtype.ext
    have ha : (e.symm a).val ∈ range loneTower.completion.incl := hr ▸ mem_univ _
    have hb : (e.symm b).val ∈ range loneTower.completion.incl := hr ▸ mem_univ _
    rw [hrange] at ha hb
    exact ha.trans hb.symm
  exact absurd (congrArg Coord.idx (hsub ⟨0⟩ ⟨1⟩)) (by decide)

/-- **A Boolean labelling of the two-stage tower**: the realised marking of
the extended labelling restricts to the marked image on the old part, which is open and dense. -/
example (L : PartOrd.of TwoTop ⥤ Bool) :
    cellsOf (marked (twoStage.completion.label L)) ∩ twoStage.completion.oldPart =
      twoStage.completion.markedImage (marked L) ∧
    closure (twoStage.completion.markedImage (marked L)) =
      twoStage.completion.extMarkedImage (marked L) ∧
    IsOpen ((↑) ⁻¹' twoStage.completion.markedImage (marked L) :
      Set (twoStage.completion.extMarkedImage (marked L))) :=
  ⟨realised_label_inter_oldPart _ L,
    (completion_realised_marking twoStage_isFibOpen (isUpperSet_marked L)).1,
    (completion_realised_marking twoStage_isFibOpen (isUpperSet_marked L)).2.2.2⟩

end FCT.Truss
