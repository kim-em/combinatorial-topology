module

public import FCT.Geometry.IntervalCompletion
public import FCT.Geometry.LocalBrace
public import FCT.Truss.CofunctorialBordism

/-!
# Epi–mono factorisation of 1-truss maps

Every 1-truss map `F : X → Y` factors through its image: the image is frame-convex in `Y`
(consecutive elements of `X` are face-comparable, so their images are equal or frame-adjacent),
hence a 1-truss with the induced orders, and `F` is the surjection onto it followed by the
inclusion, which is injective and balanced.  For a regular map of open 1-trusses the image is
open, so this is a coarsening followed by an embedding; for a singular map of closed 1-trusses
the image is closed, so this is a degeneracy followed by a face.  The factorisation is unique up
to a unique isomorphism of 1-trusses (Dorn–Douglas, *Framed combinatorial topology*,
Lemma 2.3.69 at `n = 1`, Term. 2.3.62 and 2.3.64; `docs/ReferenceResults.md` row `TW6`).

## Main declarations

* `Hom.mem_range_of_fLE`, `Hom.isFrameConvex_range`: the image is frame-convex, so it is a 1-truss
  by `OneTrussStr.restrict` (LocalBrace.lean).
* `Hom.rangeStr`, `Hom.corange`, `Hom.rangeIncl`, `Hom.corange_comp_rangeIncl`.
* `Hom.isOpen_rangeStr`, `Hom.isClosed_rangeStr`: images of regular maps out of open 1-trusses
  are open, images of singular maps out of closed 1-trusses are closed.
* `Hom.IsSingular.isBalanced_of_injective`: injective singular maps out of closed 1-trusses are
  balanced (DD Obs. 2.3.63, closed half).
* **`Hom.epiMono_open`**, **`Hom.epiMono_closed`**: the two factorisations.
* **`Hom.existsUnique_iso_of_factor`**: any factorisation through a surjection followed by an
  injective balanced map has middle object uniquely isomorphic to the image, compatibly with
  both factors.
-/

@[expose] public section

namespace FCT.Truss

universe u v w

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S] {U : Type w}
  [PartialOrder U]

/-! ### The image of a 1-truss map -/

variable {X : OneTrussStr T} {Y : OneTrussStr S}

namespace Hom

variable (F : Hom X Y)

/-- Face-comparable elements have equal or frame-adjacent images. -/
lemma map_eq_or_fCov {a c : T} (h : X.FCov a c) :
    F.toFun a = F.toFun c ∨ Y.FCov (F.toFun a) (F.toFun c) := by
  have hle : Y.FLE (F.toFun a) (F.toFun c) := F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov h))
  by_cases e : F.toFun a = F.toFun c
  · exact Or.inl e
  · right
    have hadj : Y.FAdj (F.toFun a) (F.toFun c) := by
      rcases (X.lt_or_gt_iff_fAdj a c).2 (Or.inl h) with h' | h'
      · exact (Y.lt_or_gt_iff_fAdj _ _).1 (Or.inl (lt_of_le_of_ne (F.face_mono h'.le) e))
      · exact (Y.lt_or_gt_iff_fAdj _ _).1 (Or.inr (lt_of_le_of_ne (F.face_mono h'.le) (Ne.symm e)))
    rcases hadj with h' | h'
    · exact h'
    · exact absurd (Y.fLE_antisymm hle (Y.fLE_of_fLT (Y.fLT_of_fCov h'))) e

/-- **The image of a 1-truss map is frame-convex.** -/
theorem mem_range_of_fLE {a c : T} {y : S} (h₁ : Y.FLE (F.toFun a) y) (h₂ : Y.FLE y (F.toFun c)) :
    y ∈ Set.range F.toFun := by
  by_cases hac : X.FLE a c
  · refine X.fLE_induction (b := c) (P := fun x => Y.FLE (F.toFun x) y → y ∈ Set.range F.toFun)
      (fun h => ⟨c, Y.fLE_antisymm h h₂⟩) ?_ a hac h₁
    intro x x' hxx' _ ih hx
    by_cases h' : Y.FLE (F.toFun x') y
    · exact ih h'
    · have hy : Y.FLT y (F.toFun x') := (not_le (α := Y.Fr)).1 h'
      rcases F.map_eq_or_fCov hxx' with e | hcov
      · rw [e] at hx; exact absurd hx h'
      · rcases eq_or_ne (F.toFun x) y with e | e
        · exact ⟨x, e⟩
        · exact absurd hy (hcov.2 (Y.fLT_of_fLE_of_ne hx e))
  · have hca : X.FLE c a := le_of_lt (α := X.Fr) ((not_le (α := X.Fr)).1 hac)
    exact ⟨a, Y.fLE_antisymm h₁ (Y.fLE_trans h₂ (F.frame_mono hca))⟩

/-- The image, as a sub-poset, is frame-convex. -/
theorem isFrameConvex_range :
    Y.IsFrameConvex (OrderEmbedding.subtype (· ∈ Set.range F.toFun)) := by
  rintro ⟨_, a, rfl⟩ ⟨_, c, rfl⟩ y h₁ h₂
  exact ⟨⟨y, F.mem_range_of_fLE (Y.fLE_of_fLT h₁) (Y.fLE_of_fLT h₂)⟩, rfl⟩

/-- **The image 1-truss** of a 1-truss map. -/
def rangeStr : OneTrussStr (Set.range F.toFun) :=
  Y.restrict _ F.isFrameConvex_range (haveI := X.nonempty; Set.range_nonempty F.toFun).to_subtype

/-- The corestriction `X → im F`, a surjection. -/
def corange : Hom X F.rangeStr where
  toFun a := ⟨F.toFun a, a, rfl⟩
  face_mono _ _ h := F.face_mono h
  frame_mono _ _ h := F.frame_mono h

/-- The inclusion `im F → Y`, an injection. -/
def rangeIncl : Hom F.rangeStr Y where
  toFun := Subtype.val
  face_mono _ _ h := h
  frame_mono _ _ h := h

theorem corange_comp_rangeIncl : F.corange.comp F.rangeIncl = F := Hom.ext fun _ => rfl

theorem corange_surjective : Function.Surjective F.corange.toFun := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

theorem rangeIncl_injective : Function.Injective F.rangeIncl.toFun := Subtype.val_injective

theorem rangeIncl_isBalanced : F.rangeIncl.IsBalanced := ⟨fun _ h => h, fun _ h => h⟩

theorem corange_isRegular_iff : F.corange.IsRegular ↔ F.IsRegular := Iff.rfl

theorem corange_isSingular_iff : F.corange.IsSingular ↔ F.IsSingular := Iff.rfl

/-- The frame-first element of an open 1-truss is regular. -/
lemma dim_fmin_of_isOpen (hX : X.IsOpen) : X.dim X.fmin = 1 :=
  dim_eq_one_of_ne_zero fun h => by
    obtain ⟨⟨b, hb⟩, -⟩ := hX _ h
    exact X.not_fLE_of_fLT hb (X.fmin_fLE b)

/-- The frame-last element of an open 1-truss is regular. -/
lemma dim_fmax_of_isOpen (hX : X.IsOpen) : X.dim X.fmax = 1 :=
  dim_eq_one_of_ne_zero fun h => by
    obtain ⟨-, ⟨b, hb⟩⟩ := hX _ h
    exact X.not_fLE_of_fLT hb (X.fLE_fmax b)

/-- The frame-first element of a closed 1-truss is singular. -/
lemma dim_fmin_of_isClosed (hX : X.IsClosed) : X.dim X.fmin = 0 := by
  rcases fin2_eq_zero_or_one (X.dim X.fmin) with h | h
  · exact h
  · obtain ⟨⟨b, hb⟩, -⟩ := hX _ h
    exact absurd (X.fmin_fLE b) (X.not_fLE_of_fLT hb)

/-- The frame-last element of a closed 1-truss is singular. -/
lemma dim_fmax_of_isClosed (hX : X.IsClosed) : X.dim X.fmax = 0 := by
  rcases fin2_eq_zero_or_one (X.dim X.fmax) with h | h
  · exact h
  · obtain ⟨-, ⟨b, hb⟩⟩ := hX _ h
    exact absurd (X.fLE_fmax b) (X.not_fLE_of_fLT hb)

/-- An element of the image of a different dimension from the images of both frame ends lies
strictly between them. -/
lemma rangeStr_between {y : Set.range F.toFun}
    (h₁ : Y.dim (F.toFun X.fmin) ≠ Y.dim y.1) (h₂ : Y.dim (F.toFun X.fmax) ≠ Y.dim y.1) :
    (∃ b, F.rangeStr.FLT b y) ∧ ∃ b, F.rangeStr.FLT y b := by
  obtain ⟨_, a, rfl⟩ := y
  refine ⟨⟨F.corange.toFun X.fmin, ?_⟩, ⟨F.corange.toFun X.fmax, ?_⟩⟩
  · refine Y.fLT_of_fLE_of_ne (F.frame_mono (X.fmin_fLE a)) fun e => h₁ ?_
    exact congrArg Y.dim e
  · refine Y.fLT_of_fLE_of_ne (F.frame_mono (X.fLE_fmax a)) fun e => h₂ ?_
    exact congrArg Y.dim e.symm

/-- **The image of a regular map out of an open 1-truss is open.** -/
theorem isOpen_rangeStr (hX : X.IsOpen) (hF : F.IsRegular) : F.rangeStr.IsOpen := fun y hy => by
  have hy' : Y.dim y.1 = 0 := hy
  refine F.rangeStr_between ?_ ?_
  · rw [hF _ (dim_fmin_of_isOpen hX), hy']; decide
  · rw [hF _ (dim_fmax_of_isOpen hX), hy']; decide

/-- **The image of a singular map out of a closed 1-truss is closed.** -/
theorem isClosed_rangeStr (hX : X.IsClosed) (hF : F.IsSingular) : F.rangeStr.IsClosed :=
  fun y hy => by
  have hy' : Y.dim y.1 = 1 := hy
  refine F.rangeStr_between ?_ ?_
  · rw [hF _ (dim_fmin_of_isClosed hX), hy']; decide
  · rw [hF _ (dim_fmax_of_isClosed hX), hy']; decide

/-- **Injective singular maps out of closed 1-trusses are balanced** (DD Obs. 2.3.63, closed
half; the open half is `Hom.IsRegular.isBalanced_of_injective`). -/
theorem IsSingular.isBalanced_of_injective {F : Hom X Y} (hX : X.IsClosed) (hF : F.IsSingular)
    (hinj : Function.Injective F.toFun) : F.IsBalanced := by
  refine ⟨hF, fun a ha => ?_⟩
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := hX a ha
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hb
  obtain ⟨c', hc', -⟩ := X.exists_fCov_of_fLT hb'
  have hac : a < c := lt_of_fAdj_of_dim_eq_one (Or.inr hc) ha
  have hac' : a < c' := lt_of_fAdj_of_dim_eq_one (Or.inl hc') ha
  have hc0 : X.dim c = 0 := (X.dim_of_lt hac).2
  have hc0' : X.dim c' = 0 := (X.dim_of_lt hac').2
  refine dim_eq_one_of_ne_zero fun h => ?_
  have e := hinj ((Y.eq_of_le_of_dim_eq_zero (F.face_mono hac.le) h).symm.trans
    (Y.eq_of_le_of_dim_eq_zero (F.face_mono hac'.le) h))
  subst e
  exact lt_asymm (α := X.Fr) (X.fLT_of_fCov hc) (X.fLT_of_fCov hc')

/-- **Epi–mono factorisation, open case** (DD Lemma 2.3.69 at `n = 1`): a regular map of open
1-trusses is a coarsening onto its image, which is open, followed by an embedding (an injective
regular map of open 1-trusses). -/
theorem epiMono_open (hX : X.IsOpen) (hF : F.IsRegular) :
    F.rangeStr.IsOpen ∧ F.corange.IsCoarsening ∧ F.rangeIncl.IsRegular ∧
      Function.Injective F.rangeIncl.toFun ∧ F.corange.comp F.rangeIncl = F :=
  ⟨F.isOpen_rangeStr hX hF, ⟨hF, F.corange_surjective⟩, F.rangeIncl_isBalanced.2,
    F.rangeIncl_injective, F.corange_comp_rangeIncl⟩

/-- **Epi–mono factorisation, closed case** (DD Lemma 2.3.69 at `n = 1`): a singular map of
closed 1-trusses is a degeneracy onto its image (a singular surjection of closed 1-trusses), which
is closed, followed by a face (an injective singular map of closed 1-trusses). -/
theorem epiMono_closed (hX : X.IsClosed) (hF : F.IsSingular) :
    F.rangeStr.IsClosed ∧ F.corange.IsSingular ∧ Function.Surjective F.corange.toFun ∧
      F.rangeIncl.IsSingular ∧ Function.Injective F.rangeIncl.toFun ∧
      F.corange.comp F.rangeIncl = F :=
  ⟨F.isClosed_rangeStr hX hF, hF, F.corange_surjective, F.rangeIncl_isBalanced.1,
    F.rangeIncl_injective, F.corange_comp_rangeIncl⟩

/-- An injective balanced map reflects the face order. -/
theorem le_of_map_le_of_injective {Z : OneTrussStr U} {M : Hom Z Y}
    (hinj : Function.Injective M.toFun) (hM : M.IsBalanced) {a b : U}
    (h : M.toFun a ≤ M.toFun b) : a ≤ b := by
  rcases eq_or_ne (M.toFun a) (M.toFun b) with e | e
  · exact (hinj e).le
  have hlt := lt_of_le_of_ne h e
  have ha : Z.dim a = 1 := by
    rcases fin2_eq_zero_or_one (Z.dim a) with h0 | h1
    · have := hM.1 a h0; rw [(Y.dim_of_lt hlt).1] at this; exact absurd this (by decide)
    · exact h1
  have hadj : Y.FAdj (M.toFun a) (M.toFun b) := (Y.lt_or_gt_iff_fAdj _ _).1 (Or.inl hlt)
  refine (Z.lt_iff.2 ⟨?_, ha⟩).le
  have hne : a ≠ b := fun h => e (congrArg M.toFun h)
  rcases hadj with hc | hc
  · have hab : Z.FLT a b := fLT_of_map_fLT (Y.fLT_of_fCov hc)
    refine Or.inl ⟨hab, fun c hac hcb => ?_⟩
    have h₁ : Y.FLT (M.toFun a) (M.toFun c) :=
      Y.fLT_of_fLE_of_ne (M.frame_mono (Z.fLE_of_fLT hac))
        fun h => (lt_irrefl (α := Z.Fr) a) (by rw [hinj h] at hac ⊢; exact hac)
    have h₂ : Y.FLT (M.toFun c) (M.toFun b) :=
      Y.fLT_of_fLE_of_ne (M.frame_mono (Z.fLE_of_fLT hcb))
        fun h => (lt_irrefl (α := Z.Fr) c) (by rw [hinj h] at hcb ⊢; exact hcb)
    exact hc.2 h₁ h₂
  · have hab : Z.FLT b a := fLT_of_map_fLT (Y.fLT_of_fCov hc)
    refine Or.inr ⟨hab, fun c hac hcb => ?_⟩
    have h₁ : Y.FLT (M.toFun b) (M.toFun c) :=
      Y.fLT_of_fLE_of_ne (M.frame_mono (Z.fLE_of_fLT hac))
        fun h => (lt_irrefl (α := Z.Fr) b) (by rw [hinj h] at hac ⊢; exact hac)
    have h₂ : Y.FLT (M.toFun c) (M.toFun a) :=
      Y.fLT_of_fLE_of_ne (M.frame_mono (Z.fLE_of_fLT hcb))
        fun h => (lt_irrefl (α := Z.Fr) c) (by rw [hinj h] at hcb ⊢; exact hcb)
    exact hc.2 h₁ h₂

/-- **Uniqueness of the factorisation**: if `F = E ⨾ M` with `E` surjective and `M` injective
and balanced, the middle 1-truss is uniquely isomorphic to the image of `F`, by an isomorphism
`e` with `e ∘ E = corange F` and `rangeIncl F ∘ e = M`. -/
theorem existsUnique_iso_of_factor {Z : OneTrussStr U} (E : Hom X Z) (M : Hom Z Y)
    (hE : Function.Surjective E.toFun) (hinj : Function.Injective M.toFun) (hM : M.IsBalanced)
    (hF : E.comp M = F) :
    ∃! e : Z.Iso F.rangeStr, (∀ z, (e.toOrderIso z).1 = M.toFun z) ∧
      ∀ a, e.toOrderIso (E.toFun a) = F.corange.toFun a := by
  subst hF
  have hmem : ∀ z, M.toFun z ∈ Set.range (E.comp M).toFun := fun z => by
    obtain ⟨a, rfl⟩ := hE z
    exact ⟨a, rfl⟩
  let f : U → Set.range (E.comp M).toFun := fun z => ⟨M.toFun z, hmem z⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun z z' h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, a, rfl⟩
    exact ⟨E.toFun a, rfl⟩
  let e : Z.Iso (E.comp M).rangeStr :=
    { toOrderIso :=
        { toEquiv := Equiv.ofBijective f hbij
          map_rel_iff' := fun {a b} =>
            ⟨fun h => le_of_map_le_of_injective hinj hM h, fun h => M.face_mono h⟩ }
      frame_iff := fun a b => by
        change Y.FLE (M.toFun a) (M.toFun b) ↔ Z.FLE a b
        refine ⟨fun h => ?_, fun h => M.frame_mono h⟩
        rcases eq_or_ne (M.toFun a) (M.toFun b) with e | e
        · rw [hinj e]; exact Z.fLE_refl b
        · exact Z.fLE_of_fLT (fLT_of_map_fLT (Y.fLT_of_fLE_of_ne h e))
      dim_eq := fun z => by
        change Y.dim (M.toFun z) = Z.dim z
        rcases fin2_eq_zero_or_one (Z.dim z) with h | h
        · rw [h]; exact hM.1 z h
        · rw [h]; exact hM.2 z h }
  exact ⟨e, ⟨fun _ => rfl, fun _ => rfl⟩, fun e' _ => Iso.ext' _ _⟩

end Hom

end OneTrussStr

end FCT.Truss
