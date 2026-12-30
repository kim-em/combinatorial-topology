module

public import FCT.ManifoldDiagram.CompletionCons
public import FCT.Tangle.CurveBoundary

/-!
# Local braces of cubical completions

For a fibrewise-open tower `A` and a cell `z` of its cubical completion `Ā` (Wei, Constr. 3.4;
MD arXiv:2208.13758, Defn. 2.2.19), compare the local brace of `Ā` at `z` with the local brace of
`A` at the retraction `x = retr z`.  This is the local input for MD Obs. 2.2.24 (2) (the
completion of an open combinatorial manifold diagram is a compact one) at the new cells.

* **`Bundle.stageRetrBrace`**, **`Bundle.isCoarsening_stageRetrBrace`**: on one completed stage,
  the retraction restricts to a coarsening of the local brace of `z` onto the local brace of
  `retr z`, over the restricted retraction of the base.
* `Bundle.stageRetrBrace_fib_injective`: at an old top cell it is fibrewise injective (the fibres
  of the brace are the old columns, pulled back along the retraction);
  **`Bundle.isHalfOpen_stage_restrict_lft`**, `_rgt`: at a new end the brace bundle is half-open,
  every fibre the 1-truss `s r` (or `r s`): the new end and the frame-extreme old element
  (`Bundle.le_lft_iff`).  So, level by level, the local brace of `Ā` at `z` is the local brace of
  `A` at `retr z` with a half-open level in place of each level at which `z` is a new end; at
  such a level `retr z` is regular, its columns are single regular elements.
* **`STower.isCoarsening_completion_localBraceOver`**, **`LSTower.completionBraceRetr`**: the
  retraction of the completion restricts to a labelled coarsening of local braces,
  `Ā^{≤ z} → A^{≤ retr z}`, over the same base `Iic (proj z)`.  Its poset-level shadow is
  `STower.exists_iicCube` (`Iic z ≃o Iic (retr z) × (Fin k → Bool)`).

A remark on the plan of Session 37: the local brace of `Ā` at `z` is in general **not** the local
brace of the completion of `L = A^{≤ retr z}` at any cell.  Completing `L` adds new ends to every
column with a regular end, also where that end is not an end of the fibre of `A`; at the apex of a
birth (a 0-stratum over which a column `{r}` appears in the neighbouring fibre) the completion of
`L` has three cells over that fibre where `Ā` has one.  The new levels have to be completed one
by one, as above.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

open OneTrussStr OneTrussStr.Cpl

universe u u₁ v₁

namespace Bundle

variable {E F C : Type u} [PartialOrder E] [PartialOrder F] [PartialOrder C] (p : Bundle E F)
  (r : C →o E)

/-- The base of the brace of `z` maps to the base of the brace of `retr z`. -/
lemma stage_proj_le_of_stageRetr {z : (p.pullback r).CplTot} {x : F} (hx : p.stageRetr r z = x) :
    r ((p.stage r).proj z) ≤ p.proj x :=
  ((p.proj_stageRetr z).symm.trans (congrArg p.proj hx)).le

/-- **The retraction of a completed stage on local braces**: it restricts to the local brace of
`z`, onto the local brace of `x = retr z`, over the restricted retraction of the base. -/
def stageRetrBrace (z : (p.pullback r).CplTot) {x : F} (hx : p.stageRetr r z = x) :
    HomOver ((p.stage r).restrict z) (p.restrict x)
      (r.restrictIic ((p.stage r).proj z) (p.proj x) (p.stage_proj_le_of_stageRetr r hx)) where
  toFun := (p.stageRetr r).restrictIic z x hx.le
  proj_toFun e := Subtype.ext (p.proj_stageRetr e.1)
  frame_mono _ _ _ h := stageRetr_fLE p h

variable {p r}

/-- Regular cells of a completed stage retract to regular cells. -/
lemma dim_stageRetr {e : (p.pullback r).CplTot} (he : (p.stage r).dim e = 1) :
    p.dim (p.stageRetr r e) = 1 := by
  obtain ⟨⟨c, pt⟩, hv⟩ := e
  cases pt with
  | lft =>
    have h0 : (p.stage r).dim ⟨(c, .lft), hv⟩ = 0 := rfl
    exact absurd (h0.symm.trans he) (by decide)
  | old g =>
    change g.1.1 = c at hv
    subst hv
    change (p.stage r).dim ((p.pullback r).cplIncl g) = 1 at he
    rw [stage_dim_cplIncl] at he
    exact he
  | rgt =>
    have h0 : (p.stage r).dim ⟨(c, .rgt), hv⟩ = 0 := rfl
    exact absurd (h0.symm.trans he) (by decide)

/-- **An old cell lies below `z`** if its base point lies below that of `z` and its old part
below the retraction of `z`. -/
lemma cplIncl_le_of_le_stageRetr (hO : ∀ x, (p.fibre x).IsOpen) {z : (p.pullback r).CplTot}
    {g : PullTotal p r} (h₁ : g.1.1 ≤ (p.stage r).proj z) (h₂ : g.1.2 ≤ p.stageRetr r z) :
    (p.pullback r).cplIncl g ≤ z := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  cases pt with
  | lft =>
    have hf : p.IsFirst g.1.2 :=
      ((le_isFirst_iff hO (stageRetr_isFirst r (z := ⟨(c, .lft), hv⟩) rfl)).1 h₂).2
    exact ((le_lft_iff hO' hv _).2 ⟨h₁, Or.inr ⟨g, rfl, (pullback_isFirst_iff g).2 hf⟩⟩)
  | old g' =>
    change g'.1.1 = c at hv
    subst hv
    exact (p.pullback r).cplIncl.monotone ⟨h₁, h₂⟩
  | rgt =>
    have hf : p.IsLast g.1.2 :=
      ((le_isLast_iff hO (stageRetr_isLast r (z := ⟨(c, .rgt), hv⟩) rfl)).1 h₂).2
    exact ((le_rgt_iff hO' hv _).2 ⟨h₁, Or.inr ⟨g, rfl, (pullback_isLast_iff g).2 hf⟩⟩)

/-- **The retraction of a completed stage restricts to a coarsening of local braces.** -/
theorem isCoarsening_stageRetrBrace (hO : ∀ x, (p.fibre x).IsOpen) (z : (p.pullback r).CplTot)
    {x : F} (hx : p.stageRetr r z = x) : (stageRetrBrace p r z hx).IsCoarsening := by
  rw [HomOver.isCoarsening_iff']
  refine ⟨fun e he => dim_stageRetr he, fun y t ht => ?_⟩
  have ht' : r y.1 = p.proj t.1 := (congrArg Subtype.val ht).symm
  let g : PullTotal p r := ⟨(y.1, t.1), ht'⟩
  have hle : (p.pullback r).cplIncl g ≤ z :=
    cplIncl_le_of_le_stageRetr hO y.2 (t.2.trans_eq hx.symm)
  exact ⟨⟨_, hle⟩, rfl, rfl⟩

/-- Below an old cell of a completed stage of a bundle with open fibres lie only old cells. -/
lemma exists_cplIncl_of_le (hO : ∀ x, (p.fibre x).IsOpen) {e : (p.pullback r).CplTot}
    {g : PullTotal p r} (h : e ≤ (p.pullback r).cplIncl g) :
    ∃ g', (p.pullback r).cplIncl g' = e :=
  (p.pullback r).isLowerSet_range_cplIncl (fun _ => (isOpen_ofOrderIso _).2 (hO _)) h ⟨g, rfl⟩

/-- **At an old cell the retraction of local braces is fibrewise injective**: the fibres of the
brace of `z` are old columns, the columns of `retr z` pulled back along the retraction. -/
theorem stageRetrBrace_fib_injective (hO : ∀ x, (p.fibre x).IsOpen) {g : PullTotal p r}
    {x : F} (hx : p.stageRetr r ((p.pullback r).cplIncl g) = x)
    (y : Set.Iic ((p.stage r).proj ((p.pullback r).cplIncl g))) :
    Function.Injective ((stageRetrBrace p r _ hx).fib y).toFun := by
  rintro ⟨⟨s, hs⟩, hsy⟩ ⟨⟨t, ht⟩, hty⟩ h
  obtain ⟨gs, rfl⟩ := exists_cplIncl_of_le hO hs
  obtain ⟨gt, rfl⟩ := exists_cplIncl_of_le hO ht
  have h₁ : gs.1.1 = gt.1.1 :=
    (congrArg Subtype.val hsy).trans (congrArg Subtype.val hty).symm
  have h₂ : gs.1.2 = gt.1.2 := congrArg (fun w => w.1.1) h
  have : gs = gt := Subtype.ext (Prod.ext h₁ h₂)
  subst this
  rfl

/-! ### Half-open levels at new ends -/

/-- The cells of the brace fibre at a new left end, read in the completed fibre: the new left end
and the frame-first old element. -/
lemma brace_lft_cases (hO : ∀ x, (p.fibre x).IsOpen) {c : C}
    (hv : (p.pullback r).CplValid c .lft)
    {y : Set.Iic ((p.stage r).proj ((p.pullback r).mkCpl c .lft hv))}
    (a : {a : Set.Iic ((p.pullback r).mkCpl c .lft hv) //
      ((p.stage r).restrict _).proj a = y}) :
    (∃ h, toCpl a.1.1 y.1 (congrArg Subtype.val a.2) = .lft h) ∨
      ∃ f, toCpl a.1.1 y.1 (congrArg Subtype.val a.2) = .old f ∧
        ∀ t, ((p.pullback r).fibre y.1).FLE f t := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨⟨⟨⟨c', pt⟩, hv'⟩, hle⟩, hy⟩ := a
  have hc : c' = y.1 := congrArg Subtype.val hy
  subst hc
  obtain ⟨-, h | ⟨f, hf, hf'⟩⟩ := (le_lft_iff hO' hv _).1 hle
  · change pt = .lft at h
    subst h
    exact .inl ⟨hv', rfl⟩
  · change pt = .old f at hf
    subst hf
    exact .inr ⟨⟨f, hv'⟩, rfl, (isFirst_iff_of_eq hv').1 hf'⟩

/-- **At a new left end the brace bundle is half-open** (``s r``): over every cell below the base
point, the new left end and the frame-first old element. -/
theorem isHalfOpen_stage_restrict_lft (hO : ∀ x, (p.fibre x).IsOpen) {c : C}
    (hv : (p.pullback r).CplValid c .lft) :
    ((p.stage r).restrict ((p.pullback r).mkCpl c .lft hv)).IsHalfOpen 0 := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  intro y
  set X := ((p.stage r).restrict ((p.pullback r).mkCpl c .lft hv)).fibre y
  set Y := ((p.pullback r).fibre y.1)
  let κ : {a : Set.Iic ((p.pullback r).mkCpl c .lft hv) //
      ((p.stage r).restrict _).proj a = y} → Y.Cpl :=
    fun a => toCpl a.1.1 y.1 (congrArg Subtype.val a.2)
  have hdim : ∀ a, X.dim a = Y.cpl.dim (κ a) := fun _ => rfl
  have hfle : ∀ a b, X.FLE a b ↔ Y.cpl.FLE (κ a) (κ b) := fun _ _ => Iff.rfl
  have hκ : Function.Injective κ := fun a b h =>
    Subtype.ext (Subtype.ext (toCpl_injective _ _ h))
  have hcases : ∀ a, (∃ h, κ a = .lft h) ∨ ∃ f, κ a = .old f ∧ ∀ t, Y.FLE f t :=
    brace_lft_cases hO hv (y := y)
  have hd0 : ∀ a h, κ a = .lft h → X.dim a = 0 := fun a h e => by rw [hdim, e]; rfl
  have hd1 : ∀ a f, κ a = .old f → (∀ t, Y.FLE f t) → X.dim a = 1 := fun a f e hf => by
    rw [hdim, e, cpl_dim_old]; exact Cpl.dim_of_fmin (((isOpen_iff _).1 (hO' _)).1) hf
  have hinj : ∀ a b, X.dim a = X.dim b → a = b := by
    intro a b hab
    apply hκ
    rcases hcases a with ⟨h, ha⟩ | ⟨f, ha, hf⟩ <;> rcases hcases b with ⟨h', hb⟩ | ⟨f', hb, hf'⟩
    · rw [ha, hb]
    · exact absurd ((hd0 a h ha).symm.trans (hab.trans (hd1 b f' hb hf'))) (by decide)
    · exact absurd ((hd1 a f ha hf).symm.trans (hab.trans (hd0 b h' hb))) (by decide)
    · rw [ha, hb, eq_fmin hf, eq_fmin hf']
  have hsurj : ∀ δ : Fin 2, ∃ a, X.dim a = δ := by
    intro δ
    rcases OneTrussStr.fin2_eq_zero_or_one δ with rfl | rfl
    · have hl : (p.pullback r).CplValid y.1 .lft := ((isOpen_iff _).1 (hO' y.1)).1
      have hle : (p.pullback r).mkCpl y.1 .lft hl ≤ (p.pullback r).mkCpl c .lft hv :=
        (le_lft_iff hO' hv _).2 ⟨y.2, Or.inl rfl⟩
      exact ⟨⟨⟨_, hle⟩, rfl⟩, rfl⟩
    · obtain ⟨f, hf, hfe⟩ := exists_isFirst (p.pullback r) y.1
      have hle : (p.pullback r).cplIncl f ≤ (p.pullback r).mkCpl c .lft hv :=
        (le_lft_iff hO' hv _).2 ⟨(le_of_eq hf).trans y.2, Or.inr ⟨f, rfl, hfe⟩⟩
      refine ⟨⟨⟨_, hle⟩, Subtype.ext hf⟩, hd1 _ ⟨f, hf⟩ (toCpl_cplIncl (p.pullback r) f hf) ?_⟩
      exact (isFirst_iff_of_eq hf).1 hfe
  let e : {a : Set.Iic ((p.pullback r).mkCpl c .lft hv) //
      ((p.stage r).restrict _).proj a = y} ≃ ULift.{u} (Coord 2 0) :=
    Equiv.ofBijective (fun a => HalfTruss.ofDim 0 (X.dim a))
      ⟨fun a b h => hinj a b (by simpa using congrArg (halfTruss.{u} 0).dim h), fun w => by
        obtain ⟨a, ha⟩ := hsurj ((halfTruss.{u} 0).dim w)
        exact ⟨a, by change HalfTruss.ofDim 0 (X.dim a) = w; rw [ha, HalfTruss.ofDim_dim]⟩⟩
  refine ⟨OneTrussStr.Iso.ofEquiv e (fun a b => ?_) (fun a => HalfTruss.dim_ofDim _)⟩
  change (halfTruss.{u} 0).FLE (HalfTruss.ofDim 0 (X.dim a)) (HalfTruss.ofDim 0 (X.dim b)) ↔ _
  rw [HalfTruss.fLE_iff, HalfTruss.dim_ofDim, HalfTruss.dim_ofDim, hfle]
  rcases hcases a with ⟨h, ha⟩ | ⟨f, ha, hf⟩ <;> rcases hcases b with ⟨h', hb⟩ | ⟨f', hb, hf'⟩
  · exact iff_of_true (.inr (hd0 a h ha)) (by rw [ha]; exact fLE_lft)
  · exact iff_of_true (.inr (hd0 a h ha)) (by rw [ha]; exact fLE_lft)
  · refine iff_of_false ?_ (by rw [ha, hb]; exact not_fLE_old_lft)
    rw [hd1 a f ha hf, hd0 b h' hb]
    decide
  · refine iff_of_true (.inl (by rw [hd1 a f ha hf, hd1 b f' hb hf'])) ?_
    rw [ha, hb, eq_fmin hf, eq_fmin hf']
    exact Y.cpl.fLE_refl _

/-- The cells of the brace fibre at a new right end, read in the completed fibre: the new right end
and the frame-last old element. -/
lemma brace_rgt_cases (hO : ∀ x, (p.fibre x).IsOpen) {c : C}
    (hv : (p.pullback r).CplValid c .rgt)
    {y : Set.Iic ((p.stage r).proj ((p.pullback r).mkCpl c .rgt hv))}
    (a : {a : Set.Iic ((p.pullback r).mkCpl c .rgt hv) //
      ((p.stage r).restrict _).proj a = y}) :
    (∃ h, toCpl a.1.1 y.1 (congrArg Subtype.val a.2) = .rgt h) ∨
      ∃ f, toCpl a.1.1 y.1 (congrArg Subtype.val a.2) = .old f ∧
        ∀ t, ((p.pullback r).fibre y.1).FLE t f := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  obtain ⟨⟨⟨⟨c', pt⟩, hv'⟩, hle⟩, hy⟩ := a
  have hc : c' = y.1 := congrArg Subtype.val hy
  subst hc
  obtain ⟨-, h | ⟨f, hf, hf'⟩⟩ := (le_rgt_iff hO' hv _).1 hle
  · change pt = .rgt at h
    subst h
    exact .inl ⟨hv', rfl⟩
  · change pt = .old f at hf
    subst hf
    exact .inr ⟨⟨f, hv'⟩, rfl, (isLast_iff_of_eq hv').1 hf'⟩

/-- **At a new right end the brace bundle is half-open** (``r s``): over every cell below the base
point, the new right end and the frame-last old element. -/
theorem isHalfOpen_stage_restrict_rgt (hO : ∀ x, (p.fibre x).IsOpen) {c : C}
    (hv : (p.pullback r).CplValid c .rgt) :
    ((p.stage r).restrict ((p.pullback r).mkCpl c .rgt hv)).IsHalfOpen 1 := by
  have hO' : ∀ c, ((p.pullback r).fibre c).IsOpen := fun c => (isOpen_ofOrderIso _).2 (hO _)
  intro y
  set X := ((p.stage r).restrict ((p.pullback r).mkCpl c .rgt hv)).fibre y
  set Y := ((p.pullback r).fibre y.1)
  let κ : {a : Set.Iic ((p.pullback r).mkCpl c .rgt hv) //
      ((p.stage r).restrict _).proj a = y} → Y.Cpl :=
    fun a => toCpl a.1.1 y.1 (congrArg Subtype.val a.2)
  have hdim : ∀ a, X.dim a = Y.cpl.dim (κ a) := fun _ => rfl
  have hfle : ∀ a b, X.FLE a b ↔ Y.cpl.FLE (κ a) (κ b) := fun _ _ => Iff.rfl
  have hκ : Function.Injective κ := fun a b h =>
    Subtype.ext (Subtype.ext (toCpl_injective _ _ h))
  have hcases : ∀ a, (∃ h, κ a = .rgt h) ∨ ∃ f, κ a = .old f ∧ ∀ t, Y.FLE t f :=
    brace_rgt_cases hO hv (y := y)
  have hd0 : ∀ a h, κ a = .rgt h → X.dim a = 0 := fun a h e => by rw [hdim, e]; rfl
  have hd1 : ∀ a f, κ a = .old f → (∀ t, Y.FLE t f) → X.dim a = 1 := fun a f e hf => by
    rw [hdim, e, cpl_dim_old]; exact Cpl.dim_of_fmax (((isOpen_iff _).1 (hO' _)).2) hf
  have hinj : ∀ a b, X.dim a = X.dim b → a = b := by
    intro a b hab
    apply hκ
    rcases hcases a with ⟨h, ha⟩ | ⟨f, ha, hf⟩ <;> rcases hcases b with ⟨h', hb⟩ | ⟨f', hb, hf'⟩
    · rw [ha, hb]
    · exact absurd ((hd0 a h ha).symm.trans (hab.trans (hd1 b f' hb hf'))) (by decide)
    · exact absurd ((hd1 a f ha hf).symm.trans (hab.trans (hd0 b h' hb))) (by decide)
    · rw [ha, hb, eq_fmax hf, eq_fmax hf']
  have hsurj : ∀ δ : Fin 2, ∃ a, X.dim a = δ := by
    intro δ
    rcases OneTrussStr.fin2_eq_zero_or_one δ with rfl | rfl
    · have hl : (p.pullback r).CplValid y.1 .rgt := ((isOpen_iff _).1 (hO' y.1)).2
      have hle : (p.pullback r).mkCpl y.1 .rgt hl ≤ (p.pullback r).mkCpl c .rgt hv :=
        (le_rgt_iff hO' hv _).2 ⟨y.2, Or.inl rfl⟩
      exact ⟨⟨⟨_, hle⟩, rfl⟩, rfl⟩
    · obtain ⟨f, hf, hfe⟩ := exists_isLast (p.pullback r) y.1
      have hle : (p.pullback r).cplIncl f ≤ (p.pullback r).mkCpl c .rgt hv :=
        (le_rgt_iff hO' hv _).2 ⟨(le_of_eq hf).trans y.2, Or.inr ⟨f, rfl, hfe⟩⟩
      refine ⟨⟨⟨_, hle⟩, Subtype.ext hf⟩, hd1 _ ⟨f, hf⟩ (toCpl_cplIncl (p.pullback r) f hf) ?_⟩
      exact (isLast_iff_of_eq hf).1 hfe
  let e : {a : Set.Iic ((p.pullback r).mkCpl c .rgt hv) //
      ((p.stage r).restrict _).proj a = y} ≃ ULift.{u} (Coord 2 1) :=
    Equiv.ofBijective (fun a => HalfTruss.ofDim 1 (X.dim a))
      ⟨fun a b h => hinj a b (by simpa using congrArg (halfTruss.{u} 1).dim h), fun w => by
        obtain ⟨a, ha⟩ := hsurj ((halfTruss.{u} 1).dim w)
        exact ⟨a, by change HalfTruss.ofDim 1 (X.dim a) = w; rw [ha, HalfTruss.ofDim_dim]⟩⟩
  refine ⟨OneTrussStr.Iso.ofEquiv e (fun a b => ?_) (fun a => HalfTruss.dim_ofDim _)⟩
  change (halfTruss.{u} 1).FLE (HalfTruss.ofDim 1 (X.dim a)) (HalfTruss.ofDim 1 (X.dim b)) ↔ _
  rw [HalfTruss.fLE_iff, HalfTruss.dim_ofDim, HalfTruss.dim_ofDim, hfle]
  rcases hcases a with ⟨h, ha⟩ | ⟨f, ha, hf⟩ <;> rcases hcases b with ⟨h', hb⟩ | ⟨f', hb, hf'⟩
  · exact iff_of_true (.inl (by rw [hd0 a h ha, hd0 b h' hb])) (by rw [ha, hb]; exact fLE_rgt)
  · refine iff_of_false ?_ (by rw [ha, hb]; exact not_fLE_rgt_old)
    rw [hd0 a h ha, hd1 b f' hb hf']
    decide
  · exact iff_of_true (.inr (hd1 a f ha hf)) (by rw [hb]; exact fLE_rgt)
  · refine iff_of_true (.inl (by rw [hd1 a f ha hf, hd1 b f' hb hf'])) ?_
    rw [ha, hb, eq_fmax hf, eq_fmax hf']
    exact Y.cpl.fLE_refl _

end Bundle

/-! ### Towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **The retraction of the completion restricts to a coarsening of local braces**: for a
fibrewise-open tower `T` and a cell `z` of its completion, the local brace of `z` coarsens onto the
local brace of `x = retr z` in `T`, over the same base `Iic b`, by the retraction.  At each level
it is fibrewise injective where `z` is old (`Bundle.stageRetrBrace_fib_injective`) and collapses a
half-open level where `z` is a new end (`Bundle.isHalfOpen_stage_restrict_lft`, `_rgt`). -/
theorem isCoarsening_completion_localBraceOver : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F),
    T.IsFibOpen → ∀ (z : T.completion.top) (x : F) (hx : T.completion.retr z = x) (b : B)
      (hb : T.completion.tower.proj z = b) (hb' : T.proj x = b),
      (T.completion.tower.localBraceOver z b hb).IsCoarsening (T.localBraceOver x b hb')
        (T.completion.retr.restrictIic z x hx.le)
  | 0, _, base, _, z, x, hx, b, hb, hb' => by
    change z = x at hx
    change z = b at hb
    subst hx hb
    exact OrderHom.ext _ _ rfl
  | _ + 1, _, snoc T p, hT, z, x, hx, b, hb, hb' => by
    obtain ⟨hT, hO⟩ := hT
    have hx' : T.completion.retr ((p.stage T.completion.retr).proj z) = p.proj x :=
      (p.proj_stageRetr z).symm.trans (congrArg p.proj hx)
    exact ⟨_, isCoarsening_completion_localBraceOver T hT _ _ hx' b hb hb',
      Bundle.stageRetrBrace p T.completion.retr z hx, rfl,
      Bundle.isCoarsening_stageRetrBrace hO z hx⟩

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {D : Type u₁} [Category.{v₁} D]

/-- **The retraction on local braces of the completion**, a labelled coarsening
`Ā^{≤ z} → A^{≤ retr z}` over the base `Iic (proj z)` (labels of the completion are pulled back
along the retraction). -/
def completionBraceRetr (A : LSTower B n D) (hO : A.tower.IsFibOpen) (z : A.completion.top) :
    Coarsening (A.completion.localBraceOver z _ rfl)
      (A.localBraceOver (A.tower.completion.retr z) _ (A.tower.proj_completion_retr z)) where
  toFun := A.tower.completion.retr.restrictIic z _ le_rfl
  isCoarsening := STower.isCoarsening_completion_localBraceOver A.tower hO z _ rfl _ rfl _
  label := OrderHom.restrictIic_functor_comp A.tower.completion.retr z _ le_rfl A.label

@[simp] lemma completionBraceRetr_apex (A : LSTower B n D) (hO : A.tower.IsFibOpen)
    (z : A.completion.top) :
    (A.completionBraceRetr hO z).toFun (A.completion.apex z) = A.apex (A.tower.completion.retr z) :=
  rfl

end LSTower

end FCT.Truss
