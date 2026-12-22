module

public import FCT.Tangle.ConeNormal

/-!
# The slab cover of the torus movie (Wei's thesis Ex 4.33)

The CMD condition of the torus movie is local: it is read in the four slabs of the time diagram
(TT `TorusTangle.lean` `movie_iff_critical_time_cells`, `TorusSlabs.lean`; statements only).

* **Lower embeddings through totalisation** (`LSTower.LowerEmb.mapLabel`, `exists_unLast`), and
  the left and right pieces of a pointwise concatenation in the last layer
  (`LSTower.exists_lowerEmb_concatLeft`, `exists_lowerEmb_concatRight`), with the cells they cover.
* **Transverse signatures through a lower embedding and a coarsening onto a normal tower**
  (`LSTower.tdimSig_of_lowerEmb_coarsening`): the tool for the cells of the slabs.  The CMD tests
  at one cell (`LSTower.CellGood`) pass along lower embeddings and coarsenings.
* At the time level, the factors of a join lower-embed into it (`Torus.exists_lowerEmb_joinLeft`,
  `exists_lowerEmb_joinRight`), and these lift to movie slabs (`Torus.exists_lowerEmb_slab`).
* **The slab cover** (`Torus.exists_movie_cover`): birth, padded split, padded merge and death
  lower-embed into the movie and cover it, so the movie is an `(m, 3)`-CMD exactly when its four
  slabs are (`Torus.isCMDmn_movie_iff`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Coord Zig

universe w

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ}

namespace LowerEmb

/-- Relabelling along a functor keeps labelled lower embeddings. -/
def mapLabel {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {A A' : LSTower B n C}
    (q : LowerEmb A A') : LowerEmb (A.mapLabel G) (A'.mapLabel G) where
  toFun := q.toFun
  isLowerEmb := q.isLowerEmb
  label := by
    change (q.toFun.monotone.functor ⋙ A'.label) ⋙ G = A.label ⋙ G
    rw [q.label]

/-- **Totalising the last layer keeps labelled lower embeddings**, and every cell over the range
is in the range. -/
theorem exists_unLast {C : Type w} [Category.{w} C] {X X' : LSTower B n (Zig C)}
    (q : LowerEmb X X') : ∃ q' : LowerEmb (unLast X) (unLast X'),
      ∀ w : (unLast X').top, w.base ∈ Set.range q.toFun → w ∈ Set.range q'.toFun := by
  obtain ⟨E, T, L⟩ := X
  obtain ⟨E', T', L'⟩ := X'
  obtain ⟨f, hf, hl⟩ := q
  change E →o E' at f
  change T.IsLowerEmbOver T' OrderHom.id f at hf
  change f.monotone.functor ⋙ L' = L at hl
  subst hl
  refine ⟨⟨(Bundle.ofLFunctorHomOver f (L' ⋙ Zig.incl)).toFun,
    hf.snoc _ (Bundle.isLowerEmb_ofLFunctorHomOver f (fun a b => (hf.le_iff a b).1)
      hf.isLowerSet_range _), Bundle.ofLFunctorHomOver_label f _⟩, ?_⟩
  rintro ⟨v, pt⟩ ⟨v', rfl⟩
  exact ⟨⟨v', pt⟩, rfl⟩

end LowerEmb

/-! ### Reading transverse signatures and the CMD condition cell by cell -/

/-- **Transverse signatures through a lower embedding and a coarsening onto a normal tower**:
if `y` is greatest in `P`, `q` lower-embeds `P` into `A` and `c` coarsens `P` onto a normal tower,
then the transverse signature of `q y` in `A` is the dimension signature of `c y`. -/
theorem tdimSig_of_lowerEmb_coarsening {C : Type*} [Category C] {P A D : LSTower B (n + 1) C}
    (q : LowerEmb P A) {y : P.top} (hy : IsTop y) (c : Coarsening P D) (hD : D.IsNormal) :
    A.tdimSig (q.toFun y) = D.tower.dimSig (c.toFun y) := by
  have hcy : IsTop (c.toFun y) := fun z => by
    obtain ⟨w, rfl⟩ := c.surjective z
    exact c.toFun.monotone (hy w)
  rw [q.tdimSig_map, ← c.tdimSig_map, tdimSig_eq_of_isNormal _ hD hcy]

/-- The tests of the CMD condition at one cell. -/
def CellGood (m : ℕ) (A : LSTower B n Bool) (x : A.top) : Prop :=
  IsTransversal (A.tdimSig x) ∧ (A.label.obj x = true → totalDim (A.tdimSig x) ≤ m)

theorem isCMDmn_iff_cellGood (m : ℕ) (A : LSTower B n Bool) :
    A.IsCMDmn m ↔ m < n ∧ ∀ x, A.CellGood m x :=
  ⟨fun h => ⟨h.1, fun x => ⟨h.2.1 x, h.2.2 x⟩⟩, fun h => ⟨h.1, fun x => (h.2 x).1, fun x => (h.2 x).2⟩⟩

lemma IsCMDmn.cellGood {m : ℕ} {A : LSTower B n Bool} (h : A.IsCMDmn m) (x : A.top) :
    A.CellGood m x :=
  ⟨h.2.1 x, h.2.2 x⟩

lemma cellGood_of_unmarked {m : ℕ} (A : LSTower B n Bool) {x : A.top}
    (hx : A.label.obj x = false) : A.CellGood m x :=
  ⟨isTransversal_tdimSig_of_unmarked A hx, fun h => absurd (hx.symm.trans h) Bool.false_ne_true⟩

lemma cellGood_of_tdimSig {m : ℕ} (A : LSTower B n Bool) {x : A.top} {s : Fin n → Fin 2}
    (hs : A.tdimSig x = s) (ht : IsTransversal s) (hm : totalDim s ≤ m) : A.CellGood m x :=
  ⟨hs ▸ ht, fun _ => hs ▸ hm⟩

lemma LowerEmb.cellGood_iff {m : ℕ} {A A' : LSTower B n Bool} (q : LowerEmb A A') (x : A.top) :
    A'.CellGood m (q.toFun x) ↔ A.CellGood m x := by
  unfold CellGood
  rw [q.tdimSig_map, q.label_obj]

lemma Coarsening.cellGood_iff {m : ℕ} {A D : LSTower B n Bool} (c : Coarsening A D) (x : A.top) :
    D.CellGood m (c.toFun x) ↔ A.CellGood m x := by
  unfold CellGood
  rw [c.tdimSig_map, c.label_obj]

/-! ### Lower embeddings of the pieces of a pointwise concatenation -/

variable {E : PartOrd.{0}} {D : Type w} [Category.{w} D]

/-- **The left piece of a pointwise concatenation in the last layer** lower-embeds into the
totalisation, and covers the cells whose position is at most the seam. -/
theorem exists_lowerEmb_concatLeft (T : STower B n E) (F G : E ⥤ Zig D)
    (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) (M : E ⥤ Zig D) (hM : concatFunctor F G agree = M) :
    ∃ q : LowerEmb (unLast ⟨E, T, F⟩) (unLast ⟨E, T, M⟩),
      ∀ w : (unLast ⟨E, T, M⟩).top, w.pt.idx.val ≤ 2 * (F.obj w.base).len →
        ∃ y, q.toFun y = w ∧ y.pt.idx.val = w.pt.idx.val := by
  subst hM
  refine ⟨⟨(Bundle.concatLeftHom F G agree).toFun,
    (STower.IsLowerEmbOver.refl T).snoc _ (Bundle.isLowerEmb_concatLeftHom F G agree),
    Bundle.concatLeftHom_label F G agree⟩, ?_⟩
  rintro ⟨e, c⟩ h
  exact ⟨⟨e, leftPos c h⟩, congrArg (Bundle.Total.mk e) (Open.ext_iff'.2 rfl), rfl⟩

/-- **The right piece of a pointwise concatenation in the last layer** lower-embeds into the
totalisation, and covers the cells whose position is at least the seam. -/
theorem exists_lowerEmb_concatRight (T : STower B n E) (F G : E ⥤ Zig D)
    (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) (M : E ⥤ Zig D) (hM : concatFunctor F G agree = M) :
    ∃ q : LowerEmb (unLast ⟨E, T, G⟩) (unLast ⟨E, T, M⟩),
      ∀ w : (unLast ⟨E, T, M⟩).top, 2 * (F.obj w.base).len ≤ w.pt.idx.val →
        ∃ y, q.toFun y = w ∧ y.pt.idx.val + 2 * (F.obj w.base).len = w.pt.idx.val := by
  subst hM
  refine ⟨⟨(Bundle.concatRightHom F G agree).toFun,
    (STower.IsLowerEmbOver.refl T).snoc _ (Bundle.isLowerEmb_concatRightHom F G agree),
    Bundle.concatRightHom_label F G agree⟩, ?_⟩
  rintro ⟨e, c⟩ h
  exact ⟨⟨e, rightPos c h⟩, congrArg (Bundle.Total.mk e) (Open.ext_iff'.2 (Nat.sub_add_cancel h)),
    Nat.sub_add_cancel h⟩

end LSTower

/-! ### The time-level join embeddings -/

namespace Torus

open LSTower

variable {D : Cat.{0, 0}} {s t u : D}

lemma concatFunctor_const (X : Ends s t) (Y : Ends t u) (agree) :
    concatFunctor ((Functor.const pointPoset.{0}).obj X ⋙ Ends.forget s t)
      ((Functor.const pointPoset.{0}).obj Y ⋙ Ends.forget t u) agree =
      (Functor.const pointPoset.{0}).obj (X.join Y) ⋙ Ends.forget s u :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
    refine (splice_id (C := D) (X := X.zig) (Y := Y.zig) _).trans ?_
    show _ = eqToHom _ ≫ 𝟙 (X.join Y).zig ≫ eqToHom _
    rw [Category.id_comp]
    exact (eqToHom_trans (C := Zig D) _ _).symm

lemma agree_const (X : Ends s t) (Y : Ends t u) :
    (Functor.const pointPoset.{0}).obj X ⋙ Ends.forget s t ⋙ Zig.topEnd =
      ((Functor.const pointPoset.{0}).obj Y ⋙ Ends.forget t u) ⋙ Zig.botEnd :=
  (Ends.comp_forget_topEnd _).trans (Ends.comp_forget_botEnd _).symm

/-- **The left factor of a join** lower-embeds into the join at the time level. -/
theorem exists_lowerEmb_joinLeft (X : Ends s t) (Y : Ends t u) :
    ∃ q : LowerEmb (timeTower X) (timeTower (X.join Y)),
      ∀ w : (timeTower (X.join Y)).top, w.pt.idx.val ≤ 2 * X.zig.len →
        ∃ y, q.toFun y = w ∧ y.pt.idx.val = w.pt.idx.val :=
  exists_lowerEmb_concatLeft STower.base _ _ (agree_const X Y) _ (concatFunctor_const X Y _)

/-- **The right factor of a join** lower-embeds into the join at the time level. -/
theorem exists_lowerEmb_joinRight (X : Ends s t) (Y : Ends t u) :
    ∃ q : LowerEmb (timeTower Y) (timeTower (X.join Y)),
      ∀ w : (timeTower (X.join Y)).top, 2 * X.zig.len ≤ w.pt.idx.val →
        ∃ y, q.toFun y = w ∧ y.pt.idx.val + 2 * X.zig.len = w.pt.idx.val :=
  exists_lowerEmb_concatRight STower.base _ _ (agree_const X Y) _ (concatFunctor_const X Y _)

/-- **Lower embeddings of time towers lift to movie slabs**, and cover the cells over their
range. -/
theorem exists_lowerEmb_slab {j k : ℕ} {s t s' t' : Lvl2 j k} {X : Ends s t} {X' : Ends s' t'}
    (q : LowerEmb (timeTower X) (timeTower X')) :
    ∃ q' : LowerEmb (Boundary.tower (slabBoundary s t) X) (Boundary.tower (slabBoundary s' t') X'),
      ∀ w : (Boundary.tower (slabBoundary s' t') X').top, w.base.base ∈ Set.range q.toFun →
        w ∈ Set.range q'.toFun := by
  obtain ⟨q₁, h₁⟩ := (q.mapLabel (Ends.forget (mi j) (mi k))).exists_unLast
  obtain ⟨q₂, h₂⟩ := (q₁.mapLabel (Ends.forget false false)).exists_unLast
  exact ⟨q₂, fun w hw => h₂ w (h₁ _ hw)⟩

/-- A time-level piece of a time diagram: a lower embedding covering the cells at positions
`2 i` to `2 i + 2 l`, the preimage of the position `c` being at `c - 2 i`. -/
def TimePiece {s t s' t' : D} (X : Ends s t) (X' : Ends s' t') (i : ℕ) : Prop :=
  ∃ q : LowerEmb (timeTower X) (timeTower X'), ∀ w : (timeTower X').top,
    2 * i ≤ w.pt.idx.val → w.pt.idx.val ≤ 2 * i + 2 * X.zig.len →
      ∃ y, q.toFun y = w ∧ y.pt.idx.val + 2 * i = w.pt.idx.val

lemma TimePiece.joinLeft {s t s' t' u' : D} {X : Ends s t} {X' : Ends s' t'} {i : ℕ}
    (h : TimePiece X X' i) (Y : Ends t' u') (hi : i + X.zig.len ≤ X'.zig.len) :
    TimePiece X (X'.join Y) i := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := exists_lowerEmb_joinLeft X' Y
  refine ⟨q.comp r, fun w h₁ h₂ => ?_⟩
  obtain ⟨v, rfl, hv⟩ := hr w (by omega)
  obtain ⟨y, rfl, hy⟩ := hq v (by omega) (by omega)
  exact ⟨y, rfl, by omega⟩

lemma TimePiece.joinRight {s t s' t' u' : D} {X : Ends s t} {X' : Ends t' u'} {i : ℕ}
    (h : TimePiece X X' i) (Y : Ends s' t') :
    TimePiece X (Y.join X') (Y.zig.len + i) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := exists_lowerEmb_joinRight Y X'
  refine ⟨q.comp r, fun w h₁ h₂ => ?_⟩
  obtain ⟨v, rfl, hv⟩ := hr w (by omega)
  obtain ⟨y, rfl, hy⟩ := hq v (by omega) (by omega)
  exact ⟨y, rfl, by omega⟩

lemma TimePiece.refl {s t : D} (X : Ends s t) : TimePiece X X 0 :=
  ⟨LowerEmb.id _, fun w _ _ => ⟨w, rfl, by omega⟩⟩

/-! ### The cover of the movie by its four slabs -/

/-- The padded split slab. -/
noncomputable abbrev splitSlab : LSTower pointPoset.{0} 3 Bool :=
  Boundary.tower (slabBoundary circle twoCircles) splitDiagram

/-- The padded merge slab. -/
noncomputable abbrev mergeSlab : LSTower pointPoset.{0} 3 Bool :=
  Boundary.tower (slabBoundary twoCircles circle) mergeDiagram

/-- The four slabs of the movie. -/
noncomputable def movieSlab : Fin 4 → LSTower pointPoset.{0} 3 Bool :=
  ![birth, splitSlab, mergeSlab, death]

lemma timePiece_birth : TimePiece birthDiagram movieDiagram 0 :=
  (((TimePiece.refl _).joinLeft _ (by decide)).joinLeft _ (by decide)).joinLeft _ (by decide)

lemma timePiece_split : TimePiece splitDiagram movieDiagram 1 :=
  (((TimePiece.refl _).joinRight birthDiagram).joinLeft _ (by decide)).joinLeft _ (by decide)

lemma timePiece_merge : TimePiece mergeDiagram movieDiagram 2 :=
  ((TimePiece.refl _).joinRight (birthDiagram.join splitDiagram)).joinLeft _ (by decide)

lemma timePiece_death : TimePiece deathDiagram movieDiagram 3 :=
  (TimePiece.refl _).joinRight ((birthDiagram.join splitDiagram).join mergeDiagram)

/-- **The slab cover of the movie**: the four slabs lower-embed into the movie, jointly
covering it. -/
theorem exists_movie_cover : ∃ q : ∀ i, LowerEmb (movieSlab i) movie,
    ∀ x, ∃ i y, (q i).toFun y = x := by
  have key : ∀ {j k : ℕ} {s t : Lvl2 0 0} (X : Ends s t) (i : ℕ), TimePiece X movieDiagram i →
      i + X.zig.len ≤ 4 → ∃ q : LowerEmb (Boundary.tower (slabBoundary s t) X) movie,
        ∀ x : movie.top, 2 * i ≤ x.base.base.pt.idx.val →
          x.base.base.pt.idx.val ≤ 2 * i + 2 * X.zig.len → ∃ y, q.toFun y = x := by
    intro _ _ s t X i ⟨q, hq⟩ _
    obtain ⟨q', hq'⟩ := exists_lowerEmb_slab (j := 0) (k := 0) (X' := movieDiagram) q
    refine ⟨q', fun x h₁ h₂ => ?_⟩
    obtain ⟨y, hy, -⟩ := hq _ h₁ h₂
    exact hq' x ⟨y, hy⟩
  obtain ⟨q₀, h₀⟩ := key (j := 0) (k := 0) _ _ timePiece_birth (by decide)
  obtain ⟨q₁, h₁⟩ := key (j := 0) (k := 0) _ _ timePiece_split (by decide)
  obtain ⟨q₂, h₂⟩ := key (j := 0) (k := 0) _ _ timePiece_merge (by decide)
  obtain ⟨q₃, h₃⟩ := key (j := 0) (k := 0) _ _ timePiece_death (by decide)
  refine ⟨fun i => match i with
    | 0 => q₀ | 1 => q₁ | 2 => q₂ | 3 => q₃, fun x => ?_⟩
  have hx : x.base.base.pt.idx.val < 2 * 4 + 1 := x.base.base.pt.idx.isLt
  by_cases a : x.base.base.pt.idx.val ≤ 2
  · obtain ⟨y, hy⟩ := h₀ x (by omega) a; exact ⟨0, y, hy⟩
  by_cases b : x.base.base.pt.idx.val ≤ 4
  · obtain ⟨y, hy⟩ := h₁ x (by omega) b; exact ⟨1, y, hy⟩
  by_cases c : x.base.base.pt.idx.val ≤ 6
  · obtain ⟨y, hy⟩ := h₂ x (by omega) c; exact ⟨2, y, hy⟩
  · obtain ⟨y, hy⟩ := h₃ x (by omega) (by change _ ≤ 2 * 3 + 2 * 1; omega); exact ⟨3, y, hy⟩

instance : Nonempty movie.top :=
  ⟨⟨⟨⟨PUnit.unit, Open.reg 0⟩, Open.reg 0⟩, Open.reg 0⟩⟩

/-- **The movie is a CMD exactly when its four slabs are.** -/
theorem isCMDmn_movie_iff (m : ℕ) : movie.IsCMDmn m ↔ ∀ i, (movieSlab i).IsCMDmn m := by
  obtain ⟨q, hq⟩ := exists_movie_cover
  exact isCMDmn_iff_of_cover movie movieSlab q hq m

end Torus

end FCT.Truss
