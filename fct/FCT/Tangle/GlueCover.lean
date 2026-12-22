module

public import FCT.Tangle.LowerCover
public import FCT.Tangle.GlueTower

/-!
# The two pieces of a glued tower (Wei `GluingTangles`)

In snoc form, a family of zigzags `F : E ⥤ Zig (ZIter' j C)` over the top of a lower tower `S`
of height `k` gives the tower `LSTower.appendCl S F` of height `k + 1 + j` (TT
`appendClassifier`): the bundle of `F` at level `k + 1`, and above it the tower reconstructed
from the labels of that bundle (`LSTower.totS`).  Gluing two families with agreeing ends is
appending their pointwise concatenation, `LSTower.glueS S F G agree` (Wei Def 4.6, TT
`glueTower`, in snoc form).

**The two pieces cover the glued tower** (`LSTower.glueS_cover`, TT `glueTower_cover_atHeight`):
the tower of `F` and the tower of `G` have labelled lower embeddings into the glued tower
(`LSTower.glueLeft`, `glueRight`) that jointly cover it.  At level `k + 1` they are the left and
right copies of each zigzag in the concatenation; above it, reconstruction is natural along them
(`LSTower.exists_isLowerEmbOver_totS`).  So the glued tower is a tangle exactly when both pieces
are (`LSTower.isTangle_glueS_iff`, TT `tangle_glueTower_iff`), by locality of the tangle condition
(`LSTower.isTangle_iff_of_cover`).

## Main declarations

* `LSTower.appendCl`, `LSTower.glueS`, `isFibOpen_appendCl`.
* `LSTower.exists_lowerEmb_append`.
* `Bundle.concatLeftHom`, `Bundle.concatRightHom`, with their lower embeddings and labels.
* `LSTower.glueLeft`, `LSTower.glueRight`, **`LSTower.glueS_cover`**.
* `LSTower.isTangle_iff_of_cover₂`, **`LSTower.isTangle_glueS_iff`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Set Coord Zig

universe w u

/-! ### The left and right copies at the seam level -/

lemma dim_rightIncl (a b : ℕ) (c : Open b) :
    (str (2 * (a + b) + 1) 1).dim (rightIncl a b c) = (str (2 * b + 1) 1).dim c := by
  rw [str_dim, str_dim]
  ext
  change (1 + (c.idx.val + 2 * a)) % 2 = (1 + c.idx.val) % 2
  omega

namespace Bundle

variable {E : Type} [PartialOrder E] {D : Type w} [Category.{w} D] (F G : E ⥤ Zig D)
  (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd)

/-- **The left copy** of the bundle of `F` in the bundle of the concatenation. -/
def concatLeftHom :
    HomOver (ofLFunctor (F ⋙ Zig.incl)) (ofLFunctor (concatFunctor F G agree ⋙ Zig.incl))
      OrderHom.id where
  toFun := ⟨fun e => ⟨e.base, leftIncl (F.obj e.base).len (G.obj e.base).len e.pt⟩,
    fun _ _ ⟨h, r⟩ => ⟨h, (spliceBord_left (F.map (homOfLE h)) (G.map (homOfLE h)) _ _).2 r⟩⟩
  proj_toFun _ := rfl
  frame_mono := by
    intro x s t h
    obtain ⟨⟨e, a⟩, hs⟩ := s
    obtain ⟨⟨e', b⟩, ht⟩ := t
    change e = x at hs
    change e' = x at ht
    subst hs ht
    exact h

/-- **The right copy** of the bundle of `G` in the bundle of the concatenation. -/
def concatRightHom :
    HomOver (ofLFunctor (G ⋙ Zig.incl)) (ofLFunctor (concatFunctor F G agree ⋙ Zig.incl))
      OrderHom.id where
  toFun := ⟨fun e => ⟨e.base, rightIncl (F.obj e.base).len (G.obj e.base).len e.pt⟩,
    fun _ _ ⟨h, r⟩ => ⟨h, (spliceBord_right (F.map (homOfLE h)) (G.map (homOfLE h)) _ _).2 r⟩⟩
  proj_toFun _ := rfl
  frame_mono := by
    intro x s t h
    obtain ⟨⟨e, a⟩, hs⟩ := s
    obtain ⟨⟨e', b⟩, ht⟩ := t
    change e = x at hs
    change e' = x at ht
    subst hs ht
    exact Nat.add_le_add_right h _

lemma isLowerEmb_concatLeftHom : (concatLeftHom F G agree).IsLowerEmb where
  le_of_le := by
    rintro ⟨e, a⟩ ⟨e', b⟩ ⟨h, r⟩
    exact ⟨h, (spliceBord_left (F.map (homOfLE h)) (G.map (homOfLE h)) _ _).1 r⟩
  isLowerSet := by
    intro s s' hs hmem
    obtain ⟨⟨e, a⟩, he⟩ := hmem
    rw [← he] at hs
    obtain ⟨d, c⟩ := s'
    obtain ⟨h, r⟩ := hs
    have hc := spliceBord_left_of_le (F.map (homOfLE h)) (G.map (homOfLE h)) r
      (show a.idx.val ≤ 2 * (F.obj e).len by have := a.idx.isLt; omega)
    exact ⟨⟨d, leftPos c hc⟩, congrArg (Total.mk d) (Open.ext_iff'.2 rfl)⟩
  dim_eq := by
    rintro ⟨e, a⟩
    rfl

lemma isLowerEmb_concatRightHom : (concatRightHom F G agree).IsLowerEmb where
  le_of_le := by
    rintro ⟨e, a⟩ ⟨e', b⟩ ⟨h, r⟩
    exact ⟨h, (spliceBord_right (F.map (homOfLE h)) (G.map (homOfLE h)) _ _).1 r⟩
  isLowerSet := by
    intro s s' hs hmem
    obtain ⟨⟨e, a⟩, he⟩ := hmem
    rw [← he] at hs
    obtain ⟨d, c⟩ := s'
    obtain ⟨h, r⟩ := hs
    have hc := spliceBord_right_of_le (F.map (homOfLE h)) (G.map (homOfLE h)) r
      (show 2 * (F.obj e).len ≤ a.idx.val + 2 * (F.obj e).len by omega)
    exact ⟨⟨d, rightPos c hc⟩, congrArg (Total.mk d) (Open.ext_iff'.2 (Nat.sub_add_cancel hc))⟩
  dim_eq := by
    rintro ⟨e, a⟩
    exact dim_rightIncl _ _ a

lemma concatLeftHom_label :
    (concatLeftHom F G agree).toFun.monotone.functor ⋙
        ofLFunctorLabel (concatFunctor F G agree ⋙ Zig.incl) = ofLFunctorLabel (F ⋙ Zig.incl) :=
  CategoryTheory.Functor.ext
    (fun e => Functor.congr_obj (concat_left (F.obj e.base) (G.obj e.base)
      (concatSeam F G agree e.base)) e.pt)
    (fun _ _ f => splice_crossLabel_left _ _ _ _ _ (leOfHom f).2
      ((concatLeftHom F G agree).toFun.monotone (leOfHom f)).2)

lemma concatRightHom_label :
    (concatRightHom F G agree).toFun.monotone.functor ⋙
        ofLFunctorLabel (concatFunctor F G agree ⋙ Zig.incl) = ofLFunctorLabel (G ⋙ Zig.incl) :=
  CategoryTheory.Functor.ext
    (fun e => Functor.congr_obj (concat_right (F.obj e.base) (G.obj e.base)
      (concatSeam F G agree e.base)) e.pt)
    (fun _ _ f => splice_crossLabel_right _ _ _ _ _ (leOfHom f).2
      ((concatRightHom F G agree).toFun.monotone (leOfHom f)).2)

end Bundle

/-! ### Appending a classifier, and gluing -/

namespace LSTower

variable {B : PartOrd.{0}} {k j : ℕ} {E : PartOrd.{0}} {C : Type w} [Category.{w} C]

/-- The total poset of the bundle of a family of zigzags. -/
noncomputable abbrev clTotal {D : Type w} [Category.{w} D] (F : E ⥤ Zig D) : PartOrd.{0} :=
  PartOrd.of (Bundle.Total ((F ⋙ Zig.incl) ⋙ LTBord.forget))

/-- **Appending a classifier** (TT `appendClassifier`): above the lower tower `S`, the bundle of
the family of zigzags `F` at level `k + 1`, and above it the tower reconstructed from the labels
of that bundle. -/
noncomputable def appendCl (S : STower B k E) (F : E ⥤ Zig (ZIter' j C)) :
    LSTower B (k + 1 + j) C :=
  ⟨_, (STower.snoc (F := clTotal F) S (Bundle.ofLFunctor (F ⋙ Zig.incl))).append
      (totS (B := clTotal F) j (Bundle.ofLFunctorLabel (F ⋙ Zig.incl))).tower,
    (totS (B := clTotal F) j (Bundle.ofLFunctorLabel (F ⋙ Zig.incl))).label⟩

/-- **The gluing of two classifiers with agreeing ends above a common lower tower** (Wei Def 4.6,
TT `glueTower`, in snoc form): append their pointwise concatenation.  This is the snoc-form
counterpart of the cons-form `LSTower.glue` (`FCT.Tangle.GlueTower`); the two have not been
compared yet. -/
noncomputable def glueS (S : STower B k E) (F G : E ⥤ Zig (ZIter' j C))
    (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd) : LSTower B (k + 1 + j) C :=
  appendCl S (concatFunctor F G agree)

lemma isFibOpen_appendCl {S : STower B k E} (hS : S.IsFibOpen) (F : E ⥤ Zig (ZIter' j C)) :
    (appendCl S F).tower.IsFibOpen :=
  (STower.isFibOpen_append _ _).2 ⟨⟨hS, fun x => (Zig.isOpen_toLT _).of_iso
    (Bundle.fibreTrussIso _ x)⟩, isFibOpen_totS j _⟩

/-- **Appending along a lower embedding at the seam level**: a lower embedding `c` of bundles
over the top of `S`, with labels `L' = c ⋙ L`, gives a labelled lower embedding of the appended
towers, whose range contains every cell over the range of `c`. -/
theorem exists_lowerEmb_append (S : STower B k E) {X Z : PartOrd.{0}} {pX : Bundle E X}
    {pZ : Bundle E Z} (c : Bundle.HomOver pX pZ OrderHom.id) (hc : c.IsLowerEmb)
    (L : Z ⥤ ZIter' j C) (L' : X ⥤ ZIter' j C) (hL : c.toFun.monotone.functor ⋙ L = L') :
    ∃ q : LowerEmb (⟨_, (S.snoc pX).append (totS j L').tower, (totS j L').label⟩ :
        LSTower B (k + 1 + j) C) ⟨_, (S.snoc pZ).append (totS j L).tower, (totS j L).label⟩,
      ∀ w, (totS j L).tower.proj w ∈ range c.toFun → w ∈ range q.toFun := by
  subst hL
  obtain ⟨f, hf, hfl, hcart⟩ :=
    exists_isLowerEmbOver_totS c.toFun (fun a b => hc.le_of_le a b) hc.isLowerSet j L
  exact ⟨⟨f, ((STower.IsLowerEmbOver.refl S).snoc c hc).append hf, hfl⟩, hcart⟩

variable (S : STower B k E) (F G : E ⥤ Zig (ZIter' j C))
  (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd)

/-- **The left piece** embeds into the gluing. -/
theorem glueLeft : ∃ q : LowerEmb (appendCl S F) (glueS S F G agree),
    ∀ w, (totS (B := clTotal (concatFunctor F G agree)) j
        (Bundle.ofLFunctorLabel (concatFunctor F G agree ⋙ Zig.incl))).tower.proj w ∈
      range (Bundle.concatLeftHom F G agree).toFun → w ∈ range q.toFun :=
  exists_lowerEmb_append S _ (Bundle.isLowerEmb_concatLeftHom F G agree) _ _
    (Bundle.concatLeftHom_label F G agree)

/-- **The right piece** embeds into the gluing. -/
theorem glueRight : ∃ q : LowerEmb (appendCl S G) (glueS S F G agree),
    ∀ w, (totS (B := clTotal (concatFunctor F G agree)) j
        (Bundle.ofLFunctorLabel (concatFunctor F G agree ⋙ Zig.incl))).tower.proj w ∈
      range (Bundle.concatRightHom F G agree).toFun → w ∈ range q.toFun :=
  exists_lowerEmb_append S _ (Bundle.isLowerEmb_concatRightHom F G agree) _ _
    (Bundle.concatRightHom_label F G agree)

/-- **The two pieces cover the gluing** (TT `glueTower_cover_atHeight`): the towers of `F` and
of `G` have labelled lower embeddings into the glued tower, which jointly cover it. -/
theorem glueS_cover : ∃ (qF : LowerEmb (appendCl S F) (glueS S F G agree))
    (qG : LowerEmb (appendCl S G) (glueS S F G agree)),
    ∀ x, (∃ y, qF.toFun y = x) ∨ (∃ y, qG.toFun y = x) := by
  obtain ⟨qF, hF⟩ := glueLeft S F G agree
  obtain ⟨qG, hG⟩ := glueRight S F G agree
  refine ⟨qF, qG, fun x => ?_⟩
  rcases hx : (totS (B := clTotal (concatFunctor F G agree)) j
    (Bundle.ofLFunctorLabel (concatFunctor F G agree ⋙ Zig.incl))).tower.proj x with ⟨e, c⟩
  by_cases h : c.idx.val ≤ 2 * (F.obj e).len
  · refine Or.inl (hF x ?_)
    rw [hx]
    exact ⟨⟨e, leftPos c h⟩, congrArg (Bundle.Total.mk e) (Open.ext_iff'.2 rfl)⟩
  · have h' : 2 * (F.obj e).len ≤ c.idx.val := by omega
    refine Or.inr (hG x ?_)
    rw [hx]
    exact ⟨⟨e, rightPos c h'⟩, congrArg (Bundle.Total.mk e)
      (Open.ext_iff'.2 (Nat.sub_add_cancel h'))⟩

/-- **The tangle condition on a cover by two labelled lower embeddings.** -/
theorem isTangle_iff_of_cover₂ {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}
    {A P Q : LSTower B n Bool} (hA : A.tower.IsFibOpen) (hP : P.tower.IsFibOpen)
    (hQ : Q.tower.IsFibOpen) (qP : LowerEmb P A) (qQ : LowerEmb Q A)
    (hcov : ∀ x, (∃ y, qP.toFun y = x) ∨ (∃ y, qQ.toFun y = x)) [Nonempty A.top] (m : ℕ) :
    A.IsTangle m ↔ P.IsTangle m ∧ Q.IsTangle m := by
  let R : Bool → LSTower B n Bool := fun b => b.rec P Q
  let q : ∀ b, LowerEmb (R b) A := fun b => Bool.rec (motive := fun b => LowerEmb (R b) A) qP qQ b
  refine (isTangle_iff_of_cover A hA R (fun b => Bool.rec (motive := fun b => (R b).tower.IsFibOpen)
    hP hQ b) q (fun x => ?_) m).trans ⟨fun h => ⟨h false, h true⟩, fun h b => ?_⟩
  · rcases hcov x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
  · cases b
    · exact h.1
    · exact h.2

/-- **A gluing is a tangle exactly when both pieces are** (TT `tangle_glueTower_iff`), over a
point, above a fibrewise-open lower tower. -/
theorem isTangle_glueS_iff [Finite B] [Subsingleton B] [Nonempty B] {S : STower B k E}
    (hS : S.IsFibOpen) (F G : E ⥤ Zig (ZIter' j Bool)) (agree : F ⋙ Zig.topEnd = G ⋙ Zig.botEnd)
    (m : ℕ) :
    (glueS S F G agree).IsTangle m ↔ (appendCl S F).IsTangle m ∧ (appendCl S G).IsTangle m := by
  obtain ⟨qF, qG, hcov⟩ := glueS_cover S F G agree
  obtain ⟨x, -⟩ := STower.proj_surjective (glueS S F G agree).tower (Classical.arbitrary B)
  have : Nonempty (glueS S F G agree).top := ⟨x⟩
  exact isTangle_iff_of_cover₂ (A := glueS S F G agree) (isFibOpen_appendCl hS _) (isFibOpen_appendCl hS _)
    (isFibOpen_appendCl hS _) qF qG hcov m

end LSTower

end FCT.Truss
