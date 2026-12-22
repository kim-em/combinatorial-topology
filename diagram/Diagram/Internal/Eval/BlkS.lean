module

public import Diagram.Internal.Eval.GrayCoh
public import Diagram.Internal.Eval.GrayCohS

/-!
# Diagram.Internal.Eval.BlkS — the block interchanger in a Gray-enriched sesquicategory
(PLAN §7.1 K1, `n = 4`)

`Eval.GrayCoh` relates the interchangers of events in a Gray category by the block interchanger
and its laws. This file gives the same block interchanger one dimension up, in a `GraySesquiI`,
where the interchanger `ι` of 2-cells along a 0-cell is natural in 3-cells only up to the
invertible 4-cells `ιL`, `ιR`. The equations of `Eval.GrayCoh` that come from the strict laws of
`ι` stay equations; the one that comes from naturality becomes a 4-cell.

* `conj₃`: an invertible 3-cell between transported 2-cells.
* `Gens2S.blk`: the **block interchanger**. An event on the declared source `S` of a
  2-generator at offset `|U|` in `U S R`, and events `L` on `R`, in either order (`Gens2G.ord1`,
  `Gens2G.ord2`). Its value is the invertible 3-cell `ι` of the event's 2-cell, whiskered by `U`,
  with the value of `L` (`Gens2S.val₁`, `Gens2S.val₂`).
* `Gens2S.blk_append`: the block interchanger of `L₁ ++ L₂` is that of `L₁`, then that of `L₂`
  (an equation of 3-cells, from `ι_comp_right`).
* `Gens2S.liftL`: a 3-cell between the values of two event lists on `R`, past a left context.
* `Gens2S.blkNat`: **naturality in the block**, an invertible 4-cell: a 3-cell `Φ` between the
  values of two blocks with the same end, lifted after the event, then the block interchanger,
  against the block interchanger, then `Φ` lifted before the event. It is `ιR` in context. In a
  Gray category the two sides are equal (`Gens2G.blk_nat`).
* `Gens2S.blkBraid`: **the braid 4-cell**, from the two. Moving the event past both parts of a
  block, then applying `Φ` below it, against applying `Φ` above it, then moving the event past
  both parts of the other block. In a Gray category it is the braid relation
  (`Gens2G.blk_braid`).

**Coherence used.** These values use `ι`, its strict law `ι_comp_right`, and the naturality
4-cell `ιR`. No coherence axiom of `ιL` or `ιR` is used, and none is stated. The ones a
semistrict 4-category has, and `GraySesquiI` omits, are: `ιL` and `ιR` on identity and composite
3-cells, their naturality in 4-cells, their behaviour under whiskering by 1-cells and 2-cells,
their compatibility with `ι_comp_left`, `ι_comp_right` and the whiskering laws of `ι`, the
relation between `ιL` and `ιR` for 3-cells in both variables, and their interaction with the
interchanger of 3-cells along a 1-cell (in the hom Gray categories). They are needed for
equations between 4-cells, such as two composites of `blkNat` and `blkBraid` that reorder the
same events.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui GraySesquiI
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-! ## Abstract statements -/

section Cat

variable {C : Type*} [Category C]

/-- Two morphisms with a chain of transports between them that composes to an identity. -/
theorem eqToHom_mid₄ {X₀ X₁ X₂ Y₁ Y₂ Y₃ X₃ X₄ : C} (A : X₁ ⟶ X₂) (B : X₂ ⟶ X₃)
    (p p' : X₀ = X₁) (m₁ : X₂ = Y₁) (m₂ : Y₁ = Y₂) (m₃ : Y₂ = Y₃) (m₄ : Y₃ = X₂)
    (r r' : X₃ = X₄) :
    eqToHom p ≫ A ≫ eqToHom m₁ ≫ eqToHom m₂ ≫ eqToHom m₃ ≫ eqToHom m₄ ≫ B ≫ eqToHom r =
      eqToHom p' ≫ A ≫ B ≫ eqToHom r' := by
  subst m₁ m₂ m₃; simp

/-- Two morphisms with a transport between them that is an identity. -/
theorem eqToHom_mid₁ {X₀ X₁ X₂ X₃ X₄ : C} (A : X₁ ⟶ X₂) (B : X₂ ⟶ X₃)
    (p p' : X₀ = X₁) (m : X₂ = X₂) (r r' : X₃ = X₄) :
    eqToHom p ≫ A ≫ B ≫ eqToHom r = eqToHom p' ≫ A ≫ eqToHom m ≫ B ≫ eqToHom r' := by
  simp

end Cat

section Abstract

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

/-- An invertible 3-cell between two 2-cells, conjugated by transports, between 2-cells equal to
the transported ones. -/
def conj₃ {a b : B} {X Y X' Y' : a ⟶ b} {S T : X ⟶ Y} {O O' : X' ⟶ Y'} (p : X' = X)
    (q : Y = Y') (o : O = eqToHom p ≫ (S ≫ eqToHom q)) (o' : O' = eqToHom p ≫ (T ≫ eqToHom q))
    (i : S ≅ T) : O ≅ O' :=
  eqToIso o ≪≫ grayWLIso (eqToHom p) (grayWRIso i (eqToHom q)) ≪≫ eqToIso o'.symm

theorem conj₃_hom {a b : B} {X Y X' Y' : a ⟶ b} {S T : X ⟶ Y} {O O' : X' ⟶ Y'} (p : X' = X)
    (q : Y = Y') (o : O = eqToHom p ≫ (S ≫ eqToHom q)) (o' : O' = eqToHom p ≫ (T ≫ eqToHom q))
    (i : S ≅ T) :
    (conj₃ p q o o' i).hom = eqToHom o ≫ eqToHom p ⊲ (i.hom ⊳ eqToHom q) ≫ eqToHom o'.symm :=
  rfl

/-- Left whiskering of a 2-cell by equal 1-cells. -/
theorem sesqui_wl_congr {a b c : B} {f f' : a ⟶ b} (e : f = f') {g h : b ⟶ c} (β : g ⟶ h) :
    f ⊴ β = eqToHom (by rw [e]) ≫ f' ⊴ β ≫ eqToHom (by rw [e]) := by
  subst e; simp

/-- Right whiskering of a 2-cell by a 1-cell that equals an identity. -/
theorem sesqui_wr_of_eq_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) {Y : b ⟶ b} (p : Y = 𝟙 b) :
    η ⊵ Y = eqToHom (by rw [p, Category.comp_id]) ≫ η ≫ eqToHom (by rw [p, Category.comp_id]) := by
  subst p; exact wr_id η

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

/-- The block interchanger of a 2-cell `η` with a composite `β₁ ≫ β₂`, against the two block
interchangers, in transported form (`ι_comp_right`). -/
theorem sesqui_blk_cons {a y b : B} {F F' : a ⟶ y} (η : F ⟶ F') {R R₁ Z : y ⟶ b}
    (β₁ : R ⟶ R₁) (β₂ : R₁ ⟶ Z) (β : R ⟶ Z) (hβ : β = β₁ ≫ β₂)
    {Wsrc WT WS Wend : a ⟶ b} (p : Wsrc = F ≫ R) (q₁ : F' ≫ R₁ = WT) (p₂ : WS = F ≫ R₁)
    (q : F' ≫ Z = Wend)
    {O1 O2 : Wsrc ⟶ Wend} {A1 A2 : Wsrc ⟶ WT} {B1 B2 : WS ⟶ Wend}
    {V₁ : Wsrc ⟶ WS} {V₂ : WT ⟶ Wend}
    (o1 : O1 = eqToHom p ≫ ((η ⊵ R ≫ F' ⊴ β) ≫ eqToHom q))
    (o2 : O2 = eqToHom p ≫ ((F ⊴ β ≫ η ⊵ Z) ≫ eqToHom q))
    (a1 : A1 = eqToHom p ≫ ((η ⊵ R ≫ F' ⊴ β₁) ≫ eqToHom q₁))
    (a2 : A2 = eqToHom p ≫ ((F ⊴ β₁ ≫ η ⊵ R₁) ≫ eqToHom q₁))
    (b1 : B1 = eqToHom p₂ ≫ ((η ⊵ R₁ ≫ F' ⊴ β₂) ≫ eqToHom q))
    (b2 : B2 = eqToHom p₂ ≫ ((F ⊴ β₂ ≫ η ⊵ Z) ≫ eqToHom q))
    {G H : a ⟶ y} (hG : G = F') (hH : H = F)
    (r : WT = G ≫ R₁) (r' : G ≫ Z = Wend) (v₂ : V₂ = eqToHom r ≫ G ⊴ β₂ ≫ eqToHom r')
    (s : Wsrc = H ≫ R) (s' : H ≫ R₁ = WS) (v₁ : V₁ = eqToHom s ≫ H ⊴ β₁ ≫ eqToHom s')
    (c₁ : O1 = A1 ≫ V₂) (c₂ : A2 ≫ V₂ = V₁ ≫ B1) (c₃ : V₁ ≫ B2 = O2) :
    (conj₃ p q o1 o2 (ι η β)).hom =
      eqToHom c₁ ≫ (conj₃ p q₁ a1 a2 (ι η β₁)).hom ⊳ V₂ ≫ eqToHom c₂ ≫
        V₁ ⊲ (conj₃ p₂ q b1 b2 (ι η β₂)).hom ≫ eqToHom c₃ := by
  subst hG hH hβ o1 o2 a1 a2 b1 b2 v₁ v₂ p q₁ p₂ q
  simp only [conj₃_hom]
  rw [ι_comp_right]
  simp only [GrayCategory.id_whiskerLeft, GrayCategory.comp_whiskerLeft, GrayCategory.whiskerRight_id,
    GrayCategory.whiskerRight_comp, whiskerLeft_comp, comp_whiskerRight,
    gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl]
  repeat erw [gray_eqToHom_whiskerRight]
  repeat erw [gray_whiskerLeft_eqToHom]
  simp only [eqToHom_trans_assoc]
  repeat erw [eqToHom_trans_assoc]
  repeat erw [eqToHom_trans]

/-- **The block interchanger is natural in the block, up to a 4-cell**: a 3-cell `Φ` between
the values of two blocks, lifted to either side of the event, against the block interchangers.
It is `ιR` with transports (in a Gray category the two sides are equal, `gray_blk_nat`). -/
def sesquiBlkNat {a y b : B} {F F' : a ⟶ y} (η : F ⟶ F') {R Z : y ⟶ b}
    {β β' : R ⟶ Z} (Φ : β ⟶ β') {G H : a ⟶ y} (hG : G = F') (hH : H = F)
    {Wsrc WT WS Wend : a ⟶ b} (p : Wsrc = F ≫ R) (q : F' ≫ Z = Wend)
    (rT : WT = F' ≫ R) (sZ : F ≫ Z = WS)
    {O1 O2 O1' O2' : Wsrc ⟶ Wend} {E : Wsrc ⟶ WT} {E' : WS ⟶ Wend} {V V' : WT ⟶ Wend}
    {VS VS' : Wsrc ⟶ WS}
    (o1 : O1 = eqToHom p ≫ ((η ⊵ R ≫ F' ⊴ β) ≫ eqToHom q))
    (o2 : O2 = eqToHom p ≫ ((F ⊴ β ≫ η ⊵ Z) ≫ eqToHom q))
    (o1' : O1' = eqToHom p ≫ ((η ⊵ R ≫ F' ⊴ β') ≫ eqToHom q))
    (o2' : O2' = eqToHom p ≫ ((F ⊴ β' ≫ η ⊵ Z) ≫ eqToHom q))
    (e : E = eqToHom p ≫ η ⊵ R ≫ eqToHom rT.symm) (e' : E' = eqToHom sZ.symm ≫ η ⊵ Z ≫ eqToHom q)
    (r₀ : WT = G ≫ R) (r₁ : G ≫ Z = Wend)
    (v : V = eqToHom r₀ ≫ G ⊴ β ≫ eqToHom r₁) (v' : V' = eqToHom r₀ ≫ G ⊴ β' ≫ eqToHom r₁)
    (s₀ : Wsrc = H ≫ R) (s₁ : H ≫ Z = WS)
    (vs : VS = eqToHom s₀ ≫ H ⊴ β ≫ eqToHom s₁) (vs' : VS' = eqToHom s₀ ≫ H ⊴ β' ≫ eqToHom s₁)
    (c₁ : O1 = E ≫ V) (c₂ : E ≫ V' = O1') (c₃ : O2 = VS ≫ E') (c₄ : VS' ≫ E' = O2') :
    eqToHom c₁ ≫ E ⊲ (eqToHom v ≫ eqToHom r₀ ⊲ (G ⊴₃ Φ) ⊳ eqToHom r₁ ≫ eqToHom v'.symm) ≫
        eqToHom c₂ ≫ (conj₃ p q o1' o2' (ι η β')).hom ≅
      (conj₃ p q o1 o2 (ι η β)).hom ≫ eqToHom c₃ ≫
        (eqToHom vs ≫ eqToHom s₀ ⊲ (H ⊴₃ Φ) ⊳ eqToHom s₁ ≫ eqToHom vs'.symm) ⊳ E' ≫
        eqToHom c₄ := by
  subst hG hH o1 o2 o1' o2' e e' v v' vs vs' p q rT sZ
  refine eqToIso ?_ ≪≫ conjIso (by simp) (by simp) (ιR η Φ) ≪≫ eqToIso ?_
  · simp only [conj₃, Iso.trans_hom, eqToIso.hom, grayWLIso, grayWRIso]
    simp only [GrayCategory.id_whiskerLeft, GrayCategory.comp_whiskerLeft,
      GrayCategory.whiskerRight_id, whiskerLeft_comp, gray_whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
    repeat erw [gray_whiskerLeft_eqToHom]
    simp only [eqToHom_trans_assoc]
    repeat erw [eqToHom_trans_assoc]
    repeat erw [eqToHom_trans]
    exact eqToHom_mid₄ _ _ _ _ _ _ _ _ _ _
  · simp only [conj₃, Iso.trans_hom, eqToIso.hom, grayWLIso, grayWRIso]
    simp only [GrayCategory.id_whiskerLeft, GrayCategory.whiskerRight_id,
      GrayCategory.whiskerRight_comp, whiskerLeft_comp, comp_whiskerRight,
      gray_whiskerLeft_eqToHom, gray_eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl]
    repeat erw [gray_eqToHom_whiskerRight]
    simp only [eqToHom_trans_assoc]
    repeat erw [eqToHom_trans_assoc]
    repeat erw [eqToHom_trans]
    exact eqToHom_mid₁ _ _ _ _ _ _ _

end Abstract

/-! ## The block interchanger on events -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

theorem evalSeq_single {a b : Nat} {w : Word} {e : Event} (h : seqOK P a b w [e]) :
    G.evalSeq a b w [e] h = G.evalEv a b w e h.1 := Category.comp_id _

theorem evalSeqTo_rfl {a b : Nat} {w : Word} {es : List Event} (h : seqOK P a b w es) :
    G.evalSeqTo a b w _ es h rfl = G.evalSeq a b w es h := Category.comp_id _

section WhiskerL

variable {U : Word} {a x b : Nat} (hU : wEnd P a U = some x)

/-- Events shifted past a left context `U`, with no right context. -/
theorem evalSeq_whiskerL {W : Word} {es : List Event} (h : seqOK P x b W es)
    (h' : seqOK P a b (U ++ W) (shiftEvs U.length es)) :
    G.evalSeq a b _ _ h' =
      eqToHom (G.evalW_append U W hU _) ≫ G.evalW a U x hU ⊴ G.evalSeq x b W es h ≫
        eqToHom ((G.evalW_append U _ hU (Gens2G.wEnd_cat hU (seqOK.tgt_end P h))).symm.trans
          (G.evalW_congr (Gens2G.seqApply_whiskerL h).symm _ _)) := by
  have hW : U ++ W = U ++ W ++ [] := by simp
  have hv : wEnd P b ([] : Word) = some b := rfl
  rw [G.evalSeq_congrW hW _ (seqOK_whisker P hU hv h), G.evalSeq_whisker hU hv h]
  rw [sesqui_wr_of_eq_id _ (show G.evalW b [] b hv = 𝟙 _ from rfl)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end WhiskerL

section BlockVal

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L : List Event}
  (hL : seqOK P y b R L) {Z : Word} (hZ : seqApply P R L = Z)

/-- The 2-cell of the block's event, whiskered by its left context. -/
abbrev blkα := G.evalW a U x hU ⊴ G.hom2 i S T hst x y hx hS hT

theorem val₁ (p : G.evalW a (U ++ S.cospans ++ R) b
        (seqOK.src_end P (Gens2G.ord1_ok hst hU hx hS hT hL)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL))
    (q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y Z b (Gens2G.tgtZ hL hZ) =
      G.evalW a (U ++ T.cospans ++ Z) b
        (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hT) (Gens2G.tgtZ hL hZ))) :
    G.evalSeqTo a b _ _ (Gens2G.ord1 U i T L) (Gens2G.ord1_ok hst hU hx hS hT hL)
        (Gens2G.ord1_tgt hst hL hZ) =
      eqToHom p ≫ ((G.blkα hst hU hx hS hT ⊵ G.evalW y R b (seqOK.src_end P hL) ≫
        (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ⊴ G.evalSeqTo y b R Z L hL hZ) ≫
          eqToHom q) := by
  subst hZ
  rw [evalSeqTo_rfl]
  have h1 := Gens2G.ord1_ok hst hU hx hS hT hL
  have hx' : wEnd P a ((U ++ S.cospans ++ R).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ R).drop (U.length + S.cospans.length)) = some b := by
    rw [List.drop_left' (by simp)]; exact seqOK.src_end P hL
  unfold evalSeqTo
  change (G.evalEv a b _ _ h1.1 ≫ G.evalSeq a b _ _ h1.2) ≫ _ = _
  rw [G.evalEv_split h1.1 hst hx' hS hx hT hv (G.evalW_congr (by simp [List.append_assoc]) _ hU)
      (G.evalW_congr (List.drop_left' (by simp)) _ (seqOK.src_end P hL)),
    G.evalSeq_congrW (evApply_split P hst) _
      (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL),
    G.evalSeq_whiskerL (Gens2G.wEnd_cat hU hT) hL,
    sesqui_wl_congr (G.evalW_append U T.cospans hU (Gens2G.wEnd_cat hU hT))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact eqToHom_two (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _ _

theorem val₂ (p : G.evalW a (U ++ S.cospans ++ R) b
        (seqOK.src_end P (Gens2G.ord1_ok hst hU hx hS hT hL)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL))
    (q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y Z b (Gens2G.tgtZ hL hZ) =
      G.evalW a (U ++ T.cospans ++ Z) b
        (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hT) (Gens2G.tgtZ hL hZ))) :
    G.evalSeqTo a b _ _ (Gens2G.ord2 U i S L) (Gens2G.ord2_ok hst hU hx hS hT hL)
        (Gens2G.ord2_tgt hst hL hZ) =
      eqToHom p ≫ (((G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ⊴ G.evalSeqTo y b R Z L hL hZ ≫
        G.blkα hst hU hx hS hT ⊵ G.evalW y Z b (Gens2G.tgtZ hL hZ)) ≫ eqToHom q) := by
  subst hZ
  rw [evalSeqTo_rfl]
  have h2 := Gens2G.ord2_ok hst hU hx hS hT hL
  have hZ := seqOK.tgt_end P hL
  have hA := (seqOK_append P).mp h2
  have hB : seqOK P a b (U ++ S.cospans ++ seqApply P R L) [(U.length, i)] := by
    rw [← Gens2G.seqApply_whiskerL hL]; exact hA.2
  have hx' : wEnd P a ((U ++ S.cospans ++ seqApply P R L).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ seqApply P R L).drop (U.length + S.cospans.length)) =
      some b := by
    rw [List.drop_left' (by simp)]; exact hZ
  unfold evalSeqTo Gens2G.ord2
  rw [G.evalSeq_append _ _ _ h2, G.evalSeq_whiskerL (Gens2G.wEnd_cat hU hS) hL,
    G.evalSeq_congrW (Gens2G.seqApply_whiskerL hL) _ hB]
  rw [G.evalSeq_single, G.evalEv_split hB.1 hst hx' hS hx hT hv
      (G.evalW_congr (by simp [List.append_assoc]) _ hU)
      (G.evalW_congr (List.drop_left' (by simp)) _ hZ),
    sesqui_wl_congr (G.evalW_append U S.cospans hU (Gens2G.wEnd_cat hU hS))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact eqToHom_two' (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _ _ _ _ _

theorem blk_p : G.evalW a (U ++ S.cospans ++ R) b
      (seqOK.src_end P (Gens2G.ord1_ok hst hU hx hS hT hL)) =
    (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL) :=
  (G.evalW_append₃ _ _ _ hU hS (seqOK.src_end P hL) _).trans (Category.assoc _ _ _).symm

omit hst hx hS in
include hZ in
theorem blk_q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫
      G.evalW y Z b (Gens2G.tgtZ hL hZ) =
    G.evalW a (U ++ T.cospans ++ Z) b
      (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hT) (Gens2G.tgtZ hL hZ)) :=
  (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hT (Gens2G.tgtZ hL hZ) _).symm

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

/-- **The block interchanger**: the event on `S` at `|U|`, then the events `L` on the word `R`
to its right, against `L` first, then the event. Its value is the invertible 3-cell `ι` of the
event's 2-cell (whiskered by `U`) with the value of `L`. -/
def blk : G.evalSeqTo a b _ _ (Gens2G.ord1 U i T L) (Gens2G.ord1_ok hst hU hx hS hT hL)
      (Gens2G.ord1_tgt hst hL hZ) ≅
    G.evalSeqTo a b _ _ (Gens2G.ord2 U i S L) (Gens2G.ord2_ok hst hU hx hS hT hL)
      (Gens2G.ord2_tgt hst hL hZ) :=
  conj₃ (G.blk_p hst hU hx hS hT hL) (G.blk_q hU hT hL hZ)
    (G.val₁ hst hU hx hS hT hL hZ (G.blk_p hst hU hx hS hT hL) (G.blk_q hU hT hL hZ))
    (G.val₂ hst hU hx hS hT hL hZ (G.blk_p hst hU hx hS hT hL) (G.blk_q hU hT hL hZ))
    (ι (G.blkα hst hU hx hS hT) (G.evalSeqTo y b R Z L hL hZ))

end BlockVal

section Lift

variable {U R Z : Word} {a x b : Nat} (hU : wEnd P a U = some x) {L : List Event}
  (hL : seqOK P x b R L) (hZ : seqApply P R L = Z)

/-- The value of events past a left context `U`. -/
theorem valL (r₀ : G.evalW a (U ++ R) b (Gens2G.wEnd_cat hU (seqOK.src_end P hL)) =
      G.evalW a U x hU ≫ G.evalW x R b (seqOK.src_end P hL))
    (r₁ : G.evalW a U x hU ≫ G.evalW x Z b (Gens2G.tgtZ hL hZ) =
      G.evalW a (U ++ Z) b (Gens2G.wEnd_cat hU (Gens2G.tgtZ hL hZ))) :
    G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L) (Gens2G.seqOK_whiskerL hU hL)
        (Gens2G.shift_tgt (U := U) hL hZ) =
      eqToHom r₀ ≫ G.evalW a U x hU ⊴ G.evalSeqTo x b R Z L hL hZ ≫ eqToHom r₁ := by
  subst hZ
  rw [evalSeqTo_rfl]
  unfold evalSeqTo
  rw [G.evalSeq_whiskerL hU hL]
  simp

theorem liftL_r₀ : G.evalW a (U ++ R) b (Gens2G.wEnd_cat hU (seqOK.src_end P hL)) =
    G.evalW a U x hU ≫ G.evalW x R b (seqOK.src_end P hL) := G.evalW_append U R hU _

theorem liftL_r₁ : G.evalW a U x hU ≫ G.evalW x Z b (Gens2G.tgtZ hL hZ) =
    G.evalW a (U ++ Z) b (Gens2G.wEnd_cat hU (Gens2G.tgtZ hL hZ)) :=
  (G.evalW_append U Z hU _).symm

/-- **A 3-cell past a left context**: a 3-cell between the values of two event lists on `R`,
whiskered by the value of `U`, between the values of the lists shifted past `U`. -/
def liftL {L' : List Event} (hL' : seqOK P x b R L') (hZ' : seqApply P R L' = Z)
    (Φ : G.evalSeqTo x b R Z L hL hZ ⟶ G.evalSeqTo x b R Z L' hL' hZ') :
    G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L) (Gens2G.seqOK_whiskerL hU hL)
        (Gens2G.shift_tgt (U := U) hL hZ) ⟶
      G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L') (Gens2G.seqOK_whiskerL hU hL')
        (Gens2G.shift_tgt (U := U) hL' hZ') :=
  eqToHom (G.valL hU hL hZ (G.liftL_r₀ hU hL) (G.liftL_r₁ hU hL hZ)) ≫
    eqToHom (G.liftL_r₀ hU hL) ⊲ (G.evalW a U x hU ⊴₃ Φ) ⊳ eqToHom (G.liftL_r₁ hU hL hZ) ≫
    eqToHom (G.valL hU hL' hZ' (G.liftL_r₀ hU hL) (G.liftL_r₁ hU hL hZ)).symm

end Lift

section BlockE

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y)

/-- The value of the block's event alone. -/
theorem valE (hR : wEnd P y R = some b)
    (p : G.evalW a (U ++ S.cospans ++ R) b
        (seqOK.src_end P (Gens2G.single_ok hst hU hx hS hT hR)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b hR)
    (r : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y R b hR =
      G.evalW a (U ++ T.cospans ++ R) b (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hT) hR)) :
    G.evalSeqTo a b _ _ [(U.length, i)] (Gens2G.single_ok hst hU hx hS hT hR)
        (Gens2G.single_tgt hst) =
      eqToHom p ≫ G.blkα hst hU hx hS hT ⊵ G.evalW y R b hR ≫ eqToHom r := by
  have h1 := Gens2G.single_ok hst hU hx hS hT hR
  have hx' : wEnd P a ((U ++ S.cospans ++ R).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ R).drop (U.length + S.cospans.length)) = some b := by
    rw [List.drop_left' (by simp)]; exact hR
  unfold evalSeqTo
  rw [G.evalSeq_single, G.evalEv_split h1.1 hst hx' hS hx hT hv
    (G.evalW_congr (by simp [List.append_assoc]) _ hU)
    (G.evalW_congr (List.drop_left' (by simp)) _ hR)]
  exact eqToHom_one (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _

end BlockE

variable [GraySesquiI.{w₄, w₃, w₂, v} B]

section BlockNat

variable {U R Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L L' : List Event}
  (hL : seqOK P y b R L) (hZ : seqApply P R L = Z) (hL' : seqOK P y b R L')
  (hZ' : seqApply P R L' = Z)

/-- **The block interchanger is natural in the block, up to an invertible 4-cell.** A 3-cell
`Φ` between the values of two event lists on `R` with the same end, lifted after the event,
then the block interchanger, against the block interchanger, then `Φ` lifted before the event.
It is `ιR` in context; in a Gray category the two sides are equal (`Gens2G.blk_nat`). -/
def blkNat (Φ : G.evalSeqTo y b R Z L hL hZ ⟶ G.evalSeqTo y b R Z L' hL' hZ') :
    eqToHom (G.evalSeqTo_append' (A := [(U.length, i)]) (Gens2G.ord1_ok hst hU hx hS hT hL)
        (Gens2G.ord1_tgt hst hL hZ) (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL))
        (Gens2G.single_tgt hst) (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL)
        (Gens2G.shift_tgt (U := U ++ T.cospans) hL hZ)) ≫
      G.evalSeqTo a b _ _ [(U.length, i)] (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL))
          (Gens2G.single_tgt hst) ⊲ G.liftL (Gens2G.wEnd_cat hU hT) hL hZ hL' hZ' Φ ≫
      eqToHom (G.evalSeqTo_append' (A := [(U.length, i)]) (Gens2G.ord1_ok hst hU hx hS hT hL')
        (Gens2G.ord1_tgt hst hL' hZ') (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL))
        (Gens2G.single_tgt hst) (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL')
        (Gens2G.shift_tgt (U := U ++ T.cospans) hL' hZ')).symm ≫
      (G.blk hst hU hx hS hT hL' hZ').hom ≅
    (G.blk hst hU hx hS hT hL hZ).hom ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)]) (Gens2G.ord2_ok hst hU hx hS hT hL)
        (Gens2G.ord2_tgt hst hL hZ) (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL)
        (Gens2G.shift_tgt (U := U ++ S.cospans) hL hZ)
        (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL hZ)) (Gens2G.single_tgt hst)) ≫
      G.liftL (Gens2G.wEnd_cat hU hS) hL hZ hL' hZ' Φ ⊳
        G.evalSeqTo a b _ _ [(U.length, i)]
          (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL hZ)) (Gens2G.single_tgt hst) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)]) (Gens2G.ord2_ok hst hU hx hS hT hL')
        (Gens2G.ord2_tgt hst hL' hZ') (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL')
        (Gens2G.shift_tgt (U := U ++ S.cospans) hL' hZ')
        (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL hZ)) (Gens2G.single_tgt hst)).symm :=
  have p := G.blk_p hst hU hx hS hT hL
  have q := G.blk_q hU hT hL hZ
  have rT : G.evalW a (U ++ T.cospans ++ R) b
      (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hT) (seqOK.src_end P hL)) =
      (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y R b (seqOK.src_end P hL) :=
    (G.evalW_append₃ _ _ _ hU hT (seqOK.src_end P hL) _).trans (Category.assoc _ _ _).symm
  have sZ : (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y Z b (Gens2G.tgtZ hL hZ) =
      G.evalW a (U ++ S.cospans ++ Z) b
        (Gens2G.wEnd_cat (Gens2G.wEnd_cat hU hS) (Gens2G.tgtZ hL hZ)) :=
    (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hS (Gens2G.tgtZ hL hZ) _).symm
  sesquiBlkNat (G.blkα hst hU hx hS hT) Φ (G.evalW_append U T.cospans hU (Gens2G.wEnd_cat hU hT))
    (G.evalW_append U S.cospans hU (Gens2G.wEnd_cat hU hS)) p q rT sZ
    (G.val₁ hst hU hx hS hT hL hZ p q) (G.val₂ hst hU hx hS hT hL hZ p q)
    (G.val₁ hst hU hx hS hT hL' hZ' p q) (G.val₂ hst hU hx hS hT hL' hZ' p q)
    (G.valE hst hU hx hS hT (seqOK.src_end P hL) p rT.symm)
    (G.valE hst hU hx hS hT (Gens2G.tgtZ hL hZ) sZ.symm q)
    (G.liftL_r₀ (Gens2G.wEnd_cat hU hT) hL) (G.liftL_r₁ (Gens2G.wEnd_cat hU hT) hL hZ)
    (G.valL (Gens2G.wEnd_cat hU hT) hL hZ _ _) (G.valL (Gens2G.wEnd_cat hU hT) hL' hZ' _ _)
    (G.liftL_r₀ (Gens2G.wEnd_cat hU hS) hL) (G.liftL_r₁ (Gens2G.wEnd_cat hU hS) hL hZ)
    (G.valL (Gens2G.wEnd_cat hU hS) hL hZ _ _) (G.valL (Gens2G.wEnd_cat hU hS) hL' hZ' _ _)
    _ _ _ _

end BlockNat

section BlockCons

variable {U R R₁ Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L₁ L₂ : List Event}
  (hL₁ : seqOK P y b R L₁) (hR₁ : seqApply P R L₁ = R₁) (hL₂ : seqOK P y b R₁ L₂)
  (hZ₂ : seqApply P R₁ L₂ = Z)

omit [GraySesquiI B] in
/-- The first split of the long block. -/
theorem cons_c₁ :
    G.evalSeqTo a b _ _ (Gens2G.ord1 U i T (L₁ ++ L₂))
        (Gens2G.ord1_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.ord1_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)) =
      G.evalSeqTo a b _ _ (Gens2G.ord1 U i T L₁) (Gens2G.ord1_ok hst hU hx hS hT hL₁)
          (Gens2G.ord1_tgt hst hL₁ hR₁) ≫
        G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
          (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂)
          (Gens2G.shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) :=
  (G.evalSeqTo_congr Gens2G.cons_l₁ _
      (Gens2G.cons_l₁ ▸ Gens2G.ord1_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
      _ (Gens2G.cons_l₁ ▸
        Gens2G.ord1_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂))).trans
    (G.evalSeqTo_append' _ _ _ _ _ _)

omit [GraySesquiI B] in
theorem cons_c₂ :
    G.evalSeqTo a b _ _ (Gens2G.ord2 U i S L₁) (Gens2G.ord2_ok hst hU hx hS hT hL₁)
          (Gens2G.ord2_tgt hst hL₁ hR₁) ≫
        G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
          (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂)
          (Gens2G.shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) =
      G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
          (shiftEvs (U ++ S.cospans).length L₁)
          (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL₁)
          (Gens2G.shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ≫
        G.evalSeqTo a b _ _ (Gens2G.ord1 U i T L₂) (Gens2G.ord1_ok hst hU hx hS hT hL₂)
          (Gens2G.ord1_tgt hst hL₂ hZ₂) :=
  have h := (seqOK_append P).mpr ⟨Gens2G.ord2_ok hst hU hx hS hT hL₁,
    (Gens2G.ord2_tgt hst hL₁ hR₁).symm ▸ Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂⟩
  have hF : seqApply P (U ++ S.cospans ++ R)
      (Gens2G.ord2 U i S L₁ ++ shiftEvs (U ++ T.cospans).length L₂) = U ++ T.cospans ++ Z := by
    rw [seqApply_append, Gens2G.ord2_tgt hst hL₁ hR₁,
      Gens2G.shift_tgt (U := U ++ T.cospans) hL₂ hZ₂]
  (G.evalSeqTo_append' h hF _ _ _ _).symm.trans
    ((G.evalSeqTo_congr Gens2G.cons_l₂ h (Gens2G.cons_l₂ ▸ h) hF (Gens2G.cons_l₂ ▸ hF)).trans
      (G.evalSeqTo_append' _ _ _ _ _ _))

omit [GraySesquiI B] in
theorem cons_c₃ :
    G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
          (shiftEvs (U ++ S.cospans).length L₁)
          (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL₁)
          (Gens2G.shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ≫
        G.evalSeqTo a b _ _ (Gens2G.ord2 U i S L₂) (Gens2G.ord2_ok hst hU hx hS hT hL₂)
          (Gens2G.ord2_tgt hst hL₂ hZ₂) =
      G.evalSeqTo a b _ _ (Gens2G.ord2 U i S (L₁ ++ L₂))
        (Gens2G.ord2_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.ord2_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)) :=
  (G.evalSeqTo_append'
      (Gens2G.cons_l₃ ▸ Gens2G.ord2_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
      (Gens2G.cons_l₃ ▸
        Gens2G.ord2_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂))
      _ _ _ _).symm.trans
    (G.evalSeqTo_congr Gens2G.cons_l₃ _ _ _ _)

/-- **The block interchanger of a concatenation** is the block interchanger of the first part,
then that of the second (`ι_comp_right`). -/
theorem blk_append :
    (G.blk hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)).hom =
      eqToHom (G.cons_c₁ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        (G.blk hst hU hx hS hT hL₁ hR₁).hom ⊳
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂)
            (Gens2G.shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
            (shiftEvs (U ++ S.cospans).length L₁)
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL₁)
            (Gens2G.shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ⊲
          (G.blk hst hU hx hS hT hL₂ hZ₂).hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) := by
  have hL := Gens2G.cons_ok hL₁ hR₁ hL₂
  have hZ := Gens2G.cons_tgt hR₁ hZ₂
  have p := G.blk_p hst hU hx hS hT hL
  have q := G.blk_q hU hT hL hZ
  have q₁ := G.blk_q hU hT hL₁ hR₁
  have p₂ := G.blk_p (R := R₁) hst hU hx hS hT hL₂
  exact sesqui_blk_cons (G.blkα hst hU hx hS hT) _ _ _
    (G.evalSeqTo_append' hL hZ hL₁ hR₁ hL₂ hZ₂) p q₁ p₂ q
    (G.val₁ hst hU hx hS hT hL hZ p q) (G.val₂ hst hU hx hS hT hL hZ p q)
    (G.val₁ hst hU hx hS hT hL₁ hR₁ p q₁) (G.val₂ hst hU hx hS hT hL₁ hR₁ p q₁)
    (G.val₁ hst hU hx hS hT hL₂ hZ₂ p₂ q) (G.val₂ hst hU hx hS hT hL₂ hZ₂ p₂ q)
    (G.evalW_append U T.cospans hU (Gens2G.wEnd_cat hU hT))
    (G.evalW_append U S.cospans hU (Gens2G.wEnd_cat hU hS))
    _ _ (G.valL (Gens2G.wEnd_cat hU hT) hL₂ hZ₂ (G.liftL_r₀ (Gens2G.wEnd_cat hU hT) hL₂)
      (G.liftL_r₁ (Gens2G.wEnd_cat hU hT) hL₂ hZ₂))
    _ _ (G.valL (Gens2G.wEnd_cat hU hS) hL₁ hR₁ (G.liftL_r₀ (Gens2G.wEnd_cat hU hS) hL₁)
      (G.liftL_r₁ (Gens2G.wEnd_cat hU hS) hL₁ hR₁)) _ _ _

end BlockCons

section Braid

variable {U R R₁ R₁' Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y)
  {L₁ L₂ L₁' L₂' : List Event}
  (hL₁ : seqOK P y b R L₁) (hR₁ : seqApply P R L₁ = R₁) (hL₂ : seqOK P y b R₁ L₂)
  (hZ₂ : seqApply P R₁ L₂ = Z)
  (hL₁' : seqOK P y b R L₁') (hR₁' : seqApply P R L₁' = R₁') (hL₂' : seqOK P y b R₁' L₂')
  (hZ₂' : seqApply P R₁' L₂' = Z)

/-- **The braid 4-cell.** Take an event on `S` and two blocks `L₁ ++ L₂` and `L₁' ++ L₂'` on
`R` with the same end, and a 3-cell `Φ` from the first to the second. Applying `Φ` after the
event, then moving the event past both parts of the second block, against moving the event past
both parts of the first block, then applying `Φ` before it: `blkNat` with both block
interchangers split by `blk_append`. With `L₁`, `L₂` single events and `Φ` their interchanger,
its two sides are the two composites of interchangers of three events; in a Gray category they
are equal (`Gens2G.blk_braid`). -/
def blkBraid (Φ : G.evalSeqTo y b R Z (L₁ ++ L₂) (Gens2G.cons_ok hL₁ hR₁ hL₂)
      (Gens2G.cons_tgt hR₁ hZ₂) ⟶
      G.evalSeqTo y b R Z (L₁' ++ L₂') (Gens2G.cons_ok hL₁' hR₁' hL₂')
        (Gens2G.cons_tgt hR₁' hZ₂')) :
    eqToHom (G.evalSeqTo_append' (A := [(U.length, i)])
        (Gens2G.ord1_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.ord1_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂))
        (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL₁)) (Gens2G.single_tgt hst)
        (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.shift_tgt (U := U ++ T.cospans) (Gens2G.cons_ok hL₁ hR₁ hL₂)
          (Gens2G.cons_tgt hR₁ hZ₂))) ≫
      G.evalSeqTo a b _ _ [(U.length, i)]
          (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL₁)) (Gens2G.single_tgt hst) ⊲
        G.liftL (Gens2G.wEnd_cat hU hT) (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)
          (Gens2G.cons_ok hL₁' hR₁' hL₂') (Gens2G.cons_tgt hR₁' hZ₂') Φ ≫
      eqToHom (G.evalSeqTo_append' (A := [(U.length, i)])
        (Gens2G.ord1_ok hst hU hx hS hT (Gens2G.cons_ok hL₁' hR₁' hL₂'))
        (Gens2G.ord1_tgt hst (Gens2G.cons_ok hL₁' hR₁' hL₂') (Gens2G.cons_tgt hR₁' hZ₂'))
        (Gens2G.single_ok hst hU hx hS hT (seqOK.src_end P hL₁)) (Gens2G.single_tgt hst)
        (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) (Gens2G.cons_ok hL₁' hR₁' hL₂'))
        (Gens2G.shift_tgt (U := U ++ T.cospans) (Gens2G.cons_ok hL₁' hR₁' hL₂')
          (Gens2G.cons_tgt hR₁' hZ₂'))).symm ≫
      (eqToHom (G.cons_c₁ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂') ≫
        (G.blk hst hU hx hS hT hL₁' hR₁').hom ⊳
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂')
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂')
            (Gens2G.shift_tgt (U := U ++ T.cospans) hL₂' hZ₂') ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂') ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁')
            (shiftEvs (U ++ S.cospans).length L₁')
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL₁')
            (Gens2G.shift_tgt (U := U ++ S.cospans) hL₁' hR₁') ⊲
          (G.blk hst hU hx hS hT hL₂' hZ₂').hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂')) ≅
    (eqToHom (G.cons_c₁ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        (G.blk hst hU hx hS hT hL₁ hR₁).hom ⊳
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hT) hL₂)
            (Gens2G.shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
            (shiftEvs (U ++ S.cospans).length L₁)
            (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) hL₁)
            (Gens2G.shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ⊲
          (G.blk hst hU hx hS hT hL₂ hZ₂).hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂)) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)])
        (Gens2G.ord2_ok hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.ord2_tgt hst (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂))
        (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) (Gens2G.cons_ok hL₁ hR₁ hL₂))
        (Gens2G.shift_tgt (U := U ++ S.cospans) (Gens2G.cons_ok hL₁ hR₁ hL₂)
          (Gens2G.cons_tgt hR₁ hZ₂))
        (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL₂ hZ₂)) (Gens2G.single_tgt hst)) ≫
      G.liftL (Gens2G.wEnd_cat hU hS) (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)
          (Gens2G.cons_ok hL₁' hR₁' hL₂') (Gens2G.cons_tgt hR₁' hZ₂') Φ ⊳
        G.evalSeqTo a b _ _ [(U.length, i)]
          (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL₂ hZ₂)) (Gens2G.single_tgt hst) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)])
        (Gens2G.ord2_ok hst hU hx hS hT (Gens2G.cons_ok hL₁' hR₁' hL₂'))
        (Gens2G.ord2_tgt hst (Gens2G.cons_ok hL₁' hR₁' hL₂') (Gens2G.cons_tgt hR₁' hZ₂'))
        (Gens2G.seqOK_whiskerL (Gens2G.wEnd_cat hU hS) (Gens2G.cons_ok hL₁' hR₁' hL₂'))
        (Gens2G.shift_tgt (U := U ++ S.cospans) (Gens2G.cons_ok hL₁' hR₁' hL₂')
          (Gens2G.cons_tgt hR₁' hZ₂'))
        (Gens2G.single_ok hst hU hx hS hT (Gens2G.tgtZ hL₂ hZ₂)) (Gens2G.single_tgt hst)).symm :=
  eqToIso (by rw [G.blk_append hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂']; rfl) ≪≫
    G.blkNat hst hU hx hS hT (Gens2G.cons_ok hL₁ hR₁ hL₂) (Gens2G.cons_tgt hR₁ hZ₂)
      (Gens2G.cons_ok hL₁' hR₁' hL₂') (Gens2G.cons_tgt hR₁' hZ₂') Φ ≪≫
    eqToIso (by rw [G.blk_append hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂]; rfl)

end Braid

end Gens2S

end Diagram.Internal.Eval
