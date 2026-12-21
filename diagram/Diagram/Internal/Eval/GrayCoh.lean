module

public import Diagram.Internal.Eval.Ichg

/-!
# Diagram.Internal.Eval.GrayCoh — Gray coherence for interchangers of events (PLAN §7.1 K1)

In a Gray category two composites of interchangers that reorder the same disjoint events agree.
This file proves the local relations that generate that statement (Matsumoto's theorem then
reduces the general case to them):

* `Gens2G.blk`: the **block interchanger**. An event on the declared source `S` of a 2-generator
  at offset `|U|` in `U S R`, and events `L` on `R`, go in either order: `ord1` (the event, then
  `L`) and `ord2` (`L`, then the event). Its value is the Gray interchanger of the event's
  2-cell, whiskered by `U`, with the value of `L` (`val₁`, `val₂`). A single swap of two events
  is the case where `L` is one event.
* `Gens2G.blk_append`: the block interchanger of `L₁ ++ L₂` is that of `L₁`, then that of `L₂`
  (`interchange_comp_right`).
* `Gens2G.blk_nat`: it is natural in the block: a 3-cell between two blocks with the same end,
  lifted past the event's target (`liftL`) or source, commutes with it
  (`interchange_naturality_right`).
* `Gens2G.blk_braid`: the **braid relation**, from the two. With single events and the
  interchanger of the block's two events as the 3-cell, this is the three-event Yang–Baxter
  relation.
* `Gens2G.far_comm`: **far-apart 3-cells commute**: 3-cells in an event context (`inCtx`) on two
  disjoint stretches of an event list, in either order (`whisker_exchange` in the hom
  2-category).

The proofs instantiate statements in an arbitrary Gray category (`gray_blk_cons`,
`gray_blk_nat`) or strict 2-category (`strict_far_comm`). Each of these takes the values of the
event lists as variables with defining equations, so that the transports can be eliminated by
`subst`.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u

section Cat

variable {C : Type*} [Category C]

/-- Two morphisms between transports, rebracketed. -/
theorem eqToHom_two {X₀ X₁ X₂ X₃ X₄ Y₀ : C} (A : X₁ ⟶ X₂) (B : X₂ ⟶ X₃)
    (p : X₀ = X₁) (q : X₃ = X₄) (r : X₄ = Y₀) (p' : X₀ = X₁) (q' : X₃ = Y₀) :
    (eqToHom p ≫ A ≫ B ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ A ≫ B ≫ eqToHom q' := by
  simp

theorem eqToHom_two' {X₀ X₁ X₂ X₃ X₅ X₆ X₇ Y₀ : C} (A : X₁ ⟶ X₂) (B : X₂ ⟶ X₅)
    (p : X₀ = X₁) (q : X₂ = X₃) (r₁ : X₃ = X₂) (r₂ : X₅ = X₆) (r₃ : X₆ = X₇) (r₄ : X₇ = Y₀)
    (p' : X₀ = X₁) (s : X₅ = Y₀) :
    eqToHom p ≫ A ≫ eqToHom q ≫ ((eqToHom r₁ ≫ B ≫ eqToHom r₂) ≫ eqToHom r₃) ≫ eqToHom r₄ =
      eqToHom p' ≫ A ≫ B ≫ eqToHom s := by
  simp

/-- Two morphisms with transports between them, on both sides. -/
theorem eqToHom_core {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₀ Y₁ Y₂ Y₃ : C} (A : X₂ ⟶ X₃) (B : X₄ ⟶ X₅)
    (p₁ : X₀ = X₁) (p₂ : X₁ = X₂) (q : X₃ = X₄) (r : X₅ = X₆)
    (p₁' : X₀ = Y₀) (p₂' : Y₀ = X₂) (q₁ : X₃ = Y₁) (q₂ : Y₁ = Y₂) (q₃ : Y₂ = X₄)
    (r₁ : X₅ = Y₃) (r₂ : Y₃ = X₆) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ A ≫ eqToHom q ≫ B ≫ eqToHom r =
      eqToHom p₁' ≫ eqToHom p₂' ≫ A ≫ eqToHom q₁ ≫ eqToHom q₂ ≫ eqToHom q₃ ≫ B ≫
        eqToHom r₁ ≫ eqToHom r₂ := by
  simp

/-- A commuting square, with transports around and between its sides. -/
theorem eqToHom_square {X₀ X₁ X₁' X₂ Y₁ Y₂ Y₃ Y₄ X₃ Z₁ Z₂ Z₃ V₁ W : C} {A : X₂ ⟶ Y₁}
    {B : Y₁ ⟶ X₃} {A' : X₂ ⟶ Z₁} {B' : Z₁ ⟶ X₃} (h : A ≫ B = A' ≫ B')
    (p₁ : X₀ = X₁) (p₂ : X₁ = X₂) (m₁ : Y₁ = Y₂) (m₂ : Y₂ = Y₃) (m₃ : Y₃ = Y₄) (m₄ : Y₄ = Y₁)
    (r : X₃ = W)
    (p₁' : X₀ = X₁') (p₂' : X₁' = X₂) (n₁ : Z₁ = Z₂) (n₂ : Z₂ = Z₃) (n₃ : Z₃ = Z₁)
    (r₁ : X₃ = V₁) (r₂ : V₁ = W) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ A ≫ eqToHom m₁ ≫ eqToHom m₂ ≫ eqToHom m₃ ≫ eqToHom m₄ ≫ B ≫
        eqToHom r =
      eqToHom p₁' ≫ eqToHom p₂' ≫ A' ≫ eqToHom n₁ ≫ eqToHom n₂ ≫ eqToHom n₃ ≫ B' ≫
        eqToHom r₁ ≫ eqToHom r₂ := by
  subst p₁ p₂ r m₁ m₂ m₃ n₁ n₂ r₁
  simpa using h

theorem eqToHom_one {X₀ X₁ X₂ X₃ Y₀ : C} (A : X₁ ⟶ X₂) (p : X₀ = X₁) (q : X₂ = X₃)
    (r : X₃ = Y₀) (p' : X₀ = X₁) (q' : X₂ = Y₀) :
    (eqToHom p ≫ A ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ A ≫ eqToHom q' := by
  simp

/-- A commuting square with transports around it. -/
theorem eqToHom_square₂ {X₀ X₁ Y X₂ X₃ Z : C} {A : X₁ ⟶ Y} {B : Y ⟶ X₂} {A' : X₁ ⟶ Z}
    {B' : Z ⟶ X₂} (h : A ≫ B = A' ≫ B') (p : X₀ = X₁) (m : Y = Y) (r : X₂ = X₃)
    (p' : X₀ = X₁) (n : Z = Z) (r' : X₂ = X₃) :
    eqToHom p ≫ A ≫ eqToHom m ≫ B ≫ eqToHom r = eqToHom p' ≫ A' ≫ eqToHom n ≫ B' ≫ eqToHom r' := by
  subst p r
  simpa using h

end Cat

section GrayLemmas

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- Right whiskering of a 2-cell by a 1-cell that equals an identity. -/
theorem gray_whiskerRight_of_eq_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) {Y : b ⟶ b}
    (p : Y = 𝟙 b) : η ⊳ Y = eqToHom (by rw [p, Category.comp_id]) ≫ η ≫
      eqToHom (by rw [p, Category.comp_id]) := by
  subst p; exact whiskerRight_id η

/-- Left whiskering by equal 1-cells. -/
theorem gray_whiskerLeft_congr {a b c : B} {f f' : a ⟶ b} (e : f = f') {g h : b ⟶ c}
    (β : g ⟶ h) : f ⊲ β = eqToHom (by rw [e]) ≫ f' ⊲ β ≫ eqToHom (by rw [e]) := by
  subst e; simp

/-- Right whiskering by equal 1-cells. -/
theorem gray_whiskerRight_congr {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) {h h' : b ⟶ c}
    (e : h = h') : η ⊳ h = eqToHom (by rw [e]) ≫ η ⊳ h' ≫ eqToHom (by rw [e]) := by
  subst e; simp

end GrayLemmas

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B)

theorem evalSeq_single {a b : Nat} {w : Word} {e : Event} (h : seqOK P a b w [e]) :
    G.evalSeq a b w [e] h = G.evalEv a b w e h.1 := Category.comp_id _

theorem evalSeqTo_rfl {a b : Nat} {w : Word} {es : List Event} (h : seqOK P a b w es) :
    G.evalSeqTo a b w _ es h rfl = G.evalSeq a b w es h := Category.comp_id _

section WhiskerL

variable {U : Word} {a x b : Nat} (hU : wEnd P a U = some x)

include hU in
omit G in
theorem wEnd_cat {W : Word} (hW : wEnd P x W = some b) : wEnd P a (U ++ W) = some b := by
  rw [wEnd_append_of P W hU]; exact hW

omit G in
theorem seqApply_whiskerL {W : Word} {es : List Event} (h : seqOK P x b W es) :
    seqApply P (U ++ W) (shiftEvs U.length es) = U ++ seqApply P W es := by
  have := seqApply_whisker P (u := U) (v := []) h
  simpa using this

/-- Events shifted past a left context `U`, with no right context. -/
theorem evalSeq_whiskerL {W : Word} {es : List Event} (h : seqOK P x b W es)
    (h' : seqOK P a b (U ++ W) (shiftEvs U.length es)) :
    G.evalSeq a b _ _ h' =
      eqToHom (G.evalW_append U W hU _) ≫ G.evalW a U x hU ⊲ G.evalSeq x b W es h ≫
        eqToHom ((G.evalW_append U _ hU (wEnd_cat hU (seqOK.tgt_end P h))).symm.trans
          (G.evalW_congr (seqApply_whiskerL h).symm _ _)) := by
  have hW : U ++ W = U ++ W ++ [] := by simp
  have hv : wEnd P b ([] : Word) = some b := rfl
  rw [G.evalSeq_congrW hW _ (seqOK_whisker P hU hv h), G.evalSeq_whisker hU hv h]
  rw [gray_whiskerRight_of_eq_id _ (show G.evalW b [] b hv = 𝟙 _ from rfl)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

omit G in
include hU in
theorem seqOK_whiskerL {W : Word} {es : List Event} (h : seqOK P x b W es) :
    seqOK P a b (U ++ W) (shiftEvs U.length es) := by
  have := seqOK_whisker P (u := U) (v := []) hU (rfl : wEnd P b [] = some b) h
  simpa using this

end WhiskerL

/-! ## The block interchanger -/

section Block

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}

/-- An event on `S` at `|U|`, then events `L` on `R`, after it. -/
def ord1 (U : Word) (i : Nat) (T : Diag 1) (L : List Event) : List Event :=
  (U.length, i) :: shiftEvs (U ++ T.cospans).length L

/-- Events `L` on `R`, then an event on `S` at `|U|`. -/
def ord2 (U : Word) (i : Nat) (S : Diag 1) (L : List Event) : List Event :=
  shiftEvs (U ++ S.cospans).length L ++ [(U.length, i)]

variable (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L : List Event}
  (hL : seqOK P y b R L) {Z : Word} (hZ : seqApply P R L = Z)

omit G
include hst hU hx hS hT hL

theorem ord1_ok : seqOK P a b (U ++ S.cospans ++ R) (ord1 U i T L) := by
  refine ⟨evOK_of_split P hst hU hx hS hT (seqOK.src_end P hL), ?_⟩
  rw [evApply_split P hst]
  exact seqOK_whiskerL (wEnd_cat hU hT) hL

omit hU hx hS hT in
include hZ in
theorem ord1_tgt : seqApply P (U ++ S.cospans ++ R) (ord1 U i T L) =
    U ++ T.cospans ++ Z := by
  subst hZ
  show seqApply P (evApply P _ _) _ = _
  rw [evApply_split P hst]
  exact seqApply_whiskerL hL

theorem ord2_ok : seqOK P a b (U ++ S.cospans ++ R) (ord2 U i S L) := by
  refine (seqOK_append P).mpr ⟨seqOK_whiskerL (wEnd_cat hU hS) hL, ?_⟩
  rw [seqApply_whiskerL hL]
  refine ⟨evOK_of_split P hst hU hx hS hT (seqOK.tgt_end P hL), ?_⟩
  show wEnd P a _ = some b
  rw [evApply_split P hst]
  exact wEnd_cat (wEnd_cat hU hT) (seqOK.tgt_end P hL)

omit hU hx hS hT in
include hZ in
theorem ord2_tgt : seqApply P (U ++ S.cospans ++ R) (ord2 U i S L) =
    U ++ T.cospans ++ Z := by
  subst hZ
  rw [ord2, seqApply_append, seqApply_whiskerL hL]
  exact evApply_split P hst

omit hst hU hx hS hT in
include hZ in
theorem tgtZ : wEnd P y Z = some b := hZ ▸ seqOK.tgt_end P hL

end Block

section BlockVal

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L : List Event}
  (hL : seqOK P y b R L) {Z : Word} (hZ : seqApply P R L = Z)

/-- The 2-cell of the block's event, whiskered by its left context. -/
abbrev blkη := G.evalW a U x hU ⊲ G.hom2 i S T hst x y hx hS hT

theorem val₁ (p : G.evalW a (U ++ S.cospans ++ R) b (seqOK.src_end P (ord1_ok hst hU hx hS hT hL)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL))
    (q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫
        G.evalW y Z b (tgtZ hL hZ) =
      G.evalW a (U ++ T.cospans ++ Z) b
        (wEnd_cat (wEnd_cat hU hT) (tgtZ hL hZ))) :
    G.evalSeqTo a b _ _ (ord1 U i T L) (ord1_ok hst hU hx hS hT hL) (ord1_tgt hst hL hZ) =
      eqToHom p ≫ ((G.blkη hst hU hx hS hT ⊳ G.evalW y R b (seqOK.src_end P hL) ≫
        (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ⊲ G.evalSeqTo y b R Z L hL hZ) ≫ eqToHom q) := by
  subst hZ
  rw [evalSeqTo_rfl]
  have h1 := ord1_ok hst hU hx hS hT hL
  have hx' : wEnd P a ((U ++ S.cospans ++ R).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ R).drop (U.length + S.cospans.length)) = some b := by
    rw [List.drop_left' (by simp)]; exact seqOK.src_end P hL
  unfold evalSeqTo
  change (G.evalEv a b _ _ h1.1 ≫ G.evalSeq a b _ _ h1.2) ≫ _ = _
  rw [G.evalEv_split h1.1 hst hx' hS hx hT hv (G.evalW_congr (by simp [List.append_assoc]) _ hU)
      (G.evalW_congr (List.drop_left' (by simp)) _ (seqOK.src_end P hL)),
    G.evalSeq_congrW (evApply_split P hst) _ (seqOK_whiskerL (wEnd_cat hU hT) hL),
    G.evalSeq_whiskerL (wEnd_cat hU hT) hL,
    gray_whiskerLeft_congr (G.evalW_append U T.cospans hU (wEnd_cat hU hT))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact eqToHom_two (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _ _

theorem val₂ (p : G.evalW a (U ++ S.cospans ++ R) b (seqOK.src_end P (ord1_ok hst hU hx hS hT hL)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL))
    (q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫
        G.evalW y Z b (tgtZ hL hZ) =
      G.evalW a (U ++ T.cospans ++ Z) b
        (wEnd_cat (wEnd_cat hU hT) (tgtZ hL hZ))) :
    G.evalSeqTo a b _ _ (ord2 U i S L) (ord2_ok hst hU hx hS hT hL) (ord2_tgt hst hL hZ) =
      eqToHom p ≫ (((G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ⊲ G.evalSeqTo y b R Z L hL hZ ≫
        G.blkη hst hU hx hS hT ⊳ G.evalW y Z b (tgtZ hL hZ)) ≫
        eqToHom q) := by
  subst hZ
  rw [evalSeqTo_rfl]
  have h2 := ord2_ok hst hU hx hS hT hL
  have hZ := seqOK.tgt_end P hL
  have hA := (seqOK_append P).mp h2
  have hB : seqOK P a b (U ++ S.cospans ++ seqApply P R L) [(U.length, i)] := by
    rw [← seqApply_whiskerL hL]; exact hA.2
  have hx' : wEnd P a ((U ++ S.cospans ++ seqApply P R L).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ seqApply P R L).drop (U.length + S.cospans.length)) =
      some b := by
    rw [List.drop_left' (by simp)]; exact hZ
  unfold evalSeqTo ord2
  rw [G.evalSeq_append _ _ _ h2, G.evalSeq_whiskerL (wEnd_cat hU hS) hL,
    G.evalSeq_congrW (seqApply_whiskerL hL) _ hB]
  rw [G.evalSeq_single, G.evalEv_split hB.1 hst hx' hS hx hT hv (G.evalW_congr (by simp [List.append_assoc]) _ hU)
      (G.evalW_congr (List.drop_left' (by simp)) _ hZ),
    gray_whiskerLeft_congr (G.evalW_append U S.cospans hU (wEnd_cat hU hS))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact eqToHom_two' (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _ _ _ _ _

theorem blk_p : G.evalW a (U ++ S.cospans ++ R) b (seqOK.src_end P (ord1_ok hst hU hx hS hT hL)) =
    (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b (seqOK.src_end P hL) :=
  (G.evalW_append₃ _ _ _ hU hS (seqOK.src_end P hL) _).trans (Category.assoc _ _ _).symm

omit hst hx hS in
include hZ in
theorem blk_q : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫
      G.evalW y Z b (tgtZ hL hZ) =
    G.evalW a (U ++ T.cospans ++ Z) b
      (wEnd_cat (wEnd_cat hU hT) (tgtZ hL hZ)) :=
  (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hT (tgtZ hL hZ) _).symm

/-- **The block interchanger**: the event on `S` at `|U|`, then the events `L` on the word `R`
to its right, against `L` first, then the event. Its value is the Gray interchanger of the
event's 2-cell (whiskered by `U`) with the value of `L`. -/
def blk : G.evalSeqTo a b _ _ (ord1 U i T L) (ord1_ok hst hU hx hS hT hL) (ord1_tgt hst hL hZ) ≅
    G.evalSeqTo a b _ _ (ord2 U i S L) (ord2_ok hst hU hx hS hT hL) (ord2_tgt hst hL hZ) :=
  eqToIso (G.val₁ hst hU hx hS hT hL hZ (G.blk_p hst hU hx hS hT hL) (G.blk_q hU hT hL hZ)) ≪≫
    Bicategory.whiskerLeftIso (eqToHom (G.blk_p hst hU hx hS hT hL))
      (Bicategory.whiskerRightIso
        (interchange (G.blkη hst hU hx hS hT) (G.evalSeqTo y b R Z L hL hZ))
        (eqToHom (G.blk_q hU hT hL hZ))) ≪≫
    eqToIso (G.val₂ hst hU hx hS hT hL hZ (G.blk_p hst hU hx hS hT hL) (G.blk_q hU hT hL hZ)).symm

end BlockVal

end Gens2G


section Abstract

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- The block interchanger of a 2-cell `η` with a composite `β₁ ≫ β₂`, against the two block
interchangers, in transported form. -/
theorem gray_blk_cons {a y b : B} {F F' : a ⟶ y} (η : F ⟶ F') {R R₁ Z : y ⟶ b}
    (β₁ : R ⟶ R₁) (β₂ : R₁ ⟶ Z) (β : R ⟶ Z) (hβ : β = β₁ ≫ β₂)
    {Wsrc WT WS Wend : a ⟶ b} (p : Wsrc = F ≫ R) (q₁ : F' ≫ R₁ = WT) (p₂ : WS = F ≫ R₁)
    (q : F' ≫ Z = Wend)
    {O1 O2 : Wsrc ⟶ Wend} {A1 A2 : Wsrc ⟶ WT} {B1 B2 : WS ⟶ Wend}
    {V₁ : Wsrc ⟶ WS} {V₂ : WT ⟶ Wend}
    (o1 : O1 = eqToHom p ≫ ((η ⊳ R ≫ F' ⊲ β) ≫ eqToHom q))
    (o2 : O2 = eqToHom p ≫ ((F ⊲ β ≫ η ⊳ Z) ≫ eqToHom q))
    (a1 : A1 = eqToHom p ≫ ((η ⊳ R ≫ F' ⊲ β₁) ≫ eqToHom q₁))
    (a2 : A2 = eqToHom p ≫ ((F ⊲ β₁ ≫ η ⊳ R₁) ≫ eqToHom q₁))
    (b1 : B1 = eqToHom p₂ ≫ ((η ⊳ R₁ ≫ F' ⊲ β₂) ≫ eqToHom q))
    (b2 : B2 = eqToHom p₂ ≫ ((F ⊲ β₂ ≫ η ⊳ Z) ≫ eqToHom q))
    {G H : a ⟶ y} (hG : G = F') (hH : H = F)
    (r : WT = G ≫ R₁) (r' : G ≫ Z = Wend) (v₂ : V₂ = eqToHom r ≫ G ⊲ β₂ ≫ eqToHom r')
    (s : Wsrc = H ≫ R) (s' : H ≫ R₁ = WS) (v₁ : V₁ = eqToHom s ≫ H ⊲ β₁ ≫ eqToHom s')
    (c₁ : O1 = A1 ≫ V₂) (c₂ : A2 ≫ V₂ = V₁ ≫ B1) (c₃ : V₁ ≫ B2 = O2) :
    (eqToIso o1 ≪≫ Bicategory.whiskerLeftIso (eqToHom p)
        (Bicategory.whiskerRightIso (interchange η β) (eqToHom q)) ≪≫ eqToIso o2.symm).hom =
      eqToHom c₁ ≫
        (eqToIso a1 ≪≫ Bicategory.whiskerLeftIso (eqToHom p)
          (Bicategory.whiskerRightIso (interchange η β₁) (eqToHom q₁)) ≪≫ eqToIso a2.symm).hom ▷ V₂ ≫
        eqToHom c₂ ≫
        V₁ ◁ (eqToIso b1 ≪≫ Bicategory.whiskerLeftIso (eqToHom p₂)
          (Bicategory.whiskerRightIso (interchange η β₂) (eqToHom q)) ≪≫ eqToIso b2.symm).hom ≫
        eqToHom c₃ := by
  subst hG hH hβ o1 o2 a1 a2 b1 b2 v₁ v₂ p q₁ p₂ q
  simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  rw [interchange_comp_right]
  simp [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]
  exact eqToHom_core _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The block interchanger is natural in the block: a 3-cell `Φ` between the values of two
blocks, lifted to either side of the event, commutes with the block interchangers. -/
theorem gray_blk_nat {a y b : B} {F F' : a ⟶ y} (η : F ⟶ F') {R Z : y ⟶ b}
    {β β' : R ⟶ Z} (Φ : β ⟶ β') {G H : a ⟶ y} (hG : G = F') (hH : H = F)
    {Wsrc WT WS Wend : a ⟶ b} (p : Wsrc = F ≫ R) (q : F' ≫ Z = Wend)
    (rT : WT = F' ≫ R) (sZ : F ≫ Z = WS)
    {O1 O2 O1' O2' : Wsrc ⟶ Wend} {E : Wsrc ⟶ WT} {E' : WS ⟶ Wend} {V V' : WT ⟶ Wend}
    {VS VS' : Wsrc ⟶ WS}
    (o1 : O1 = eqToHom p ≫ ((η ⊳ R ≫ F' ⊲ β) ≫ eqToHom q))
    (o2 : O2 = eqToHom p ≫ ((F ⊲ β ≫ η ⊳ Z) ≫ eqToHom q))
    (o1' : O1' = eqToHom p ≫ ((η ⊳ R ≫ F' ⊲ β') ≫ eqToHom q))
    (o2' : O2' = eqToHom p ≫ ((F ⊲ β' ≫ η ⊳ Z) ≫ eqToHom q))
    (e : E = eqToHom p ≫ η ⊳ R ≫ eqToHom rT.symm) (e' : E' = eqToHom sZ.symm ≫ η ⊳ Z ≫ eqToHom q)
    (r₀ : WT = G ≫ R) (r₁ : G ≫ Z = Wend)
    (v : V = eqToHom r₀ ≫ G ⊲ β ≫ eqToHom r₁) (v' : V' = eqToHom r₀ ≫ G ⊲ β' ≫ eqToHom r₁)
    (s₀ : Wsrc = H ≫ R) (s₁ : H ≫ Z = WS)
    (vs : VS = eqToHom s₀ ≫ H ⊲ β ≫ eqToHom s₁) (vs' : VS' = eqToHom s₀ ≫ H ⊲ β' ≫ eqToHom s₁)
    (c₁ : O1 = E ≫ V) (c₂ : E ≫ V' = O1') (c₃ : O2 = VS ≫ E') (c₄ : VS' ≫ E' = O2') :
    eqToHom c₁ ≫ E ◁ (eqToHom v ≫ eqToHom r₀ ◁ (G ⊲₃ Φ) ▷ eqToHom r₁ ≫ eqToHom v'.symm) ≫
        eqToHom c₂ ≫
        (eqToIso o1' ≪≫ Bicategory.whiskerLeftIso (eqToHom p)
          (Bicategory.whiskerRightIso (interchange η β') (eqToHom q)) ≪≫ eqToIso o2'.symm).hom =
      (eqToIso o1 ≪≫ Bicategory.whiskerLeftIso (eqToHom p)
          (Bicategory.whiskerRightIso (interchange η β) (eqToHom q)) ≪≫ eqToIso o2.symm).hom ≫
        eqToHom c₃ ≫ (eqToHom vs ≫ eqToHom s₀ ◁ (H ⊲₃ Φ) ▷ eqToHom s₁ ≫ eqToHom vs'.symm) ▷ E' ≫
        eqToHom c₄ := by
  subst hG hH o1 o2 o1' o2' e e' v v' vs vs' p q rT sZ
  simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  have hn := interchange_naturality_right η Φ
  simp [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]
  exact eqToHom_square hn _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Abstract

section FarAbstract

variable {𝒞 : Type u} [Bicategory.{w₃, w₂} 𝒞] [Bicategory.Strict 𝒞]

theorem strict_whiskerLeft_whiskerRight {V₀ V₁ V₂ V₃ : 𝒞} (A : V₀ ⟶ V₁) {X X' : V₁ ⟶ V₂}
    (θ : X ⟶ X') (K : V₂ ⟶ V₃) :
    A ◁ (θ ▷ K) = eqToHom (Category.assoc A X K).symm ≫ (A ◁ θ) ▷ K ≫
      eqToHom (Category.assoc A X' K) := by
  simp [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso]

theorem strict_comp_whiskerLeft {V₀ V₁ V₂ V₃ V₄ : 𝒞} (A : V₀ ⟶ V₁) (X : V₁ ⟶ V₂)
    {C : V₂ ⟶ V₃} {K K' : V₃ ⟶ V₄} (ξ : K ⟶ K') :
    (A ≫ X ≫ C) ◁ ξ = eqToHom (by simp) ≫ (A ≫ X) ◁ (C ◁ ξ) ≫ eqToHom (by simp) := by
  simp [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso]

/-- **Far-apart 3-cells commute**, in a strict 2-category, with transports. -/
theorem strict_far_comm {V₀ V₁ V₂ V₃ V₄ V₅ : 𝒞} (A : V₀ ⟶ V₁) {X X' : V₁ ⟶ V₂} (θ₁ : X ⟶ X')
    (C : V₂ ⟶ V₃) {Y Y' : V₃ ⟶ V₄} (θ₂ : Y ⟶ Y') (D : V₄ ⟶ V₅)
    {K K' : V₂ ⟶ V₅} (k : K = C ≫ Y ≫ D) (k' : K' = C ≫ Y' ≫ D)
    {M M' : V₀ ⟶ V₃} (m : M = A ≫ X ≫ C) (m' : M' = A ≫ X' ≫ C)
    {T₀ T₀' T₁ T₁' T₂ T₂' T₃ T₃' : V₀ ⟶ V₅}
    (t₀ : T₀ = A ≫ X ≫ K) (t₀' : T₀' = M ≫ Y ≫ D) (t₁ : T₁ = A ≫ X' ≫ K)
    (t₁' : T₁' = M' ≫ Y ≫ D) (t₂ : T₂ = A ≫ X ≫ K') (t₂' : T₂' = M ≫ Y' ≫ D)
    (t₃ : T₃ = A ≫ X' ≫ K') (t₃' : T₃' = M' ≫ Y' ≫ D)
    (c₀ : T₀ = T₀') (c₁ : T₁ = T₁') (c₂ : T₂' = T₂) (c₃ : T₃' = T₃) :
    (eqToHom t₀ ≫ A ◁ (θ₁ ▷ K) ≫ eqToHom t₁.symm) ≫ eqToHom c₁ ≫
        (eqToHom t₁' ≫ M' ◁ (θ₂ ▷ D) ≫ eqToHom t₃'.symm) ≫ eqToHom c₃ =
      eqToHom c₀ ≫ (eqToHom t₀' ≫ M ◁ (θ₂ ▷ D) ≫ eqToHom t₂'.symm) ≫ eqToHom c₂ ≫
        (eqToHom t₂ ≫ A ◁ (θ₁ ▷ K') ≫ eqToHom t₃.symm) := by
  subst k k' m m' t₀ t₀' t₁ t₁' t₂ t₂' t₃ t₃'
  rw [strict_whiskerLeft_whiskerRight A θ₁, strict_whiskerLeft_whiskerRight A θ₁,
    strict_comp_whiskerLeft A X', strict_comp_whiskerLeft A X]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact eqToHom_square₂ (Bicategory.whisker_exchange _ _).symm _ _ _ _ _ _

end FarAbstract



namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
  (G : Gens2G P B)

/-- A concatenation of events, through any intermediate word. -/
theorem evalSeqTo_append' {a b : Nat} {w W₁ F : Word} {A C : List Event}
    (h : seqOK P a b w (A ++ C)) (hF : seqApply P w (A ++ C) = F) (hA : seqOK P a b w A)
    (hW₁ : seqApply P w A = W₁) (hC : seqOK P a b W₁ C) (hF₁ : seqApply P W₁ C = F) :
    G.evalSeqTo a b w F (A ++ C) h hF =
      G.evalSeqTo a b w W₁ A hA hW₁ ≫ G.evalSeqTo a b W₁ F C hC hF₁ := by
  subst hW₁ hF₁
  unfold evalSeqTo
  rw [G.evalSeq_append w A C h]
  simp

section Lift

variable {U R Z : Word} {a x b : Nat} (hU : wEnd P a U = some x) {L : List Event}
  (hL : seqOK P x b R L) (hZ : seqApply P R L = Z)

omit G hU in
include hL hZ in
theorem shift_tgt : seqApply P (U ++ R) (shiftEvs U.length L) = U ++ Z := by
  rw [seqApply_whiskerL hL, hZ]

/-- The value of events past a left context `U`. -/
theorem valL (r₀ : G.evalW a (U ++ R) b (wEnd_cat hU (seqOK.src_end P hL)) =
      G.evalW a U x hU ≫ G.evalW x R b (seqOK.src_end P hL))
    (r₁ : G.evalW a U x hU ≫ G.evalW x Z b (tgtZ hL hZ) =
      G.evalW a (U ++ Z) b (wEnd_cat hU (tgtZ hL hZ))) :
    G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L) (seqOK_whiskerL hU hL)
        (shift_tgt (U := U) hL hZ) =
      eqToHom r₀ ≫ G.evalW a U x hU ⊲ G.evalSeqTo x b R Z L hL hZ ≫ eqToHom r₁ := by
  subst hZ
  rw [evalSeqTo_rfl]
  unfold evalSeqTo
  rw [G.evalSeq_whiskerL hU hL]
  simp

theorem liftL_r₀ : G.evalW a (U ++ R) b (wEnd_cat hU (seqOK.src_end P hL)) =
    G.evalW a U x hU ≫ G.evalW x R b (seqOK.src_end P hL) := G.evalW_append U R hU _

theorem liftL_r₁ : G.evalW a U x hU ≫ G.evalW x Z b (tgtZ hL hZ) =
    G.evalW a (U ++ Z) b (wEnd_cat hU (tgtZ hL hZ)) := (G.evalW_append U Z hU _).symm

/-- **A 3-cell past a left context**: a 3-cell between the values of two event lists on `R`,
whiskered by the value of `U`, between the values of the lists shifted past `U`. -/
def liftL {L' : List Event} (hL' : seqOK P x b R L') (hZ' : seqApply P R L' = Z)
    (Φ : G.evalSeqTo x b R Z L hL hZ ⟶ G.evalSeqTo x b R Z L' hL' hZ') :
    G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L) (seqOK_whiskerL hU hL)
        (shift_tgt (U := U) hL hZ) ⟶
      G.evalSeqTo a b (U ++ R) (U ++ Z) (shiftEvs U.length L') (seqOK_whiskerL hU hL')
        (shift_tgt (U := U) hL' hZ') :=
  eqToHom (G.valL hU hL hZ (G.liftL_r₀ hU hL) (G.liftL_r₁ hU hL hZ)) ≫
    eqToHom (G.liftL_r₀ hU hL) ◁ (G.evalW a U x hU ⊲₃ Φ) ▷ eqToHom (G.liftL_r₁ hU hL hZ) ≫
    eqToHom (G.valL hU hL' hZ' (G.liftL_r₀ hU hL) (G.liftL_r₁ hU hL hZ)).symm

end Lift

section BlockNat

variable {U R : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y)

omit G in
include hst hU hx hS hT in
theorem single_ok (hR : wEnd P y R = some b) :
    seqOK P a b (U ++ S.cospans ++ R) [(U.length, i)] := by
  refine ⟨evOK_of_split P hst hU hx hS hT hR, ?_⟩
  show wEnd P a _ = some b
  rw [evApply_split P hst]
  exact wEnd_cat (wEnd_cat hU hT) hR

omit G in
include hst in
theorem single_tgt : seqApply P (U ++ S.cospans ++ R) [(U.length, i)] = U ++ T.cospans ++ R :=
  evApply_split P hst

/-- The value of the block's event alone. -/
theorem valE (hR : wEnd P y R = some b)
    (p : G.evalW a (U ++ S.cospans ++ R) b (seqOK.src_end P (single_ok hst hU hx hS hT hR)) =
      (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y R b hR)
    (r : (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y R b hR =
      G.evalW a (U ++ T.cospans ++ R) b (wEnd_cat (wEnd_cat hU hT) hR)) :
    G.evalSeqTo a b _ _ [(U.length, i)] (single_ok hst hU hx hS hT hR) (single_tgt hst) =
      eqToHom p ≫ G.blkη hst hU hx hS hT ⊳ G.evalW y R b hR ≫ eqToHom r := by
  have h1 := single_ok hst hU hx hS hT hR
  have hx' : wEnd P a ((U ++ S.cospans ++ R).take U.length) = some x := by
    simpa [List.append_assoc] using hU
  have hv : wEnd P y ((U ++ S.cospans ++ R).drop (U.length + S.cospans.length)) = some b := by
    rw [List.drop_left' (by simp)]; exact hR
  unfold evalSeqTo
  rw [G.evalSeq_single, G.evalEv_split h1.1 hst hx' hS hx hT hv
    (G.evalW_congr (by simp [List.append_assoc]) _ hU) (G.evalW_congr (List.drop_left' (by simp)) _ hR)]
  exact eqToHom_one (C := G.obj a ⟶ G.obj b) _ _ _ _ _ _

end BlockNat


section BlockNat2

variable {U R Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L L' : List Event}
  (hL : seqOK P y b R L) (hZ : seqApply P R L = Z) (hL' : seqOK P y b R L')
  (hZ' : seqApply P R L' = Z)

/-- **The block interchanger is natural in the block.** A 3-cell `Φ` between the values of two
event lists on `R` with the same end, lifted after the event or before it, commutes with the
block interchangers (Gray: `interchange_naturality_right`). -/
theorem blk_nat (Φ : G.evalSeqTo y b R Z L hL hZ ⟶ G.evalSeqTo y b R Z L' hL' hZ') :
    eqToHom (G.evalSeqTo_append' (A := [(U.length, i)]) (ord1_ok hst hU hx hS hT hL)
        (ord1_tgt hst hL hZ) (single_ok hst hU hx hS hT (seqOK.src_end P hL)) (single_tgt hst)
        (seqOK_whiskerL (wEnd_cat hU hT) hL) (shift_tgt (U := U ++ T.cospans) hL hZ)) ≫
      G.evalSeqTo a b _ _ [(U.length, i)] (single_ok hst hU hx hS hT (seqOK.src_end P hL))
          (single_tgt hst) ◁ G.liftL (wEnd_cat hU hT) hL hZ hL' hZ' Φ ≫
      eqToHom (G.evalSeqTo_append' (A := [(U.length, i)]) (ord1_ok hst hU hx hS hT hL')
        (ord1_tgt hst hL' hZ') (single_ok hst hU hx hS hT (seqOK.src_end P hL)) (single_tgt hst)
        (seqOK_whiskerL (wEnd_cat hU hT) hL') (shift_tgt (U := U ++ T.cospans) hL' hZ')).symm ≫
      (G.blk hst hU hx hS hT hL' hZ').hom =
    (G.blk hst hU hx hS hT hL hZ).hom ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)]) (ord2_ok hst hU hx hS hT hL)
        (ord2_tgt hst hL hZ) (seqOK_whiskerL (wEnd_cat hU hS) hL)
        (shift_tgt (U := U ++ S.cospans) hL hZ) (single_ok hst hU hx hS hT (tgtZ hL hZ))
        (single_tgt hst)) ≫
      G.liftL (wEnd_cat hU hS) hL hZ hL' hZ' Φ ▷
        G.evalSeqTo a b _ _ [(U.length, i)] (single_ok hst hU hx hS hT (tgtZ hL hZ))
          (single_tgt hst) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)]) (ord2_ok hst hU hx hS hT hL')
        (ord2_tgt hst hL' hZ') (seqOK_whiskerL (wEnd_cat hU hS) hL')
        (shift_tgt (U := U ++ S.cospans) hL' hZ') (single_ok hst hU hx hS hT (tgtZ hL hZ))
        (single_tgt hst)).symm := by
  have p := G.blk_p hst hU hx hS hT hL
  have q := G.blk_q hU hT hL hZ
  have rT : G.evalW a (U ++ T.cospans ++ R) b (wEnd_cat (wEnd_cat hU hT) (seqOK.src_end P hL)) =
      (G.evalW a U x hU ≫ G.evalW x T.cospans y hT) ≫ G.evalW y R b (seqOK.src_end P hL) :=
    (G.evalW_append₃ _ _ _ hU hT (seqOK.src_end P hL) _).trans (Category.assoc _ _ _).symm
  have sZ : (G.evalW a U x hU ≫ G.evalW x S.cospans y hS) ≫ G.evalW y Z b (tgtZ hL hZ) =
      G.evalW a (U ++ S.cospans ++ Z) b (wEnd_cat (wEnd_cat hU hS) (tgtZ hL hZ)) :=
    (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hS (tgtZ hL hZ) _).symm
  exact gray_blk_nat (G.blkη hst hU hx hS hT) Φ (G.evalW_append U T.cospans hU (wEnd_cat hU hT))
    (G.evalW_append U S.cospans hU (wEnd_cat hU hS)) p q rT sZ
    (G.val₁ hst hU hx hS hT hL hZ p q) (G.val₂ hst hU hx hS hT hL hZ p q)
    (G.val₁ hst hU hx hS hT hL' hZ' p q) (G.val₂ hst hU hx hS hT hL' hZ' p q)
    (G.valE hst hU hx hS hT (seqOK.src_end P hL) p rT.symm)
    (G.valE hst hU hx hS hT (tgtZ hL hZ) sZ.symm q)
    (G.liftL_r₀ (wEnd_cat hU hT) hL) (G.liftL_r₁ (wEnd_cat hU hT) hL hZ)
    (G.valL (wEnd_cat hU hT) hL hZ _ _) (G.valL (wEnd_cat hU hT) hL' hZ' _ _)
    (G.liftL_r₀ (wEnd_cat hU hS) hL) (G.liftL_r₁ (wEnd_cat hU hS) hL hZ)
    (G.valL (wEnd_cat hU hS) hL hZ _ _) (G.valL (wEnd_cat hU hS) hL' hZ' _ _) _ _ _ _

end BlockNat2


section BlockCons

variable {U R R₁ Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y) {L₁ L₂ : List Event}
  (hL₁ : seqOK P y b R L₁) (hR₁ : seqApply P R L₁ = R₁) (hL₂ : seqOK P y b R₁ L₂)
  (hZ₂ : seqApply P R₁ L₂ = Z)

omit G

include hL₁ hR₁ hL₂ in
theorem cons_ok : seqOK P y b R (L₁ ++ L₂) := (seqOK_append P).mpr ⟨hL₁, hR₁ ▸ hL₂⟩

include hR₁ hZ₂ in
theorem cons_tgt : seqApply P R (L₁ ++ L₂) = Z := by rw [seqApply_append, hR₁, hZ₂]

theorem cons_l₁ : ord1 U i T (L₁ ++ L₂) = ord1 U i T L₁ ++ shiftEvs (U ++ T.cospans).length L₂ := by
  simp [ord1, shiftEvs_append]

theorem cons_l₂ : ord2 U i S L₁ ++ shiftEvs (U ++ T.cospans).length L₂ =
    shiftEvs (U ++ S.cospans).length L₁ ++ ord1 U i T L₂ := by
  simp [ord1, ord2]

theorem cons_l₃ : shiftEvs (U ++ S.cospans).length L₁ ++ ord2 U i S L₂ = ord2 U i S (L₁ ++ L₂) := by
  simp [ord2, shiftEvs_append]

include G hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂ in
/-- The first split of the long block. -/
theorem cons_c₁ :
    G.evalSeqTo a b _ _ (ord1 U i T (L₁ ++ L₂))
        (ord1_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂)) (ord1_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)) =
      G.evalSeqTo a b _ _ (ord1 U i T L₁) (ord1_ok hst hU hx hS hT hL₁) (ord1_tgt hst hL₁ hR₁) ≫
        G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
          (seqOK_whiskerL (wEnd_cat hU hT) hL₂) (shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) :=
  (G.evalSeqTo_congr cons_l₁ _ (cons_l₁ ▸ ord1_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂))
      _ (cons_l₁ ▸ ord1_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂))).trans
    (G.evalSeqTo_append' _ _ _ _ _ _)

include G hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂ in
theorem cons_c₂ :
    G.evalSeqTo a b _ _ (ord2 U i S L₁) (ord2_ok hst hU hx hS hT hL₁) (ord2_tgt hst hL₁ hR₁) ≫
        G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
          (seqOK_whiskerL (wEnd_cat hU hT) hL₂) (shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) =
      G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
          (shiftEvs (U ++ S.cospans).length L₁) (seqOK_whiskerL (wEnd_cat hU hS) hL₁)
          (shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ≫
        G.evalSeqTo a b _ _ (ord1 U i T L₂) (ord1_ok hst hU hx hS hT hL₂) (ord1_tgt hst hL₂ hZ₂) :=
  have h := (seqOK_append P).mpr ⟨ord2_ok hst hU hx hS hT hL₁,
    (ord2_tgt hst hL₁ hR₁).symm ▸ seqOK_whiskerL (wEnd_cat hU hT) hL₂⟩
  have hF : seqApply P (U ++ S.cospans ++ R)
      (ord2 U i S L₁ ++ shiftEvs (U ++ T.cospans).length L₂) = U ++ T.cospans ++ Z := by
    rw [seqApply_append, ord2_tgt hst hL₁ hR₁, shift_tgt (U := U ++ T.cospans) hL₂ hZ₂]
  (G.evalSeqTo_append' h hF _ _ _ _).symm.trans
    ((G.evalSeqTo_congr cons_l₂ h (cons_l₂ ▸ h) hF (cons_l₂ ▸ hF)).trans
      (G.evalSeqTo_append' _ _ _ _ _ _))

include G hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂ in
theorem cons_c₃ :
    G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
          (shiftEvs (U ++ S.cospans).length L₁) (seqOK_whiskerL (wEnd_cat hU hS) hL₁)
          (shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ≫
        G.evalSeqTo a b _ _ (ord2 U i S L₂) (ord2_ok hst hU hx hS hT hL₂) (ord2_tgt hst hL₂ hZ₂) =
      G.evalSeqTo a b _ _ (ord2 U i S (L₁ ++ L₂))
        (ord2_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂)) (ord2_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)) :=
  (G.evalSeqTo_append' (cons_l₃ ▸ ord2_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂))
      (cons_l₃ ▸ ord2_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)) _ _ _ _).symm.trans
    (G.evalSeqTo_congr cons_l₃ _ _ _ _)

include G in
/-- **The block interchanger of a concatenation** is the block interchanger of the first part,
then that of the second (Gray: `interchange_comp_right`). -/
theorem blk_append :
    (G.blk hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)).hom =
      eqToHom (G.cons_c₁ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        (G.blk hst hU hx hS hT hL₁ hR₁).hom ▷
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
            (seqOK_whiskerL (wEnd_cat hU hT) hL₂) (shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
            (shiftEvs (U ++ S.cospans).length L₁) (seqOK_whiskerL (wEnd_cat hU hS) hL₁)
            (shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ◁
          (G.blk hst hU hx hS hT hL₂ hZ₂).hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) := by
  have hL := cons_ok hL₁ hR₁ hL₂
  have hZ := cons_tgt hR₁ hZ₂
  have p := G.blk_p hst hU hx hS hT hL
  have q := G.blk_q hU hT hL hZ
  have q₁ := G.blk_q hU hT hL₁ hR₁
  have p₂ := G.blk_p (R := R₁) hst hU hx hS hT hL₂
  exact gray_blk_cons (G.blkη hst hU hx hS hT) _ _ _
    (G.evalSeqTo_append' hL hZ hL₁ hR₁ hL₂ hZ₂) p q₁ p₂ q
    (G.val₁ hst hU hx hS hT hL hZ p q) (G.val₂ hst hU hx hS hT hL hZ p q)
    (G.val₁ hst hU hx hS hT hL₁ hR₁ p q₁) (G.val₂ hst hU hx hS hT hL₁ hR₁ p q₁)
    (G.val₁ hst hU hx hS hT hL₂ hZ₂ p₂ q) (G.val₂ hst hU hx hS hT hL₂ hZ₂ p₂ q)
    (G.evalW_append U T.cospans hU (wEnd_cat hU hT)) (G.evalW_append U S.cospans hU (wEnd_cat hU hS))
    _ _ (G.valL (wEnd_cat hU hT) hL₂ hZ₂ (G.liftL_r₀ (wEnd_cat hU hT) hL₂)
      (G.liftL_r₁ (wEnd_cat hU hT) hL₂ hZ₂))
    _ _ (G.valL (wEnd_cat hU hS) hL₁ hR₁ (G.liftL_r₀ (wEnd_cat hU hS) hL₁)
      (G.liftL_r₁ (wEnd_cat hU hS) hL₁ hR₁)) _ _ _

end BlockCons


section Ctx

variable {a b : Nat} {w W₁ W₂ F : Word} {E₁ X X' E₂ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁) (hX : seqOK P a b W₁ X)
  (hW₂ : seqApply P W₁ X = W₂) (h₂ : seqOK P a b W₂ E₂) (hF : seqApply P W₂ E₂ = F)

omit G in
include h₁ hW₁ hX hW₂ h₂ in
theorem ctx_ok : seqOK P a b w (E₁ ++ (X ++ E₂)) :=
  (seqOK_append P).mpr ⟨h₁, hW₁ ▸ (seqOK_append P).mpr ⟨hX, hW₂ ▸ h₂⟩⟩

omit G in
include hW₁ hW₂ hF in
theorem ctx_tgt : seqApply P w (E₁ ++ (X ++ E₂)) = F := by
  rw [seqApply_append, seqApply_append, hW₁, hW₂, hF]

theorem ctx_split : G.evalSeqTo a b w F (E₁ ++ (X ++ E₂)) (ctx_ok h₁ hW₁ hX hW₂ h₂)
      (ctx_tgt hW₁ hW₂ hF) =
    G.evalSeqTo a b w W₁ E₁ h₁ hW₁ ≫ G.evalSeqTo a b W₁ W₂ X hX hW₂ ≫ G.evalSeqTo a b W₂ F E₂ h₂ hF := by
  rw [G.evalSeqTo_append' _ _ h₁ hW₁ ((seqOK_append P).mpr ⟨hX, hW₂ ▸ h₂⟩)
    (by rw [seqApply_append, hW₂, hF]), G.evalSeqTo_append' _ _ hX hW₂ h₂ hF]

/-- **A 3-cell in an event context**: a 3-cell between the values of `X` and `X'`, after the
events `E₁` and before the events `E₂`. -/
def inCtx (hX' : seqOK P a b W₁ X') (hW₂' : seqApply P W₁ X' = W₂)
    (Θ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂') :
    G.evalSeqTo a b w F (E₁ ++ (X ++ E₂)) (ctx_ok h₁ hW₁ hX hW₂ h₂) (ctx_tgt hW₁ hW₂ hF) ⟶
      G.evalSeqTo a b w F (E₁ ++ (X' ++ E₂)) (ctx_ok h₁ hW₁ hX' hW₂' h₂) (ctx_tgt hW₁ hW₂' hF) :=
  eqToHom (G.ctx_split h₁ hW₁ hX hW₂ h₂ hF) ≫
    G.evalSeqTo a b w W₁ E₁ h₁ hW₁ ◁ (Θ ▷ G.evalSeqTo a b W₂ F E₂ h₂ hF) ≫
    eqToHom (G.ctx_split h₁ hW₁ hX' hW₂' h₂ hF).symm

end Ctx


section Far

variable {a b : Nat} {w W₁ W₂ W₃ W₄ F : Word} {E₁ X X' C Y Y' E₃ : List Event}
  (h₁ : seqOK P a b w E₁) (hW₁ : seqApply P w E₁ = W₁)
  (hX : seqOK P a b W₁ X) (hW₂ : seqApply P W₁ X = W₂)
  (hX' : seqOK P a b W₁ X') (hW₂' : seqApply P W₁ X' = W₂)
  (hC : seqOK P a b W₂ C) (hW₃ : seqApply P W₂ C = W₃)
  (hY : seqOK P a b W₃ Y) (hW₄ : seqApply P W₃ Y = W₄)
  (hY' : seqOK P a b W₃ Y') (hW₄' : seqApply P W₃ Y' = W₄)
  (h₃ : seqOK P a b W₄ E₃) (hF : seqApply P W₄ E₃ = F)

omit G

theorem far_l {Xa Ya : List Event} :
    E₁ ++ (Xa ++ (C ++ (Ya ++ E₃))) = (E₁ ++ (Xa ++ C)) ++ (Ya ++ E₃) := by simp

include G in
/-- **Far-apart 3-cells commute**: a 3-cell on `X` and one on `Y`, with the events `C`
between them, in either order. -/
theorem far_comm (Θ₁ : G.evalSeqTo a b W₁ W₂ X hX hW₂ ⟶ G.evalSeqTo a b W₁ W₂ X' hX' hW₂')
    (Θ₂ : G.evalSeqTo a b W₃ W₄ Y hY hW₄ ⟶ G.evalSeqTo a b W₃ W₄ Y' hY' hW₄') :
    G.inCtx h₁ hW₁ hX hW₂ (ctx_ok hC hW₃ hY hW₄ h₃) (ctx_tgt hW₃ hW₄ hF) hX' hW₂' Θ₁ ≫
        eqToHom (G.evalSeqTo_congr (far_l (E₁ := E₁) (C := C) (E₃ := E₃)) _ _ _ _) ≫
        G.inCtx (ctx_ok h₁ hW₁ hX' hW₂' hC) (ctx_tgt hW₁ hW₂' hW₃) hY hW₄ h₃ hF hY' hW₄' Θ₂ ≫
        eqToHom (G.evalSeqTo_congr (far_l (E₁ := E₁) (C := C) (E₃ := E₃)).symm _ _ _ _) =
      eqToHom (G.evalSeqTo_congr (far_l (E₁ := E₁) (C := C) (E₃ := E₃)) _ _ _ _) ≫
        G.inCtx (ctx_ok h₁ hW₁ hX hW₂ hC) (ctx_tgt hW₁ hW₂ hW₃) hY hW₄ h₃ hF hY' hW₄' Θ₂ ≫
        eqToHom (G.evalSeqTo_congr (far_l (E₁ := E₁) (C := C) (E₃ := E₃)).symm _ _ _ _) ≫
        G.inCtx h₁ hW₁ hX hW₂ (ctx_ok hC hW₃ hY' hW₄' h₃) (ctx_tgt hW₃ hW₄' hF) hX' hW₂' Θ₁ := by
  exact strict_far_comm (G.evalSeqTo a b w W₁ E₁ h₁ hW₁) Θ₁ (G.evalSeqTo a b W₂ W₃ C hC hW₃) Θ₂
    (G.evalSeqTo a b W₄ F E₃ h₃ hF) (G.ctx_split hC hW₃ hY hW₄ h₃ hF)
    (G.ctx_split hC hW₃ hY' hW₄' h₃ hF) (G.ctx_split h₁ hW₁ hX hW₂ hC hW₃)
    (G.ctx_split h₁ hW₁ hX' hW₂' hC hW₃) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _)
    (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _)
    (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) (G.ctx_split _ _ _ _ _ _) _ _ _ _

end Far


section Braid

variable {U R R₁ R₁' Z : Word} {a x y b i : Nat} {S T : Diag 1}
  (hst : bd2 P .cell i = some (S, T)) (hU : wEnd P a U = some x) (hx : S.src.gen.id = x)
  (hS : wEnd P x S.cospans = some y) (hT : wEnd P x T.cospans = some y)
  {L₁ L₂ L₁' L₂' : List Event}
  (hL₁ : seqOK P y b R L₁) (hR₁ : seqApply P R L₁ = R₁) (hL₂ : seqOK P y b R₁ L₂)
  (hZ₂ : seqApply P R₁ L₂ = Z)
  (hL₁' : seqOK P y b R L₁') (hR₁' : seqApply P R L₁' = R₁') (hL₂' : seqOK P y b R₁' L₂')
  (hZ₂' : seqApply P R₁' L₂' = Z)

/-- **The braid (Yang–Baxter) relation.** Take an event on `S` and two blocks `L₁ ++ L₂` and
`L₁' ++ L₂'` on `R` with the same end, and a 3-cell `Φ` from the first to the second. Moving
the event past both parts of the first block, then applying `Φ` below it, equals applying `Φ`
above it, then moving it past both parts of the second block. With `L₁`, `L₂` single events
and `Φ` their interchanger (a block interchanger on `R`), this is the three-event braid. -/
theorem blk_braid (Φ : G.evalSeqTo y b R Z (L₁ ++ L₂) (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂) ⟶
      G.evalSeqTo y b R Z (L₁' ++ L₂') (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂')) :
    eqToHom (G.evalSeqTo_append' (A := [(U.length, i)])
        (ord1_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂)) (ord1_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂))
        (single_ok hst hU hx hS hT (seqOK.src_end P hL₁)) (single_tgt hst)
        (seqOK_whiskerL (wEnd_cat hU hT) (cons_ok hL₁ hR₁ hL₂))
        (shift_tgt (U := U ++ T.cospans) (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂))) ≫
      G.evalSeqTo a b _ _ [(U.length, i)] (single_ok hst hU hx hS hT (seqOK.src_end P hL₁))
          (single_tgt hst) ◁
        G.liftL (wEnd_cat hU hT) (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)
          (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂') Φ ≫
      eqToHom (G.evalSeqTo_append' (A := [(U.length, i)])
        (ord1_ok hst hU hx hS hT (cons_ok hL₁' hR₁' hL₂')) (ord1_tgt hst (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂'))
        (single_ok hst hU hx hS hT (seqOK.src_end P hL₁)) (single_tgt hst)
        (seqOK_whiskerL (wEnd_cat hU hT) (cons_ok hL₁' hR₁' hL₂'))
        (shift_tgt (U := U ++ T.cospans) (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂'))).symm ≫
      (eqToHom (G.cons_c₁ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂') ≫
        (G.blk hst hU hx hS hT hL₁' hR₁').hom ▷
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂')
            (seqOK_whiskerL (wEnd_cat hU hT) hL₂') (shift_tgt (U := U ++ T.cospans) hL₂' hZ₂') ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂') ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁')
            (shiftEvs (U ++ S.cospans).length L₁') (seqOK_whiskerL (wEnd_cat hU hS) hL₁')
            (shift_tgt (U := U ++ S.cospans) hL₁' hR₁') ◁
          (G.blk hst hU hx hS hT hL₂' hZ₂').hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂')) =
    (eqToHom (G.cons_c₁ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        (G.blk hst hU hx hS hT hL₁ hR₁).hom ▷
          G.evalSeqTo a b _ (U ++ T.cospans ++ Z) (shiftEvs (U ++ T.cospans).length L₂)
            (seqOK_whiskerL (wEnd_cat hU hT) hL₂) (shift_tgt (U := U ++ T.cospans) hL₂ hZ₂) ≫
        eqToHom (G.cons_c₂ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂) ≫
        G.evalSeqTo a b (U ++ S.cospans ++ R) (U ++ S.cospans ++ R₁)
            (shiftEvs (U ++ S.cospans).length L₁) (seqOK_whiskerL (wEnd_cat hU hS) hL₁)
            (shift_tgt (U := U ++ S.cospans) hL₁ hR₁) ◁
          (G.blk hst hU hx hS hT hL₂ hZ₂).hom ≫
        eqToHom (G.cons_c₃ hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂)) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)])
        (ord2_ok hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂)) (ord2_tgt hst (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂))
        (seqOK_whiskerL (wEnd_cat hU hS) (cons_ok hL₁ hR₁ hL₂))
        (shift_tgt (U := U ++ S.cospans) (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂))
        (single_ok hst hU hx hS hT (tgtZ hL₂ hZ₂)) (single_tgt hst)) ≫
      G.liftL (wEnd_cat hU hS) (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)
          (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂') Φ ▷
        G.evalSeqTo a b _ _ [(U.length, i)] (single_ok hst hU hx hS hT (tgtZ hL₂ hZ₂))
          (single_tgt hst) ≫
      eqToHom (G.evalSeqTo_append' (C := [(U.length, i)])
        (ord2_ok hst hU hx hS hT (cons_ok hL₁' hR₁' hL₂')) (ord2_tgt hst (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂'))
        (seqOK_whiskerL (wEnd_cat hU hS) (cons_ok hL₁' hR₁' hL₂'))
        (shift_tgt (U := U ++ S.cospans) (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂'))
        (single_ok hst hU hx hS hT (tgtZ hL₂ hZ₂)) (single_tgt hst)).symm := by
  have h := G.blk_nat hst hU hx hS hT (cons_ok hL₁ hR₁ hL₂) (cons_tgt hR₁ hZ₂)
    (cons_ok hL₁' hR₁' hL₂') (cons_tgt hR₁' hZ₂') Φ
  rw [G.blk_append hst hU hx hS hT hL₁ hR₁ hL₂ hZ₂,
    G.blk_append hst hU hx hS hT hL₁' hR₁' hL₂' hZ₂'] at h
  exact h

end Braid

end Gens2G

end Diagram.Internal.Eval
