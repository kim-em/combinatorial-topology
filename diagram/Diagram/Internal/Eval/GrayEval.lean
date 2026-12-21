module

public import Diagram.Internal.Eval.Gray
public import Diagram.Internal.Eval.GComp

/-!
# Diagram.Internal.Eval.GrayEval — 2-diagrams in a Gray category (PLAN §7.1 K1, `n = 3`)

Event lists evaluated in a Gray category (`Eval.Gray`), as `Eval.Model` evaluates them in a
strict 2-category. An event is a generator whiskered by the values of its prefix and suffix
(`⊲`, `⊳`), and an event list is the vertical composite. No interchange law is used. The value
of a list on a word depends on the order of its events, and two orders of disjoint events differ
by an interchanger 3-cell.

* `Gens2G`, `Gens2G.evalEv`, `Gens2G.evalEv_eq`, `Gens2G.evalEv_split`, `Gens2G.evalSeq`,
  `Gens2G.evalSeq_append` (the composition law).
* `Gens2G.evalSeq_whisker` (the whiskering coherence law): shifted events on `u w v` have the
  value on `w` whiskered by the values of `u` and `v`. Its proof uses only the strict whiskering
  laws of a Gray category.
* `Gens2G.ofStrict`: in a strict 2-category, read as `StrictGray B`, the generators of a
  `Gens2` give the same values (`Gens2G.evalSeq_ofStrict`, by `rfl`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory
open scoped Bicategory

universe w₃ w₂ v u


/-- Points, 1- and 2-generators in a Gray category: each 2-generator `i : s ⇒ t` (as declared)
is a 2-cell between the composites of its declared boundary words. -/
structure Gens2G (P : CheckedPres) (B : Type u) [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]
    extends Gens1 P B where
  /-- Interpretation of 2-generators on their declared boundary. -/
  hom2 : (i : Nat) → (s t : Diag 1) → bd2 P .cell i = some (s, t) → (a b : Nat) →
    s.src.gen.id = a → (hs : wEnd P a s.cospans = some b) → (ht : wEnd P a t.cospans = some b) →
    (toGens1.evalW a s.cospans b hs ⟶ toGens1.evalW a t.cospans b ht)

/-! ## Whiskering by transports, in a Gray category -/

section GrayLemmas

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

@[simp] theorem gray_whiskerLeft_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (p : g = h) :
    f ⊲ eqToHom p = eqToHom (congrArg (f ≫ ·) p) := by
  cases p; simp

@[simp] theorem gray_eqToHom_whiskerRight {a b c : B} {f g : a ⟶ b} (p : f = g) (h : b ⟶ c) :
    eqToHom p ⊳ h = eqToHom (congrArg (· ≫ h) p) := by
  cases p; simp

/-- Whiskering a whiskered 2-cell, in a Gray category. -/
theorem grayWhiskerWhisker {a x p q y b : B} (U : a ⟶ x) {X : x ⟶ p} {S T : p ⟶ q}
    (g : S ⟶ T) {Y : q ⟶ y} (V : y ⟶ b) {Z Z' : x ⟶ y} (e₁ : Z = (X ≫ S) ≫ Y)
    (e₂ : (X ≫ T) ≫ Y = Z') :
    (U ⊲ (eqToHom e₁ ≫ (X ⊲ g) ⊳ Y ≫ eqToHom e₂)) ⊳ V =
      eqToHom (by rw [e₁]; simp only [Category.assoc]) ≫ ((U ≫ X) ⊲ g) ⊳ (Y ≫ V) ≫
        eqToHom (by rw [← e₂]; simp only [Category.assoc]) := by
  subst e₁ e₂
  simp only [comp_whiskerLeft, whisker_assoc, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, gray_eqToHom_whiskerRight,
    gray_whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp, Category.comp_id, whiskerRight_comp]

end GrayLemmas

namespace Gens2G

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens2G P B)

/-- The value of a typed event: the generator, whiskered by the values of the prefix and the
suffix of the word, between the values of the words before and after. -/
def evalEv (a b : Nat) (w : Word) (e : Event) (h : evOK P a b w e) :
    G.evalW a w b h.src_end ⟶ G.evalW a (evApply P w e) b h.tgt_end :=
  match hst : bd2 P .cell e.2, hx : wEnd P a (w.take e.1) with
  | some (s, t), some x =>
    match hy : wEnd P x s.cospans with
    | some y =>
      have hsx : s.src.gen.id = x := by
        obtain ⟨s', t', x', y', hst', hx', h1, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        exact h1
      have ht : wEnd P x t.cospans = some y := by
        obtain ⟨s', t', x', y', hst', hx', -, hy', h2, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; obtain rfl := Option.some.inj hy'
        exact h2
      have hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b := by
        obtain ⟨s', t', x', y', hst', hx', -, hy', -, -, h4, -⟩ := h
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; obtain rfl := Option.some.inj hy'
        exact h4
      have hw := evOK.split P hst h
      have hw' : evApply P w e = w.take e.1 ++ t.cospans ++ w.drop (e.1 + s.cospans.length) := by
        simp only [evApply, hst]
      have E1 : G.evalW a w b h.src_end =
          (G.evalW a (w.take e.1) x hx ≫ G.evalW x s.cospans y hy) ≫ G.evalW y _ b hv := by
        rw [G.evalW_congr hw _ (by rw [← hw]; exact h.src_end), G.evalW_append₃ _ _ _ hx hy hv,
          Category.assoc]
      have E2 : (G.evalW a (w.take e.1) x hx ≫ G.evalW x t.cospans y ht) ≫ G.evalW y _ b hv =
          G.evalW a (evApply P w e) b h.tgt_end := by
        rw [G.evalW_congr hw' _ (by rw [← hw']; exact h.tgt_end), G.evalW_append₃ _ _ _ hx ht hv,
          Category.assoc]
      eqToHom E1 ≫ (G.evalW a _ x hx ⊲ G.hom2 e.2 s t hst x y hsx hy ht) ⊳ G.evalW y _ b hv ≫
        eqToHom E2
    | none => absurd h (by
        rintro ⟨s', t', x', y', hst', hx', -, hy', -⟩
        rw [hst] at hst'; rw [hx] at hx'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
        obtain rfl := Option.some.inj hx'
        rw [hy] at hy'; exact absurd hy' (by simp))
  | none, _ => absurd h (by
      rintro ⟨s', t', x', y', hst', -⟩
      rw [hst] at hst'; exact absurd hst' (by simp))
  | some _, none => absurd h (by
      rintro ⟨s', t', x', y', -, hx', -⟩
      rw [hx] at hx'; exact absurd hx' (by simp))

theorem evEq1 {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1} {x y : Nat}
    (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    G.evalW a w b h.src_end =
      (G.evalW a (w.take e.1) x hx ≫ G.evalW x s.cospans y hy) ≫ G.evalW y _ b hv := by
  rw [G.evalW_congr (evOK.split P hst h) _ (by rw [← evOK.split P hst h]; exact h.src_end),
    G.evalW_append₃ _ _ _ hx hy hv, Category.assoc]

theorem evEq2 {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1} {x y : Nat}
    (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (ht : wEnd P x t.cospans = some y) (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    (G.evalW a (w.take e.1) x hx ≫ G.evalW x t.cospans y ht) ≫ G.evalW y _ b hv =
      G.evalW a (evApply P w e) b h.tgt_end := by
  have hw' : evApply P w e = w.take e.1 ++ t.cospans ++ w.drop (e.1 + s.cospans.length) := by
    simp only [evApply, hst]
  rw [G.evalW_congr hw' _ (by rw [← hw']; exact h.tgt_end), G.evalW_append₃ _ _ _ hx ht hv,
    Category.assoc]

/-- The value of an event, from its data. -/
theorem evalEv_eq {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1}
    {x y : Nat} (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hsx : s.src.gen.id = x) (ht : wEnd P x t.cospans = some y)
    (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b) :
    G.evalEv a b w e h = eqToHom (G.evEq1 h hst hx hy hv) ≫
      (G.evalW a _ x hx ⊲ G.hom2 e.2 s t hst x y hsx hy ht) ⊳ G.evalW y _ b hv ≫
      eqToHom (G.evEq2 h hst hx ht hv) := by
  unfold Gens2G.evalEv
  split
  · rename_i s' t' x' hst' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hst'.symm.trans hst))
    obtain rfl := Option.some.inj (hx'.symm.trans hx)
    split
    · rename_i y' hy'
      obtain rfl := Option.some.inj (hy'.symm.trans hy)
      rfl
    · rename_i hy'
      exact absurd (hy'.symm.trans hy) (by simp)
  · rename_i hst'
    exact absurd (hst'.symm.trans hst) (by simp)
  · rename_i _ hx'
    exact absurd (hx'.symm.trans hx) (by simp)

/-- The value of a typed event list: the vertical composite of its events. -/
def evalSeq (a b : Nat) : (w : Word) → (es : List Event) → (h : seqOK P a b w es) →
    (G.evalW a w b h.src_end ⟶ G.evalW a (seqApply P w es) b h.tgt_end)
  | _, [], _ => 𝟙 _
  | w, e :: es, h => G.evalEv a b w e h.1 ≫ evalSeq a b (evApply P w e) es h.2

/-- **The composition law**: the value of a concatenation is the composite of the values. -/
theorem evalSeq_append {a b : Nat} (w : Word) (es fs : List Event)
    (h : seqOK P a b w (es ++ fs)) :
    G.evalSeq a b w (es ++ fs) h =
      G.evalSeq a b w es ((seqOK_append P).mp h).1 ≫
        G.evalSeq a b (seqApply P w es) fs ((seqOK_append P).mp h).2 ≫
        eqToHom (G.evalW_congr (seqApply_append P w es fs).symm _ _) := by
  induction es generalizing w with
  | nil =>
    change G.evalSeq a b w fs h = 𝟙 _ ≫ G.evalSeq a b w fs h ≫ eqToHom _
    rw [Category.id_comp]
    exact (Category.comp_id (G.evalSeq a b w fs h)).symm
  | cons e es ih =>
    change G.evalEv a b w e _ ≫ G.evalSeq a b (evApply P w e) (es ++ fs) _ = _
    rw [ih]
    exact (Category.assoc _ _ _).symm

/-- The value of an event, with the values of its prefix and suffix replaced by equal 1-cells. -/
theorem evalEv_split {a b : Nat} {w : Word} {e : Event} (h : evOK P a b w e) {s t : Diag 1}
    {x y : Nat} (hst : bd2 P .cell e.2 = some (s, t)) (hx : wEnd P a (w.take e.1) = some x)
    (hy : wEnd P x s.cospans = some y) (hsx : s.src.gen.id = x) (ht : wEnd P x t.cospans = some y)
    (hv : wEnd P y (w.drop (e.1 + s.cospans.length)) = some b)
    {X : G.obj a ⟶ G.obj x} {Y : G.obj y ⟶ G.obj b} (hX : G.evalW a _ x hx = X)
    (hY : G.evalW y _ b hv = Y) :
    G.evalEv a b w e h = eqToHom (by rw [← hX, ← hY]; exact G.evEq1 h hst hx hy hv) ≫
      (X ⊲ G.hom2 e.2 s t hst x y hsx hy ht) ⊳ Y ≫
      eqToHom (by rw [← hX, ← hY]; exact G.evEq2 h hst hx ht hv) := by
  subst hX hY
  exact G.evalEv_eq h hst hx hy hsx ht hv

/-- `evalSeq` on equal words. -/
theorem evalSeq_congrW {a b : Nat} {W W' : Word} (hW : W = W') {es : List Event}
    (h : seqOK P a b W es) (h' : seqOK P a b W' es) :
    G.evalSeq a b W es h = eqToHom (G.evalW_congr hW _ _) ≫ G.evalSeq a b W' es h' ≫
      eqToHom (G.evalW_congr (by rw [hW]) _ _) := by
  subst hW
  simp

variable {u v : Word} {a x y b : Nat} (hu : wEnd P a u = some x) (hv : wEnd P y v = some b)

/-- **The whiskering coherence law** in a Gray category. The value of an event list on `w`,
shifted into `u w v`, is its value on `w` whiskered by the values of `u` and `v`. -/
theorem evalSeq_whisker : {w : Word} → {es : List Event} → (h : seqOK P x y w es) →
    (h' : seqOK P a b (u ++ w ++ v) (shiftEvs u.length es)) →
    G.evalSeq a b _ _ h' =
      eqToHom ((G.evalW_append₃ u w v hu (seqOK.src_end P h) hv _).trans
          (Category.assoc _ _ _).symm) ≫
        (G.evalW a u x hu ⊲ G.evalSeq x y w es h) ⊳ G.evalW y v b hv ≫
        eqToHom ((Category.assoc _ _ _).trans ((G.evalW_append₃ u _ v hu (seqOK.tgt_end P h) hv
          (wEnd_append₃ P hu (seqOK.tgt_end P h) hv)).symm.trans
          (G.evalW_congr (seqApply_whisker P (u := u) (v := v) h).symm _ _)))
  | w, [], h, h' => by
    change 𝟙 _ = eqToHom _ ≫ (G.evalW a u x hu ⊲ 𝟙 _) ⊳ G.evalW y v b hv ≫ eqToHom _
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
    exact id_eq_eqToHom_comp _ _
  | w, e :: es, h, h' => by
    obtain ⟨s, t, x', y', hst, hx, hsx, hs, ht, h3, hv', hle⟩ := h.1
    have hle' := evOK.le P hst h.1
    have hA := evApply_whisker P (u := u) (v := v) h.1
    change G.evalEv a b _ (e.1 + u.length, e.2) h'.1 ≫
      G.evalSeq a b _ (shiftEvs u.length es) h'.2 = _
    rw [G.evalSeq_congrW hA h'.2 (seqOK_whisker P hu hv h.2), evalSeq_whisker h.2,
      G.evalEv_split h'.1 hst
        (by rw [take_whisker _ _ _ hle, wEnd_append_of P _ hu]; exact hx) hs hsx ht
        (by rw [show e.1 + u.length + s.cospans.length = (e.1 + s.cospans.length) + u.length by omega,
          drop_whisker _ _ _ hle', wEnd_append_of P _ hv']; exact hv)
        ((G.evalW_congr (take_whisker _ _ _ hle) _ (by rw [wEnd_append_of P _ hu]; exact hx)).trans
          (G.evalW_append u _ hu _))
        ((G.evalW_congr (by rw [show e.1 + u.length + s.cospans.length =
            (e.1 + s.cospans.length) + u.length by omega, drop_whisker _ _ _ hle'])
            _ (by rw [wEnd_append_of P _ hv']; exact hv)).trans (G.evalW_append _ v hv' _))]
    change _ = _ ≫ (G.evalW a u x hu ⊲ (G.evalEv x y w e h.1 ≫ G.evalSeq x y _ es h.2)) ⊳ _ ≫ _
    rw [G.evalEv_eq h.1 hst hx hs hsx ht hv', whiskerLeft_comp, comp_whiskerRight,
      grayWhiskerWhisker]
    exact eqToHom_reassoc₂ _ _ _ _ _ _ _ _ _ _ _ _

end Gens2G

/-! ## Strict 2-categories -/

/-- The generators of a strict 2-category, read in `StrictGray B`. -/
def Gens2.toGray {P : CheckedPres} {B : Type u} [Bicategory.{w₂, v} B] [Bicategory.Strict B]
    (G : Gens2 P B) : Gens2G P (StrictGray B) where
  obj := G.obj
  hom := G.hom
  hom2 := G.hom2

/-- **Evaluation in a strict 2-category is evaluation in its Gray category.** -/
theorem Gens2.evalSeq_toGray {P : CheckedPres} {B : Type u} [Bicategory.{w₂, v} B]
    [Bicategory.Strict B] (G : Gens2 P B) (a b : Nat) :
    ∀ (w : Word) (es : List Event) (h : seqOK P a b w es),
      G.toGray.evalSeq a b w es h = G.evalSeq a b w es h
  | _, [], _ => rfl
  | w, e :: es, h => by
    obtain ⟨s, t, x, y, hst, hx, hsx, hs, ht, -, hv, -⟩ := h.1
    change G.toGray.evalEv a b w e h.1 ≫ G.toGray.evalSeq a b _ es h.2 =
      G.evalEv a b w e h.1 ≫ G.evalSeq a b _ es h.2
    rw [Gens2.evalSeq_toGray G a b _ es h.2, G.toGray.evalEv_eq h.1 hst hx hs hsx ht hv,
      G.evalEv_eq h.1 hst hx hs hsx ht hv]
    rfl


end Diagram.Internal.Eval
