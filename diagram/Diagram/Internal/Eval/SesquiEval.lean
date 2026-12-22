module

public import Diagram.Internal.Eval.GraySesqui
public import Diagram.Internal.Eval.Model3

/-!
# Diagram.Internal.Eval.SesquiEval — 2-diagrams and 3-events in a Gray-enriched sesquicategory
(PLAN §7.1 K1, `n = 4`)

The values of `Eval.GrayEval` and `Eval.Model3`, in a Gray-enriched sesquicategory
(`Eval.GraySesqui`) instead of a Gray category. The definitions and proofs are the same, one
level up: 2-cells are whiskered by 1-cells (`⊴`, `⊵`) and composed in the hom Gray categories,
and 3-cells are whiskered by 1-cells (`⊴₃`, `⊵₃`) and by 2-cells (`⊲`, `⊳`, the whiskering of
the hom Gray categories), not by the whiskering of a strict 2-category. So two 3-cells composed
along a 1-cell do not interchange strictly: they differ by an interchanger 4-cell.

* `Gens2S`, `Gens2S.evalEv`, `Gens2S.evalSeq`, `Gens2S.evalSeq_append` (the composition law),
  `Gens2S.evalSeq_whisker` (the whiskering coherence law).
* `Gens2S.evalSeqTo`, `Gens2S.ctx`, `Gens2S.ctx₃`, `Gens2S.evalSeqTo_ctx`: 2- and 3-cells in
  context.
* `Gens3S`, `Gens3S.evalEv3`, `Gens3S.evalSeq3`: values of 3-events and of lists of 3-events.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory GrayCategory GraySesqui
open scoped Bicategory

universe w₄ w₃ w₂ v u

/-- Points, 1- and 2-generators in a Gray-enriched sesquicategory: each 2-generator `i : s ⇒ t`
(as declared) is a 2-cell between the composites of its declared boundary words. -/
structure Gens2S (P : CheckedPres) (B : Type u) [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    extends Gens1 P B where
  /-- Interpretation of 2-generators on their declared boundary. -/
  hom2 : (i : Nat) → (s t : Diag 1) → bd2 P .cell i = some (s, t) → (a b : Nat) →
    s.src.gen.id = a → (hs : wEnd P a s.cospans = some b) → (ht : wEnd P a t.cospans = some b) →
    (toGens1.evalW a s.cospans b hs ⟶ toGens1.evalW a t.cospans b ht)

/-! ## Whiskering by transports, in a Gray-enriched sesquicategory -/

section GrayLemmas

variable {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]

@[simp] theorem sesqui_wl_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (p : g = h) :
    f ⊴ eqToHom p = eqToHom (congrArg (f ≫ ·) p) := by
  cases p; simp

@[simp] theorem sesqui_eqToHom_wr {a b c : B} {f g : a ⟶ b} (p : f = g) (h : b ⟶ c) :
    eqToHom p ⊵ h = eqToHom (congrArg (· ≫ h) p) := by
  cases p; simp

/-- Whiskering a whiskered 2-cell, in a Gray-enriched sesquicategory. -/
theorem sesquiWhiskerWhisker {a x p q y b : B} (U : a ⟶ x) {X : x ⟶ p} {S T : p ⟶ q}
    (g : S ⟶ T) {Y : q ⟶ y} (V : y ⟶ b) {Z Z' : x ⟶ y} (e₁ : Z = (X ≫ S) ≫ Y)
    (e₂ : (X ≫ T) ≫ Y = Z') :
    (U ⊴ (eqToHom e₁ ≫ (X ⊴ g) ⊵ Y ≫ eqToHom e₂)) ⊵ V =
      eqToHom (by rw [e₁]; simp only [Category.assoc]) ≫ ((U ≫ X) ⊴ g) ⊵ (Y ≫ V) ≫
        eqToHom (by rw [← e₂]; simp only [Category.assoc]) := by
  subst e₁ e₂
  simp only [comp_wl, wassoc, comp_wr, wl_comp,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, sesqui_eqToHom_wr,
    sesqui_wl_eqToHom, eqToHom_refl, Category.id_comp, Category.comp_id, wr_comp]

end GrayLemmas

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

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
      eqToHom E1 ≫ (G.evalW a _ x hx ⊴ G.hom2 e.2 s t hst x y hsx hy ht) ⊵ G.evalW y _ b hv ≫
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
      (G.evalW a _ x hx ⊴ G.hom2 e.2 s t hst x y hsx hy ht) ⊵ G.evalW y _ b hv ≫
      eqToHom (G.evEq2 h hst hx ht hv) := by
  unfold Gens2S.evalEv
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
      (X ⊴ G.hom2 e.2 s t hst x y hsx hy ht) ⊵ Y ≫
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

/-- **The whiskering coherence law** in a Gray-enriched sesquicategory. The value of an event
list on `w`, shifted into `u w v`, is its value on `w` whiskered by the values of `u` and `v`. -/
theorem evalSeq_whisker : {w : Word} → {es : List Event} → (h : seqOK P x y w es) →
    (h' : seqOK P a b (u ++ w ++ v) (shiftEvs u.length es)) →
    G.evalSeq a b _ _ h' =
      eqToHom ((G.evalW_append₃ u w v hu (seqOK.src_end P h) hv _).trans
          (Category.assoc _ _ _).symm) ≫
        (G.evalW a u x hu ⊴ G.evalSeq x y w es h) ⊵ G.evalW y v b hv ≫
        eqToHom ((Category.assoc _ _ _).trans ((G.evalW_append₃ u _ v hu (seqOK.tgt_end P h) hv
          (wEnd_append₃ P hu (seqOK.tgt_end P h) hv)).symm.trans
          (G.evalW_congr (seqApply_whisker P (u := u) (v := v) h).symm _ _)))
  | w, [], h, h' => by
    change 𝟙 _ = eqToHom _ ≫ (G.evalW a u x hu ⊴ 𝟙 _) ⊵ G.evalW y v b hv ≫ eqToHom _
    simp only [wl_id, id_wr, Category.id_comp]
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
    change _ = _ ≫ (G.evalW a u x hu ⊴ (G.evalEv x y w e h.1 ≫ G.evalSeq x y _ es h.2)) ⊵ _ ≫ _
    rw [G.evalEv_eq h.1 hst hx hs hsx ht hv', wl_comp, comp_wr,
      sesquiWhiskerWhisker]
    exact eqToHom_reassoc₂ _ _ _ _ _ _ _ _ _ _ _ _

end Gens2S

/-! ## Values in context -/

namespace Gens2S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens2S P B)

/-- The value of a typed event list, ending at a given word `F`. -/
def evalSeqTo (a b : Nat) (w F : Word) (es : List Event) (h : seqOK P a b w es)
    (hF : seqApply P w es = F) :
    G.evalW a w b h.src_end ⟶ G.evalW a F b (by rw [← hF]; exact h.tgt_end) :=
  G.evalSeq a b w es h ≫ eqToHom (G.evalW_congr hF _ _)

theorem evalSeqTo_congr {a b : Nat} {w F : Word} {es es' : List Event} (he : es = es')
    (h : seqOK P a b w es) (h' : seqOK P a b w es') (hF : seqApply P w es = F)
    (hF' : seqApply P w es' = F) : G.evalSeqTo a b w F es h hF = G.evalSeqTo a b w F es' h' hF' := by
  subst he; rfl

section Ctx

variable {a b x y : Nat} {w s U V Z F : Word} {E₁ E₂ : List Event}
  (hE₁ : seqOK P a b w E₁) (hU : wEnd P a U = some x) (hV : wEnd P y V = some b)
  (hs : wEnd P x s = some y) (hZ : wEnd P x Z = some y) (hW : seqApply P w E₁ = U ++ s ++ V)
  (hE₂ : seqOK P a b (U ++ Z ++ V) E₂) (hF : seqApply P (U ++ Z ++ V) E₂ = F)

include hW in
theorem ctx_e1 : G.evalW a (seqApply P w E₁) b (seqOK.tgt_end P hE₁) =
    (G.evalW a U x hU ≫ G.evalW x s y hs) ≫ G.evalW y V b hV :=
  (G.evalW_congr hW _ (wEnd_append₃ P hU hs hV)).trans
    ((G.evalW_append₃ _ _ _ hU hs hV _).trans (Category.assoc _ _ _).symm)

theorem ctx_e2 : (G.evalW a U x hU ≫ G.evalW x Z y hZ) ≫ G.evalW y V b hV =
    G.evalW a (U ++ Z ++ V) b (seqOK.src_end P hE₂) :=
  (Category.assoc _ _ _).trans (G.evalW_append₃ _ _ _ hU hZ hV _).symm

/-- A 2-cell `φ` from `s` to `Z` in context: whiskered by the values of `U` and `V`, after the
events `E₁` and before the events `E₂`. -/
def ctx (φ : G.evalW x s y hs ⟶ G.evalW x Z y hZ) :
    G.evalW a w b (seqOK.src_end P hE₁) ⟶ G.evalW a F b (by rw [← hF]; exact seqOK.tgt_end P hE₂) :=
  G.evalSeq a b w E₁ hE₁ ≫ ((eqToHom (G.ctx_e1 hE₁ hU hV hs hW) ≫
    ((G.evalW a U x hU ⊴ φ) ⊵ G.evalW y V b hV ≫ eqToHom (G.ctx_e2 hU hV hZ hE₂))) ≫
    G.evalSeqTo a b _ F E₂ hE₂ hF)

/-- A 3-cell in the same context. -/
def ctx₃ {φ ψ : G.evalW x s y hs ⟶ G.evalW x Z y hZ} (Θ : φ ⟶ ψ) :
    G.ctx hE₁ hU hV hs hZ hW hE₂ hF φ ⟶ G.ctx hE₁ hU hV hs hZ hW hE₂ hF ψ :=
  G.evalSeq a b w E₁ hE₁ ⊲ ((eqToHom (G.ctx_e1 hE₁ hU hV hs hW) ⊲
    ((G.evalW a U x hU ⊴₃ Θ) ⊵₃ G.evalW y V b hV ⊳ eqToHom (G.ctx_e2 hU hV hZ hE₂))) ⊳
    G.evalSeqTo a b _ F E₂ hE₂ hF)

/-- **Events in context.** The events `E₁`, then `es` shifted by `|U|`, then `E₂`, have the
value of `es` in context. -/
theorem evalSeqTo_ctx {es : List Event} (ok : seqOK P x y s es) (hZes : seqApply P s es = Z)
    (hE : seqOK P a b w (E₁ ++ (shiftEvs U.length es ++ E₂)))
    (hF' : seqApply P w (E₁ ++ (shiftEvs U.length es ++ E₂)) = F) :
    G.evalSeqTo a b w F _ hE hF' =
      G.ctx hE₁ hU hV hs hZ hW hE₂ hF (G.evalSeqTo x y s Z es ok hZes) := by
  have hA : seqApply P (seqApply P w E₁) (shiftEvs U.length es) = U ++ Z ++ V := by
    rw [seqApply_shift_of hW rfl ok, hZes]
  unfold evalSeqTo ctx
  rw [G.evalSeq_append w E₁ _ hE, G.evalSeq_append _ (shiftEvs U.length es) E₂ _,
    G.evalSeq_congrW hW _ (seqOK_whisker P hU hV ok), G.evalSeq_whisker hU hV ok,
    G.evalSeq_congrW hA _ hE₂]
  simp only [evalSeqTo, wl_comp, comp_wr, sesqui_wl_eqToHom,
    sesqui_eqToHom_wr, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Ctx

/-! ## Values of 3-events -/

variable {a b : Nat} {w F : Word} {E : List Event} {e : Ev3} {d : Bd3 P}

/-- The value of a 3-event with boundary `d`, given the value `Γ` of its generator. -/
def evalEv3At (h : ev3At P d a b w E e) (hF : seqApply P w E = F)
    (Γ : G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      G.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt) :
    G.evalSeqTo a b w F E h.1 hF ⟶
      G.evalSeqTo a b w F (ev3ApplyAt P d E e) h.apply_ok (h.apply_tgt.trans hF) :=
  have hE₂ := (h.after _ d.ok) ▸ h.post
  have hF₂ : seqApply P (_ ++ seqApply P d.w d.es ++ _) (E.drop (e.1 + d.es.length)) = F := by
    rw [← h.after _ d.ok, ← hF]
    conv_rhs => rw [h.split]
    simp only [seqApply_append]
  have hsplit : E = E.take e.1 ++ (shiftEvs ((seqApply P w (E.take e.1)).take e.2.1).length d.es ++
      E.drop (e.1 + d.es.length)) := by rw [h.len]; exact h.split
  have happ : ev3ApplyAt P d E e = E.take e.1 ++
      (shiftEvs ((seqApply P w (E.take e.1)).take e.2.1).length d.es' ++
        E.drop (e.1 + d.es.length)) := by rw [h.len]; rfl
  eqToHom ((G.evalSeqTo_congr hsplit h.1 (hsplit ▸ h.1) hF (hsplit ▸ hF)).trans
      (G.evalSeqTo_ctx h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word
        hE₂ hF₂ d.ok rfl _ _)) ≫
    G.ctx₃ h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word hE₂ hF₂ Γ ≫
    eqToHom ((G.evalSeqTo_congr happ h.apply_ok (happ ▸ h.apply_ok) (h.apply_tgt.trans hF)
      (happ ▸ h.apply_tgt.trans hF)).trans
      (G.evalSeqTo_ctx h.pre h.hU h.hV (seqOK.src_end P d.ok) (seqOK.tgt_end P d.ok) h.word
        hE₂ hF₂ d.ok' d.tgt _ _)).symm

end Gens2S

/-! ## Generators in dimension 3 -/

/-- Points and 1-, 2- and 3-generators in a Gray-enriched sesquicategory: each 3-generator is a
3-cell between the values of the event lists of its declared boundary. -/
structure Gens3S (P : CheckedPres) (B : Type u) [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
    extends Gens2S P B where
  /-- Interpretation of 3-generators on their declared boundary. -/
  hom3 : (i : Nat) → (d : Bd3 P) → bd3Ev? P i = some d →
    (toGens2S.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es d.ok rfl ⟶
      toGens2S.evalSeqTo d.a d.b d.w (seqApply P d.w d.es) d.es' d.ok' d.tgt)

namespace Gens3S

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GraySesqui.{w₄, w₃, w₂, v} B]
  (G : Gens3S P B) {a b : Nat} {w F : Word}

/-- The value of a typed 3-event: its generator in context. -/
def evalEv3 {E : List Event} {e : Ev3} (h : ev3OK P a b w E e) (hF : seqApply P w E = F) :
    G.evalSeqTo a b w F E h.ok hF ⟶
      G.evalSeqTo a b w F (ev3Apply P E e) h.apply_ok (h.apply_tgt.trans hF) :=
  match hd : bd3Ev? P e.2.2 with
  | some d =>
    G.evalEv3At (h.at hd) hF (G.hom3 e.2.2 d hd) ≫
      eqToHom (G.evalSeqTo_congr (ev3Apply_eq hd).symm _ _ _ _)
  | none => absurd h (by rintro ⟨d, hd', -⟩; rw [hd] at hd'; cases hd')

/-- The value of a typed list of 3-events: the vertical composite of their values. -/
def evalSeq3 : (E : List Event) → (hE : seqOK P a b w E) → (hF : seqApply P w E = F) →
    (L : List Ev3) → (h : seq3OK P a b w E L) →
    (G.evalSeqTo a b w F E hE hF ⟶
      G.evalSeqTo a b w F (seq3Apply P E L) (h.apply_ok hE) ((h.apply_tgt).trans hF))
  | _, _, _, [], _ => 𝟙 _
  | E, _, hF, e :: L, h =>
    G.evalEv3 h.1 hF ≫ evalSeq3 (ev3Apply P E e) h.1.apply_ok (h.1.apply_tgt.trans hF) L h.2

end Gens3S

/-! ## Gray categories -/

section Gray

variable {P : CheckedPres} {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B]

/-- The generators of a Gray category, read in its Gray-enriched sesquicategory. -/
def Gens2G.toSesqui (G : Gens2G P B) : Gens2S P (StrictGray4 B) where
  obj := G.obj
  hom := G.hom
  hom2 := G.hom2

/-- **Evaluation of events in a Gray category is evaluation in its Gray-enriched
sesquicategory.** -/
theorem Gens2G.evalEv_toSesqui (G : Gens2G P B) (a b : Nat) (w : Word) (e : Event)
    (h : evOK P a b w e) : G.toSesqui.evalEv a b w e h = G.evalEv a b w e h := rfl

theorem Gens2G.evalSeq_toSesqui (G : Gens2G P B) (a b : Nat) :
    (w : Word) → (es : List Event) → (h : seqOK P a b w es) →
      G.toSesqui.evalSeq a b w es h = G.evalSeq a b w es h
  | _, [], _ => rfl
  | w, e :: es, h => by
    change G.toSesqui.evalEv a b w e h.1 ≫ G.toSesqui.evalSeq a b _ es h.2 =
      G.evalEv a b w e h.1 ≫ G.evalSeq a b _ es h.2
    rw [Gens2G.evalSeq_toSesqui G a b _ es h.2]
    rfl

theorem Gens2G.evalSeqTo_toSesqui (G : Gens2G P B) (a b : Nat) (w F : Word) (es : List Event)
    (h : seqOK P a b w es) (hF : seqApply P w es = F) :
    G.toSesqui.evalSeqTo a b w F es h hF = G.evalSeqTo a b w F es h hF := by
  unfold Gens2S.evalSeqTo Gens2G.evalSeqTo
  rw [Gens2G.evalSeq_toSesqui]
  rfl

/-- The generators of a Gray category in dimension 3, read in its Gray-enriched
sesquicategory. -/
def Gens3.toSesqui (G : Gens3 P B) : Gens3S P (StrictGray4 B) where
  toGens2S := G.toGens2G.toSesqui
  hom3 i d hd := eqToHom (G.toGens2G.evalSeqTo_toSesqui _ _ _ _ _ _ _) ≫ G.hom3 i d hd ≫
    eqToHom (G.toGens2G.evalSeqTo_toSesqui _ _ _ _ _ _ _).symm

end Gray

end Diagram.Internal.Eval
