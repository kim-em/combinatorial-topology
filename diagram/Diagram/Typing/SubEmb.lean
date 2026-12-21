module

public import Diagram.Typing.Pullback

/-!
# Diagram.Typing.SubEmb — neighbourhoods inside a sub-diagram

Dorn's argument for every formation rule (`anc.tex:9392`, `anc.tex:7747`): when the minimal
neighbourhood of a point lies inside a sub-diagram, it is the minimal neighbourhood of the
point in that sub-diagram, so the local data at the point is read off the sub-diagram.

Here a sub-diagram is a good embedding `e` of `Y` with `restrict Y e = some X`.

* `Emb.ptMap e`: the points of `X` as points of `Y` (shift each height by the window start);
* `Emb.comp e e'`: an embedding `e'` of `X` as an embedding of `Y`.

The bundle `SubBnd` holds at every level (`SubBnd.iter`):

* `pts`, `img`: the image of `e` consists of points, and is the set of `ptMap e a` for the
  points `a` of `X`;
* `le`, `rel`: the order of `X`, and the realisation of a pulled-back map, are the restrictions
  of those of `Y` and of the original map;
* `cgood`, `cimg`, `cres`, `cpb`: composing embeddings is good, has the transported image,
  and restriction and pullback compose (`restrict Y (e ∘ e') = restrict X e'`, and similarly
  for pullbacks).

The corollary `nbhd_sub`: if the down-set of `ptMap e q` lies in the image of `e`, then the
neighbourhood of `ptMap e q` in `Y` is `e ∘ (nbhd X q)` and the two restrictions agree.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

/-- Shift a height by `k` steps of its kind. -/
def hShift : Height → Nat → Height
  | .regular i, k => .regular (k + i)
  | .singular j, k => .singular (k + j)

theorem hShift_toNat (h : Height) (k : Nat) : (hShift h k).toNat = 2 * k + h.toNat := by
  cases h <;> simp [hShift, Height.toNat] <;> omega

/-- The points of the restriction to `e` as points of the whole. -/
def Emb.ptMap : Emb → List Height → List Height
  | .win lo _ ss, h :: q => hShift h lo :: Emb.ptMap (ss.getD h.toNat .pt) q
  | _, q => q

mutual
/-- An embedding of the restriction to `e`, as an embedding of the whole. -/
def Emb.comp : Emb → Emb → Emb
  | .win lo _ ss, .win lo' hi' ss' => .win (lo + lo') (lo + hi') (Emb.compL (ss.drop (2 * lo')) ss')
  | _, e' => e'
/-- `Emb.comp` along two lists. -/
def Emb.compL : List Emb → List Emb → List Emb
  | es, e' :: es' => Emb.comp (es.headD .pt) e' :: Emb.compL es.tail es'
  | _, [] => []
end

theorem Emb.compL_length : ∀ (es es' : List Emb), (Emb.compL es es').length = es'.length
  | _, [] => by simp [Emb.compL]
  | es, _ :: es' => by simp [Emb.compL, Emb.compL_length es.tail es']

theorem Emb.compL_get : ∀ (es es' : List Emb) (x : Nat),
    (Emb.compL es es')[x]? = es'[x]?.map (Emb.comp (es.getD x .pt))
  | _, [], x => by simp [Emb.compL]
  | es, e' :: es', 0 => by
    cases es <;> simp [Emb.compL]
  | es, e' :: es', x + 1 => by
    simp only [Emb.compL, List.getElem?_cons_succ]
    rw [Emb.compL_get es.tail es' x]
    cases es <;> simp

theorem Emb.comp_win (lo hi lo' hi' : Nat) (ss ss' : List Emb) :
    Emb.comp (.win lo hi ss) (.win lo' hi' ss') =
      .win (lo + lo') (lo + hi') (Emb.compL (ss.drop (2 * lo')) ss') := by
  simp [Emb.comp]

theorem Emb.comp_get {lo' : Nat} {ss ss' : List Emb} (x : Nat) :
    (Emb.compL (ss.drop (2 * lo')) ss')[x]? =
      ss'[x]?.map (Emb.comp (ss.getD (2 * lo' + x) .pt)) := by
  rw [Emb.compL_get]
  congr 2
  simp [List.getD_eq_getElem?_getD]

theorem Emb.ptMap_cons (lo hi : Nat) (ss : List Emb) (h : Height) (q : List Height) :
    Emb.ptMap (.win lo hi ss) (h :: q) = hShift h lo :: Emb.ptMap (ss.getD h.toNat .pt) q := rfl

theorem Emb.ptMap_nil (e : Emb) : Emb.ptMap e [] = [] := by
  cases e <;> rfl

theorem Emb.ptMap_pt (q : List Height) : Emb.ptMap .pt q = q := by
  cases q <;> rfl

variable {L : Level}

/-- The sub-diagram facts of one level. -/
structure SubBnd (O : NbOps L) (P : PtOps L) : Prop where
  pts : ∀ X e a, P.good X e → inImg a e → P.le X a a
  relpt : ∀ f a c, L.MorOK f → P.rel f a c → P.le (L.src f) a a ∧ P.le (L.tgt f) c c
  img : ∀ Y e X, L.ObjOK Y → P.good Y e → O.restrict Y e = some X →
    ∀ c, inImg c e ↔ ∃ a, P.le X a a ∧ c = e.ptMap a
  le : ∀ Y e X, L.ObjOK Y → P.good Y e → O.restrict Y e = some X →
    ∀ a b, P.le X a a → P.le X b b → (P.le X a b ↔ P.le Y (e.ptMap a) (e.ptMap b))
  rel : ∀ f e e₁ g, L.MorOK f → P.good (L.tgt f) e → O.pullback f e = some (e₁, g) →
    ∀ a c, P.le (L.src g) a a → P.le (L.tgt g) c c →
      (P.rel g a c ↔ P.rel f (e₁.ptMap a) (e.ptMap c))
  cgood : ∀ Y e X e', L.ObjOK Y → P.good Y e → O.restrict Y e = some X → P.good X e' →
    P.good Y (e.comp e')
  cimg : ∀ Y e X e', L.ObjOK Y → P.good Y e → O.restrict Y e = some X → P.good X e' →
    ∀ c, inImg c (e.comp e') ↔ ∃ a, inImg a e' ∧ c = e.ptMap a
  cres : ∀ Y e X e', L.ObjOK Y → P.good Y e → O.restrict Y e = some X → P.good X e' →
    O.restrict Y (e.comp e') = O.restrict X e'
  cpb : ∀ f e e₁ g e' e₁' g', L.MorOK f → P.good (L.tgt f) e → O.pullback f e = some (e₁, g) →
    P.good (L.tgt g) e' → O.pullback g e' = some (e₁', g') →
    O.pullback f (e.comp e') = some (e₁.comp e₁', g')

theorem SubBnd.base (L : Level) : SubBnd (NbOps.base L) (PtOps.base L) where
  pts X e a he ha := by
    subst he; rw [inImg_pt] at ha; exact ⟨ha, ha⟩
  relpt f a c _ h := ⟨⟨h.1, h.1⟩, ⟨h.2, h.2⟩⟩
  img Y e X _ he _ c := by
    subst he
    rw [inImg_pt]
    exact ⟨fun h => ⟨[], ⟨rfl, rfl⟩, by rw [h]; rfl⟩, fun ⟨a, ha, h⟩ => by rw [h, ha.1]; rfl⟩
  le Y e X _ he _ a b ha hb := by
    subst he
    exact ⟨fun h => by rw [Emb.ptMap_pt, Emb.ptMap_pt]; exact h,
      fun h => by rw [Emb.ptMap_pt, Emb.ptMap_pt] at h; exact h⟩
  rel f e e₁ g _ he h a c _ _ := by
    subst he
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Emb.ptMap_pt, Emb.ptMap_pt]
  cgood Y e X e' _ he _ he' := by subst he he'; rfl
  cimg Y e X e' _ he _ he' c := by
    subst he he'
    rw [show Emb.comp .pt .pt = .pt from rfl, inImg_pt]
    exact ⟨fun h => ⟨[], (inImg_pt _).2 rfl, by rw [h]; rfl⟩,
      fun ⟨a, ha, h⟩ => by rw [h, (inImg_pt _).1 ha]; rfl⟩
  cres Y e X e' _ he h he' := by
    subst he he'
    simp only [NbOps.base, Option.some.injEq] at h
    subst h; rfl
  cpb f e e₁ g e' e₁' g' _ he h he' h' := by
    subst he he'
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl


/-! ## One level up -/

section Zz

variable {O : NbOps L} {P : PtOps L}

theorem getD_of_get {α : Type} {l : List α} {x : Nat} {a d : α} (h : l[x]? = some a) :
    l.getD x d = a := by
  simp [List.getD_eq_getElem?_getD, h]

theorem pts_zz (hS : SubBnd O P) {X : Zigzag L} {e : Emb} {a : List Height} (hg : goodZ P X e)
    (ha : inImg a e) : leZ P X a a := by
  rcases e with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases a with _ | ⟨h, q⟩
  · exact ha.elim
  obtain ⟨hlh, hhi, hlen, hR, hS'⟩ := hg
  obtain ⟨h1, e, he, hq⟩ := ha
  have hlt := (List.getElem?_eq_some_iff.mp he).1
  rcases h with k | t
  · simp only [Height.toNat] at h1 he hlt
    have hk : lo + (k - lo) < X.len + 1 := by omega
    have := hS.pts _ _ _ (hR (k - lo) e (by rw [← he]; congr 1; omega) hk) hq
    refine ⟨rfl, by omega, ?_⟩
    have e1 : (⟨lo + (k - lo), hk⟩ : Fin (X.len + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at this; exact this
  · simp only [Height.toNat] at h1 he hlt
    have ht : lo + (t - lo) < X.len := by omega
    have := hS.pts _ _ _ (hS' (t - lo) e (by rw [← he]; congr 1; omega) ht).1 hq
    refine ⟨rfl, by omega, ?_⟩
    have e1 : (⟨lo + (t - lo), ht⟩ : Fin X.len) = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at this; exact this

theorem relpt_zz (hS : SubBnd O P) {f : ZMap L} (hf : f.OK) :
    ∀ a c, relZ P f a c → leZ P f.dom a a ∧ leZ P f.cod c c
  | .singular j :: a, .singular t :: c, ⟨h, hs, hr⟩ => by
    obtain ⟨h1, h2⟩ := hS.relpt _ _ _ (hf.singC_ok _) hr
    rw [hf.singC_src] at h1
    rw [hf.singC_tgt] at h2
    subst hs
    exact ⟨⟨rfl, h, h1⟩, ⟨rfl, _, h2⟩⟩
  | .regular i :: a, .regular k :: c, ⟨h, hs, hr⟩ => by
    obtain ⟨h1, h2⟩ := hS.relpt _ _ _ (hf.regC_ok _) hr
    rw [hf.regC_src] at h1
    rw [hf.regC_tgt] at h2
    subst hs
    exact ⟨⟨rfl, _, h1⟩, ⟨rfl, h, h2⟩⟩
  | .regular i :: a, .singular t :: c, ⟨ht, hr⟩ => by
    rcases hr with ⟨hi, hs, b, r1, r2⟩ | ⟨j, hj, rfl, hs, b, r1, r2⟩ | ⟨hs, b, r1, r2⟩ |
        ⟨hs, b, r1, r2⟩
    · have k1 := (hS.relpt _ _ _ (hf.dom_ok.fwd_ok _) r1).1
      have k2 := (hS.relpt _ _ _ (hf.singC_ok _) r2).2
      rw [hf.dom_ok.fwd_src] at k1
      rw [hf.singC_tgt] at k2
      refine ⟨⟨rfl, by omega, k1⟩, ⟨rfl, ht, ?_⟩⟩
      have e1 : f.sing ⟨i, hi⟩ = ⟨t, ht⟩ := Fin.ext hs
      rw [e1] at k2; exact k2
    · have k1 := (hS.relpt _ _ _ (hf.dom_ok.bwd_ok _) r1).1
      have k2 := (hS.relpt _ _ _ (hf.singC_ok _) r2).2
      rw [hf.dom_ok.bwd_src] at k1
      rw [hf.singC_tgt] at k2
      refine ⟨⟨rfl, by omega, k1⟩, ⟨rfl, ht, ?_⟩⟩
      have e1 : f.sing ⟨j, hj⟩ = ⟨t, ht⟩ := Fin.ext hs
      rw [e1] at k2; exact k2
    · have k1 := (hS.relpt _ _ _ (hf.regC_ok _) r1).1
      have k2 := (hS.relpt _ _ _ (hf.cod_ok.fwd_ok _) r2).2
      rw [hf.regC_src] at k1
      rw [hf.cod_ok.fwd_tgt] at k2
      refine ⟨⟨rfl, by omega, ?_⟩, ⟨rfl, ht, k2⟩⟩
      have e1 : f.reg (Fin.castSucc ⟨t, ht⟩) = ⟨i, by omega⟩ := Fin.ext hs
      rw [e1] at k1; exact k1
    · have k1 := (hS.relpt _ _ _ (hf.regC_ok _) r1).1
      have k2 := (hS.relpt _ _ _ (hf.cod_ok.bwd_ok _) r2).2
      rw [hf.regC_src] at k1
      rw [hf.cod_ok.bwd_tgt] at k2
      refine ⟨⟨rfl, by omega, ?_⟩, ⟨rfl, ht, k2⟩⟩
      have e1 : f.reg (Fin.succ ⟨t, ht⟩) = ⟨i, by omega⟩ := Fin.ext hs
      rw [e1] at k1; exact k1
  | [], _, h => h.elim
  | .singular _ :: _, [], h => h.elim
  | .regular _ :: _, [], h => h.elim
  | .singular _ :: _, .regular _ :: _, h => h.elim

section Win

variable (hN : NbBnd O P) (hB : PbBnd O P)
include hN hB

theorem win_reg {Y : Zigzag L} (hY : Y.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P Y (.win lo hi ss)) {X : Zigzag L} (hr : restrictZ O Y (.win lo hi ss) = some X)
    (i : Nat) (hi : i < X.len + 1) :
    ∃ (hx : lo + i < Y.len + 1) (e : Emb), ss[2 * i]? = some e ∧
      P.good (Y.reg ⟨lo + i, hx⟩) e ∧ O.restrict (Y.reg ⟨lo + i, hx⟩) e = some (X.reg ⟨i, hi⟩) := by
  obtain ⟨-, hR, -⟩ := restrictZ_sem hN hB.uniq hY hg hr
  obtain ⟨hx, e, he, h⟩ := hR i hi
  exact ⟨hx, e, he, hg.2.2.2.1 i e he hx, h⟩

theorem win_sing {Y : Zigzag L} (hY : Y.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P Y (.win lo hi ss)) {X : Zigzag L} (hr : restrictZ O Y (.win lo hi ss) = some X)
    (j : Nat) (hj : j < X.len) :
    ∃ (hx : lo + j < Y.len) (e e₀ e₁ : Emb), ss[2 * j + 1]? = some e ∧ ss[2 * j]? = some e₀ ∧
      ss[2 * j + 2]? = some e₁ ∧ P.good (Y.sing ⟨lo + j, hx⟩) e ∧
      O.restrict (Y.sing ⟨lo + j, hx⟩) e = some (X.sing ⟨j, hj⟩) ∧
      O.pullback (Y.fwd ⟨lo + j, hx⟩) e = some (e₀, X.fwd ⟨j, hj⟩) ∧
      O.pullback (Y.bwd ⟨lo + j, hx⟩) e = some (e₁, X.bwd ⟨j, hj⟩) ∧
      (∀ a, inImg a e₀ ↔ Pre (P.rel (Y.fwd ⟨lo + j, hx⟩)) (inImg · e) a) ∧
      (∀ a, inImg a e₁ ↔ Pre (P.rel (Y.bwd ⟨lo + j, hx⟩)) (inImg · e) a) := by
  obtain ⟨-, -, hS⟩ := restrictZ_sem hN hB.uniq hY hg hr
  obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, h1, h2, h3⟩ := hS j hj
  obtain ⟨hgood, hF, hBw⟩ := hg.2.2.2.2 j e he hx
  exact ⟨hx, e, e₀, e₁, he, he₀, he₁, hgood, h1, h2, h3, hF e₀ he₀, hBw e₁ he₁⟩

theorem restrict_ok {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) : X.OK :=
  restrictZ_ok hN hB.uniq hB.RV hB.PV hY hg hr

end Win

section Img

variable (hN : NbBnd O P) (hB : PbBnd O P) (hS : SubBnd O P)
include hN hB hS

theorem img_zz {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) (c : List Height) :
    inImg c E ↔ ∃ a, leZ P X a a ∧ c = E.ptMap a := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  have hlen := hg.2.2.1
  have hXl := (restrictZ_sem hN hB.uniq hY hg hr).1
  rcases c with _ | ⟨h, q⟩
  · refine ⟨fun h => h.elim, fun ⟨a, ha, he⟩ => ?_⟩
    rcases a with _ | ⟨h₀, a₀⟩
    · exact ha.elim
    · simp [Emb.ptMap] at he
  constructor
  · rintro ⟨h1, e, he, hq⟩
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    rcases h with k | t
    · simp only [Height.toNat] at h1 he hlt
      have hi : k - lo < X.len + 1 := by omega
      obtain ⟨hx, e', he', hg', hr'⟩ := win_reg hN hB hY hg hr (k - lo) hi
      rw [show 2 * k - 2 * lo = 2 * (k - lo) by omega, he'] at he
      cases he
      obtain ⟨a₀, ha₀, rfl⟩ := (hS.img _ _ _ (hY.reg_ok _) hg' hr' q).1 hq
      refine ⟨.regular (k - lo) :: a₀, ⟨rfl, hi, ha₀⟩, ?_⟩
      rw [Emb.ptMap_cons]
      simp only [Height.toNat]
      rw [getD_of_get he']
      simp only [hShift, List.cons.injEq, Height.regular.injEq, and_true]
      omega
    · simp only [Height.toNat] at h1 he hlt
      have hj : t - lo < X.len := by omega
      obtain ⟨hx, e', -, -, he', -, -, hg', hr', -⟩ := win_sing hN hB hY hg hr (t - lo) hj
      rw [show 2 * t + 1 - 2 * lo = 2 * (t - lo) + 1 by omega, he'] at he
      cases he
      obtain ⟨a₀, ha₀, rfl⟩ := (hS.img _ _ _ (hY.sing_ok _) hg' hr' q).1 hq
      refine ⟨.singular (t - lo) :: a₀, ⟨rfl, hj, ha₀⟩, ?_⟩
      rw [Emb.ptMap_cons]
      simp only [Height.toNat]
      rw [getD_of_get he']
      simp only [hShift, List.cons.injEq, Height.singular.injEq, and_true]
      omega
  · rintro ⟨a, ha, hc⟩
    rcases a with _ | ⟨h₀, a₀⟩
    · exact ha.elim
    rw [Emb.ptMap_cons, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases h₀ with i | j
    · obtain ⟨-, hi, ha₀⟩ := ha
      obtain ⟨hx, e', he', hg', hr'⟩ := win_reg hN hB hY hg hr i hi
      refine ⟨by simp [hShift, Height.toNat]; omega, e', ?_, ?_⟩
      · simp only [hShift, Height.toNat, show 2 * (lo + i) - 2 * lo = 2 * i by omega]; exact he'
      · rw [getD_of_get (by simpa [Height.toNat] using he')]
        exact (hS.img _ _ _ (hY.reg_ok _) hg' hr' _).2 ⟨a₀, ha₀, rfl⟩
    · obtain ⟨-, hj, ha₀⟩ := ha
      obtain ⟨hx, e', -, -, he', -, -, hg', hr', -⟩ := win_sing hN hB hY hg hr j hj
      refine ⟨by simp [hShift, Height.toNat]; omega, e', ?_, ?_⟩
      · simp only [hShift, Height.toNat, show 2 * (lo + j) + 1 - 2 * lo = 2 * j + 1 by omega]
        exact he'
      · rw [getD_of_get (by simpa [Height.toNat] using he')]
        exact (hS.img _ _ _ (hY.sing_ok _) hg' hr' _).2 ⟨a₀, ha₀, rfl⟩

theorem le_zz {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) (a b : List Height) (ha : leZ P X a a) (hb : leZ P X b b) :
    leZ P X a b ↔ leZ P Y (E.ptMap a) (E.ptMap b) := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  have hX := restrict_ok hN hB hY hg hr
  rcases a with _ | ⟨_ | _, a₀⟩
  · exact ha.elim
  all_goals rcases b with _ | ⟨_ | _, b₀⟩
  all_goals try exact hb.elim
  · rename_i i k
    obtain ⟨-, hi, ha₀⟩ := ha
    obtain ⟨-, hk, hb₀⟩ := hb
    obtain ⟨hx, e, he, hg', hr'⟩ := win_reg hN hB hY hg hr i hi
    simp only [Emb.ptMap_cons, hShift, leZ, Height.toNat]
    constructor
    · rintro ⟨rfl, hh, h⟩
      rw [getD_of_get he]
      exact ⟨rfl, hx, (hS.le _ _ _ (hY.reg_ok _) hg' hr' _ _ ha₀ hb₀).1 h⟩
    · rintro ⟨hik, hh, h⟩
      obtain rfl : i = k := by omega
      rw [getD_of_get he] at h
      exact ⟨rfl, hi, (hS.le _ _ _ (hY.reg_ok _) hg' hr' _ _ ha₀ hb₀).2 h⟩
  · rename_i i j
    obtain ⟨-, hi, ha₀⟩ := ha
    obtain ⟨-, hj, hb₀⟩ := hb
    obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, hg', hr', hpA, hpB, -, -⟩ :=
      win_sing hN hB hY hg hr j hj
    simp only [Emb.ptMap_cons, hShift, leZ, Height.toNat]
    rw [getD_of_get he]
    have tA := hS.rel _ _ _ _ (hY.fwd_ok _) (by rw [hY.fwd_tgt]; exact hg') hpA
    have tB := hS.rel _ _ _ _ (hY.bwd_ok _) (by rw [hY.bwd_tgt]; exact hg') hpB
    rw [hX.fwd_src, hX.fwd_tgt] at tA
    rw [hX.bwd_src, hX.bwd_tgt] at tB
    have he₁' : ss[2 * (j + 1)]? = some e₁ := by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact he₁
    constructor
    · rintro ⟨hh, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
      · refine ⟨hx, .inl ⟨rfl, ?_⟩⟩
        rw [getD_of_get he₀]
        exact (tA _ _ ha₀ hb₀).1 h
      · refine ⟨hx, .inr ⟨by omega, ?_⟩⟩
        rw [getD_of_get he₁']
        exact (tB _ _ ha₀ hb₀).1 h
    · rintro ⟨hh, (⟨hij, h⟩ | ⟨hij, h⟩)⟩
      · obtain rfl : i = j := by omega
        rw [getD_of_get he₀] at h
        exact ⟨hj, .inl ⟨rfl, (tA _ _ ha₀ hb₀).2 h⟩⟩
      · obtain rfl : i = j + 1 := by omega
        rw [getD_of_get he₁'] at h
        exact ⟨hj, .inr ⟨rfl, (tB _ _ ha₀ hb₀).2 h⟩⟩
  · simp [Emb.ptMap_cons, hShift, leZ]
  · rename_i j k
    obtain ⟨-, hj, ha₀⟩ := ha
    obtain ⟨-, hk, hb₀⟩ := hb
    obtain ⟨hx, e, -, -, he, -, -, hg', hr', -⟩ := win_sing hN hB hY hg hr j hj
    simp only [Emb.ptMap_cons, hShift, leZ, Height.toNat]
    constructor
    · rintro ⟨rfl, hh, h⟩
      rw [getD_of_get he]
      exact ⟨rfl, hx, (hS.le _ _ _ (hY.sing_ok _) hg' hr' _ _ ha₀ hb₀).1 h⟩
    · rintro ⟨hjk, hh, h⟩
      obtain rfl : j = k := by omega
      rw [getD_of_get he] at h
      exact ⟨rfl, hj, (hS.le _ _ _ (hY.sing_ok _) hg' hr' _ _ ha₀ hb₀).2 h⟩

end Img

theorem two_step {rA rB rA' rB' : List Height → List Height → Prop} {a c a' c' : List Height}
    {ι : List Height → List Height} {pt : List Height → Prop}
    (hA : ∀ b, pt b → (rA a b ↔ rA' a' (ι b))) (hB : ∀ b, pt b → (rB b c ↔ rB' (ι b) c'))
    (hpt : ∀ b, rA a b → pt b) (hmid : ∀ b', rB' b' c' → ∃ b, pt b ∧ b' = ι b) :
    (∃ b, rA a b ∧ rB b c) ↔ (∃ b', rA' a' b' ∧ rB' b' c') := by
  constructor
  · rintro ⟨b, h1, h2⟩
    exact ⟨ι b, (hA b (hpt b h1)).1 h1, (hB b (hpt b h1)).1 h2⟩
  · rintro ⟨b', h1, h2⟩
    obtain ⟨b, hb, rfl⟩ := hmid b' h2
    exact ⟨b, (hA b hb).2 h1, (hB b hb).2 h2⟩

section Rel

variable (hL : Lawful L) (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hS : SubBnd O P)

include hL hN hB hS in
/-- A point related to the image of `e₀` lies in the image of the pulled-back embedding. -/
theorem mid_pt {m : L.Mor} {e₀ e₁ : Emb} {m' : L.Mor} (hm : L.MorOK m) (hg : P.good (L.tgt m) e₀)
    (hp : O.pullback m e₀ = some (e₁, m')) {b' c₀ : List Height} (hc₀ : P.le (L.tgt m') c₀ c₀)
    (hr : P.rel m b' (e₀.ptMap c₀)) : ∃ b, P.le (L.src m') b b ∧ b' = e₁.ptMap b := by
  obtain ⟨-, hsrc, htgt⟩ := hB.PV m e₀ e₁ m' hm hg hp
  obtain ⟨e', g', hp', hg', him⟩ := hN.PB m e₀ hm hg
  rw [hp, Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  have hin : inImg (e₀.ptMap c₀) e₀ :=
    (hS.img _ _ _ (hL.tgt_ok m hm) hg htgt _).2 ⟨c₀, hc₀, rfl⟩
  have hb' : inImg b' e₁ := (him b').2 ⟨_, hin, hr⟩
  exact (hS.img _ _ _ (hL.src_ok m hm) hg' hsrc b').1 hb'

include hL hP hN hB hS in
theorem rel_zz {f : ZMap L} (hf : f.OK) {E : Emb} (hg : goodZ P f.cod E) {E₁ : Emb} {g : ZMap L}
    (h : pullbackZ O f E = some (E₁, g)) (a c : List Height) (ha : leZ P g.dom a a)
    (hc : leZ P g.cod c c) : relZ P g a c ↔ relZ P f (E₁.ptMap a) (E.ptMap c) := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  obtain ⟨hgok, -, -⟩ := pullbackZ_ok hP hN hB hf hg h
  obtain ⟨hlo, hhi, D, hE₁, hgE₁, -, hdom, hcod, hdl, hcl, -, -, hSng, hRg⟩ :=
    pullbackZ_sem hP hN hB.uniq hf hg h
  subst hE₁
  have hhl := hg.1
  have hhc := hg.2.1
  have hlohi := reg_mono hf (show (⟨lo, hlo⟩ : Fin (f.cod.len + 1)) ≤ ⟨hi, hhi⟩ from
    Fin.mk_le_mk.mpr hhl)
  have hlt := fun (k : Fin f.dom.len) => lt_reg_iff hf k ⟨lo, hlo⟩
  have hlt' := fun (k : Fin f.dom.len) => lt_reg_iff hf k ⟨hi, hhi⟩
  generalize hlo₁ : (f.reg ⟨lo, hlo⟩).val = lo₁ at *
  generalize hhi₁ : (f.reg ⟨hi, hhi⟩).val = hi₁ at *
  -- transport along the components
  have tS : ∀ j : Fin g.dom.len, ∃ (hp : lo₁ + j.val < f.dom.len) (e₀ e₁ : Emb),
      (f.sing ⟨lo₁ + j.val, hp⟩).val = lo + (g.sing j).val ∧
      ss[2 * (g.sing j).val + 1]? = some e₀ ∧ D[2 * j.val + 1]? = some e₁ ∧
      O.pullback (f.singC ⟨lo₁ + j.val, hp⟩) e₀ = some (e₁, g.singC j) ∧
      P.good (L.tgt (f.singC ⟨lo₁ + j.val, hp⟩)) e₀ ∧
      ∀ a c, P.le (g.dom.sing j) a a → P.le (g.cod.sing (g.sing j)) c c →
        (P.rel (g.singC j) a c ↔ P.rel (f.singC ⟨lo₁ + j.val, hp⟩) (e₁.ptMap a) (e₀.ptMap c)) := by
    intro j
    obtain ⟨hp, e₀, e₁, hs, he₀, he₁, hpb⟩ := hSng j
    obtain ⟨hx, e, -, -, he, -, -, hge, -⟩ := win_sing hN hB hf.cod_ok hg hcod (g.sing j).val
      (g.sing j).isLt
    rw [he₀, Option.some.injEq] at he
    subst he
    have hgood : P.good (L.tgt (f.singC ⟨lo₁ + j.val, hp⟩)) e₀ := by
      rw [hf.singC_tgt]
      have : f.sing ⟨lo₁ + j.val, hp⟩ = ⟨lo + (g.sing j).val, hx⟩ := Fin.ext hs
      rw [this]; exact hge
    refine ⟨hp, e₀, e₁, hs, he₀, he₁, hpb, hgood, fun a c ha hc => ?_⟩
    have := hS.rel _ _ _ _ (hf.singC_ok _) hgood hpb a c (by rw [hgok.singC_src]; exact ha)
      (by rw [hgok.singC_tgt]; exact hc)
    exact this
  have tR : ∀ k : Fin (g.cod.len + 1), ∃ (hk : lo + k.val < f.cod.len + 1) (e₀ e₁ : Emb),
      (f.reg ⟨lo + k.val, hk⟩).val = lo₁ + (g.reg k).val ∧
      ss[2 * k.val]? = some e₀ ∧ D[2 * (g.reg k).val]? = some e₁ ∧
      ∀ a c, P.le (g.dom.reg (g.reg k)) a a → P.le (g.cod.reg k) c c →
        (P.rel (g.regC k) a c ↔ P.rel (f.regC ⟨lo + k.val, hk⟩) (e₁.ptMap a) (e₀.ptMap c)) := by
    intro k
    obtain ⟨hk, e₀, e₁, hr, he₀, he₁, hpb⟩ := hRg k
    obtain ⟨hx, e, he, hge, -⟩ := win_reg hN hB hf.cod_ok hg hcod k.val k.isLt
    rw [he₀, Option.some.injEq] at he
    subst he
    refine ⟨hk, e₀, e₁, hr, he₀, he₁, fun a c ha hc => ?_⟩
    have := hS.rel _ _ _ _ (hf.regC_ok _) (by rw [hf.regC_tgt]; exact hge) hpb a c
      (by rw [hgok.regC_src]; exact ha) (by rw [hgok.regC_tgt]; exact hc)
    exact this
  -- the four kinds of pairs of points
  rcases a with _ | ⟨_ | j, a₀⟩
  · exact ha.elim
  all_goals rcases c with _ | ⟨_ | t, c₀⟩
  all_goals try exact hc.elim
  · -- regular, regular
    rename_i i k
    obtain ⟨-, hi, ha₀⟩ := ha
    obtain ⟨-, hk, hc₀⟩ := hc
    simp only [Emb.ptMap_cons, hShift, relZ, Height.toNat]
    obtain ⟨hk', e₀, e₁, hr, he₀, he₁, hT⟩ := tR ⟨k, hk⟩
    dsimp only at hk' hr he₀ hT
    constructor
    · rintro ⟨hh, hgr, hrel⟩
      subst hgr
      refine ⟨hk', by omega, ?_⟩
      rw [getD_of_get he₀, getD_of_get he₁]
      exact (hT a₀ c₀ ha₀ hc₀).1 hrel
    · rintro ⟨hh, hfr, hrel⟩
      obtain rfl : (g.reg ⟨k, hk⟩).val = i := by omega
      rw [getD_of_get he₀, getD_of_get he₁] at hrel
      exact ⟨hk, rfl, (hT a₀ c₀ ha₀ hc₀).2 hrel⟩
  · -- regular, singular
    rename_i i
    obtain ⟨-, hi, ha₀⟩ := ha
    obtain ⟨-, ht, hc₀⟩ := hc
    simp only [Emb.ptMap_cons, hShift, relZ, Height.toNat]
    have ht' : lo + t < f.cod.len := by omega
    suffices key : relRS P g i t ht a₀ c₀ ↔ relRS P f (lo₁ + i) (lo + t) ht'
        ((D.getD (2 * i) .pt).ptMap a₀) ((ss.getD (2 * t + 1) .pt).ptMap c₀) from
      ⟨fun ⟨_, H⟩ => ⟨ht', key.1 H⟩, fun ⟨_, H⟩ => ⟨ht, key.2 H⟩⟩
    -- the codomain legs at `t`
    obtain ⟨hxt, ec, ec₀, ec₁, hec, hec₀, hec₁, hgc, hrc, hpcA, hpcB, -, -⟩ :=
      win_sing hN hB hf.cod_ok hg hcod t ht
    rw [getD_of_get hec]
    unfold relRS
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
    · -- through the forward leg of the domain
      constructor
      · rintro ⟨hi', hst, H⟩
        obtain ⟨hp, e₀, e₁, hs, he₀, he₁, hpb, hgood, hT⟩ := tS ⟨i, hi'⟩
        dsimp only at hp hs he₁ hpb hgood hT
        obtain ⟨hxd, ed, ed₀, -, hed, hed₀, -, hgd, hrd, hpdA, -, -, -⟩ :=
          win_sing hN hB hf.dom_ok hgE₁ hdom i hi'
        rw [he₁, Option.some.injEq] at hed
        subst hed
        refine ⟨hp, by omega, ?_⟩
        subst hst
        rw [hec, Option.some.injEq] at he₀
        subst he₀
        rw [getD_of_get hed₀]
        have tA := hS.rel _ _ _ _ (hf.dom_ok.fwd_ok _) (by rw [hf.dom_ok.fwd_tgt]; exact hgd) hpdA
        rw [hgok.dom_ok.fwd_src, hgok.dom_ok.fwd_tgt] at tA
        refine (two_step (pt := fun b => P.le (g.dom.sing ⟨i, hi'⟩) b b) (ι := e₁.ptMap)
          (fun b hb => tA a₀ b ha₀ hb) (fun b hb => hT b c₀ hb hc₀) (fun b hb => ?_)
          (fun b' hb' => ?_)).1 H
        · have := (hS.relpt _ _ _ (hgok.dom_ok.fwd_ok _) hb).2
          rwa [hgok.dom_ok.fwd_tgt] at this
        · obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.singC_ok _) hgood hpb
            (by rw [hgok.singC_tgt]; exact hc₀) hb'
          rw [hgok.singC_src] at hb
          exact ⟨b, hb, rfl⟩
      · rintro ⟨hp, hst, H⟩
        have hi' : i < g.dom.len := by
          rcases Nat.lt_or_ge i g.dom.len with h' | h'
          · exact h'
          · exfalso
            have h2 := (hlt' ⟨lo₁ + i, hp⟩).2 (by dsimp only; omega)
            dsimp only at h2
            omega
        obtain ⟨hp', e₀, e₁, hs, he₀, he₁, hpb, hgood, hT⟩ := tS ⟨i, hi'⟩
        dsimp only at hp' hs he₁ hpb hgood hT
        obtain ⟨hxd, ed, ed₀, -, hed, hed₀, -, hgd, hrd, hpdA, -, -, -⟩ :=
          win_sing hN hB hf.dom_ok hgE₁ hdom i hi'
        rw [he₁, Option.some.injEq] at hed
        subst hed
        have hst' : (g.sing ⟨i, hi'⟩).val = t := by omega
        refine ⟨hi', hst', ?_⟩
        subst hst'
        rw [hec, Option.some.injEq] at he₀
        subst he₀
        rw [getD_of_get hed₀] at H
        have tA := hS.rel _ _ _ _ (hf.dom_ok.fwd_ok _) (by rw [hf.dom_ok.fwd_tgt]; exact hgd) hpdA
        rw [hgok.dom_ok.fwd_src, hgok.dom_ok.fwd_tgt] at tA
        refine (two_step (pt := fun b => P.le (g.dom.sing ⟨i, hi'⟩) b b) (ι := e₁.ptMap)
          (fun b hb => tA a₀ b ha₀ hb) (fun b hb => hT b c₀ hb hc₀) (fun b hb => ?_)
          (fun b' hb' => ?_)).2 H
        · have := (hS.relpt _ _ _ (hgok.dom_ok.fwd_ok _) hb).2
          rwa [hgok.dom_ok.fwd_tgt] at this
        · obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.singC_ok _) hgood hpb
            (by rw [hgok.singC_tgt]; exact hc₀) hb'
          rw [hgok.singC_src] at hb
          exact ⟨b, hb, rfl⟩
    · -- through the backward leg of the domain
      constructor
      · rintro ⟨j, hj, rfl, hst, H⟩
        obtain ⟨hp, e₀, e₁, hs, he₀, he₁, hpb, hgood, hT⟩ := tS ⟨j, hj⟩
        dsimp only at hp hs he₁ hpb hgood hT
        obtain ⟨hxd, ed, -, ed₁, hed, -, hed₁, hgd, hrd, -, hpdB, -, -⟩ :=
          win_sing hN hB hf.dom_ok hgE₁ hdom j hj
        rw [he₁, Option.some.injEq] at hed
        subst hed
        refine ⟨lo₁ + j, hp, by omega, by omega, ?_⟩
        subst hst
        rw [hec, Option.some.injEq] at he₀
        subst he₀
        rw [getD_of_get (show D[2 * (j + 1)]? = some ed₁ by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact hed₁)]
        have tB := hS.rel _ _ _ _ (hf.dom_ok.bwd_ok _) (by rw [hf.dom_ok.bwd_tgt]; exact hgd) hpdB
        rw [hgok.dom_ok.bwd_src, hgok.dom_ok.bwd_tgt] at tB
        refine (two_step (pt := fun b => P.le (g.dom.sing ⟨j, hj⟩) b b) (ι := e₁.ptMap)
          (fun b hb => tB a₀ b ha₀ hb) (fun b hb => hT b c₀ hb hc₀) (fun b hb => ?_)
          (fun b' hb' => ?_)).1 H
        · have := (hS.relpt _ _ _ (hgok.dom_ok.bwd_ok _) hb).2
          rwa [hgok.dom_ok.bwd_tgt] at this
        · obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.singC_ok _) hgood hpb
            (by rw [hgok.singC_tgt]; exact hc₀) hb'
          rw [hgok.singC_src] at hb
          exact ⟨b, hb, rfl⟩
      · rintro ⟨j', hj', hij, hst, H⟩
        have hge : lo₁ ≤ j' := by
          rcases Nat.lt_or_ge j' lo₁ with h' | h'
          · exfalso
            have h2 := (hlt ⟨j', hj'⟩).1 (by dsimp only; omega)
            dsimp only at h2
            omega
          · exact h'
        obtain ⟨j, rfl⟩ : ∃ j, j' = lo₁ + j := ⟨j' - lo₁, by omega⟩
        obtain rfl : i = j + 1 := by omega
        have hj : j < g.dom.len := by omega
        obtain ⟨hp, e₀, e₁, hs, he₀, he₁, hpb, hgood, hT⟩ := tS ⟨j, hj⟩
        dsimp only at hp hs he₁ hpb hgood hT
        obtain ⟨hxd, ed, -, ed₁, hed, -, hed₁, hgd, hrd, -, hpdB, -, -⟩ :=
          win_sing hN hB hf.dom_ok hgE₁ hdom j hj
        rw [he₁, Option.some.injEq] at hed
        subst hed
        have hst' : (g.sing ⟨j, hj⟩).val = t := by omega
        refine ⟨j, hj, rfl, hst', ?_⟩
        subst hst'
        rw [hec, Option.some.injEq] at he₀
        subst he₀
        rw [getD_of_get (show D[2 * (j + 1)]? = some ed₁ by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact hed₁)] at H
        have tB := hS.rel _ _ _ _ (hf.dom_ok.bwd_ok _) (by rw [hf.dom_ok.bwd_tgt]; exact hgd) hpdB
        rw [hgok.dom_ok.bwd_src, hgok.dom_ok.bwd_tgt] at tB
        refine (two_step (pt := fun b => P.le (g.dom.sing ⟨j, hj⟩) b b) (ι := e₁.ptMap)
          (fun b hb => tB a₀ b ha₀ hb) (fun b hb => hT b c₀ hb hc₀) (fun b hb => ?_)
          (fun b' hb' => ?_)).2 H
        · have := (hS.relpt _ _ _ (hgok.dom_ok.bwd_ok _) hb).2
          rwa [hgok.dom_ok.bwd_tgt] at this
        · obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.singC_ok _) hgood hpb
            (by rw [hgok.singC_tgt]; exact hc₀) hb'
          rw [hgok.singC_src] at hb
          exact ⟨b, hb, rfl⟩
    · -- through the regular component at the lower end of the fibre
      obtain ⟨hk, e₀, e₁, hr, he₀, he₁, hT⟩ := tR ⟨t, by omega⟩
      dsimp only at hk hr he₀ hT
      rw [hec₀, Option.some.injEq] at he₀
      subst he₀
      have c1 : Fin.castSucc (⟨t, ht⟩ : Fin g.cod.len) = ⟨t, by omega⟩ := rfl
      have c2 : Fin.castSucc (⟨lo + t, ht'⟩ : Fin f.cod.len) = ⟨lo + t, hk⟩ := rfl
      rw [c1, c2]
      have tB := hS.rel _ _ _ _ (hf.cod_ok.fwd_ok _) (by rw [hf.cod_ok.fwd_tgt]; exact hgc) hpcA
      rw [hgok.cod_ok.fwd_src, hgok.cod_ok.fwd_tgt] at tB
      have key : ∀ (ha' : P.le (g.dom.reg (g.reg ⟨t, by omega⟩)) a₀ a₀),
          (∃ b, P.rel (g.regC ⟨t, by omega⟩) a₀ b ∧ P.rel (g.cod.fwd ⟨t, ht⟩) b c₀) ↔
          (∃ b', P.rel (f.regC ⟨lo + t, hk⟩) (e₁.ptMap a₀) b' ∧
            P.rel (f.cod.fwd ⟨lo + t, ht'⟩) b' (ec.ptMap c₀)) := fun ha' =>
        two_step (pt := fun b => P.le (g.cod.reg ⟨t, by omega⟩) b b) (ι := ec₀.ptMap)
          (fun b hb => hT a₀ b ha' hb) (fun b hb => tB b c₀ hb hc₀)
          (fun b hb => by
            have := (hS.relpt _ _ _ (hgok.regC_ok _) hb).2
            rwa [hgok.regC_tgt] at this)
          (fun b' hb' => by
            obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.cod_ok.fwd_ok _)
              (by rw [hf.cod_ok.fwd_tgt]; exact hgc) hpcA
              (by rw [hgok.cod_ok.fwd_tgt]; exact hc₀) hb'
            rw [hgok.cod_ok.fwd_src] at hb
            exact ⟨b, hb, rfl⟩)
      have hiff : (g.reg ⟨t, by omega⟩).val = i ↔ (f.reg ⟨lo + (t), hk⟩).val = lo₁ + i := by
        constructor <;> intro <;> omega
      rw [← hiff]
      refine and_congr_right fun hgr => ?_
      have ha' : P.le (g.dom.reg (g.reg ⟨t, by omega⟩)) a₀ a₀ := by
        have : g.reg ⟨t, by omega⟩ = ⟨i, hi⟩ := Fin.ext hgr
        rw [this]; exact ha₀
      rw [hgr] at he₁
      rw [getD_of_get he₁]
      exact key ha'
    · -- through the regular component at the upper end of the fibre
      obtain ⟨hk, e₀, e₁, hr, he₀, he₁, hT⟩ := tR ⟨t + 1, by omega⟩
      dsimp only at hk hr he₀ hT
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, hec₁, Option.some.injEq] at he₀
      subst he₀
      have c1 : Fin.succ (⟨t, ht⟩ : Fin g.cod.len) = ⟨t + 1, by omega⟩ := rfl
      have c2 : Fin.succ (⟨lo + t, ht'⟩ : Fin f.cod.len) = ⟨lo + (t + 1), hk⟩ := rfl
      rw [c1, c2]
      have tB := hS.rel _ _ _ _ (hf.cod_ok.bwd_ok _) (by rw [hf.cod_ok.bwd_tgt]; exact hgc) hpcB
      rw [hgok.cod_ok.bwd_src, hgok.cod_ok.bwd_tgt] at tB
      have key : ∀ (ha' : P.le (g.dom.reg (g.reg ⟨t + 1, by omega⟩)) a₀ a₀),
          (∃ b, P.rel (g.regC ⟨t + 1, by omega⟩) a₀ b ∧ P.rel (g.cod.bwd ⟨t, ht⟩) b c₀) ↔
          (∃ b', P.rel (f.regC ⟨lo + (t + 1), hk⟩) (e₁.ptMap a₀) b' ∧
            P.rel (f.cod.bwd ⟨lo + t, ht'⟩) b' (ec.ptMap c₀)) := fun ha' =>
        two_step (pt := fun b => P.le (g.cod.reg ⟨t + 1, by omega⟩) b b) (ι := ec₁.ptMap)
          (fun b hb => hT a₀ b ha' hb) (fun b hb => tB b c₀ hb hc₀)
          (fun b hb => by
            have := (hS.relpt _ _ _ (hgok.regC_ok _) hb).2
            rwa [hgok.regC_tgt] at this)
          (fun b' hb' => by
            obtain ⟨b, hb, rfl⟩ := mid_pt hL hN hB hS (hf.cod_ok.bwd_ok _)
              (by rw [hf.cod_ok.bwd_tgt]; exact hgc) hpcB
              (by rw [hgok.cod_ok.bwd_tgt]; exact hc₀) hb'
            rw [hgok.cod_ok.bwd_src] at hb
            exact ⟨b, hb, rfl⟩)
      have hiff : (g.reg ⟨t + 1, by omega⟩).val = i ↔ (f.reg ⟨lo + (t + 1), hk⟩).val = lo₁ + i := by
        constructor <;> intro <;> omega
      rw [← hiff]
      refine and_congr_right fun hgr => ?_
      have ha' : P.le (g.dom.reg (g.reg ⟨t + 1, by omega⟩)) a₀ a₀ := by
        have : g.reg ⟨t + 1, by omega⟩ = ⟨i, hi⟩ := Fin.ext hgr
        rw [this]; exact ha₀
      rw [hgr] at he₁
      rw [getD_of_get he₁]
      exact key ha'
  · simp [Emb.ptMap_cons, hShift, relZ]
  · -- singular, singular
    obtain ⟨-, hj, ha₀⟩ := ha
    obtain ⟨-, ht, hc₀⟩ := hc
    simp only [Emb.ptMap_cons, hShift, relZ, Height.toNat]
    obtain ⟨hp, e₀, e₁, hs, he₀, he₁, -, -, hT⟩ := tS ⟨j, hj⟩
    dsimp only at hp hs he₁ hT
    constructor
    · rintro ⟨hh, hst, hrel⟩
      subst hst
      refine ⟨hp, by omega, ?_⟩
      rw [getD_of_get he₀, getD_of_get he₁]
      exact (hT a₀ c₀ ha₀ hc₀).1 hrel
    · rintro ⟨hh, hfs, hrel⟩
      obtain rfl : (g.sing ⟨j, hj⟩).val = t := by omega
      rw [getD_of_get he₀, getD_of_get he₁] at hrel
      exact ⟨hj, rfl, (hT a₀ c₀ ha₀ hc₀).2 hrel⟩

end Rel

section Comp

variable (hL : Lawful L) (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hS : SubBnd O P)

include hN hB in
/-- The data of a window of the restriction, at a regular height. -/
theorem sub_reg {Y : Zigzag L} (hY : Y.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P Y (.win lo hi ss)) {X : Zigzag L} (hr : restrictZ O Y (.win lo hi ss) = some X)
    {lo' hi' : Nat} {ss' : List Emb} (hg' : goodZ P X (.win lo' hi' ss')) (i : Nat)
    (hi : i < hi' - lo' + 1) :
    ∃ (hx : lo + lo' + i < Y.len + 1) (hx' : lo' + i < X.len + 1) (e e' : Emb),
      ss[2 * (lo' + i)]? = some e ∧ ss'[2 * i]? = some e' ∧ P.good (Y.reg ⟨lo + lo' + i, hx⟩) e ∧
      O.restrict (Y.reg ⟨lo + lo' + i, hx⟩) e = some (X.reg ⟨lo' + i, hx'⟩) ∧
      P.good (X.reg ⟨lo' + i, hx'⟩) e' := by
  have hXl := (restrictZ_sem hN hB.uniq hY hg hr).1
  have := hg'.1; have := hg'.2.1; have hl' := hg'.2.2.1
  obtain ⟨hx, e, he, hge, hre⟩ := win_reg hN hB hY hg hr (lo' + i) (by omega)
  have ey : Y.reg ⟨lo + (lo' + i), hx⟩ = Y.reg ⟨lo + lo' + i, by omega⟩ :=
    congrArg _ (Fin.ext (by simp; omega))
  rw [ey] at hge hre
  obtain ⟨e', he'⟩ : ∃ e', ss'[2 * i]? = some e' :=
    ⟨ss'[2 * i]'(by omega), List.getElem?_eq_getElem _⟩
  exact ⟨by omega, by omega, e, e', he, he', hge, hre, hg'.2.2.2.1 i e' he' (by omega)⟩

include hN hB in
/-- The data of a window of the restriction, at a singular height. -/
theorem sub_sing {Y : Zigzag L} (hY : Y.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P Y (.win lo hi ss)) {X : Zigzag L} (hr : restrictZ O Y (.win lo hi ss) = some X)
    {lo' hi' : Nat} {ss' : List Emb} (hg' : goodZ P X (.win lo' hi' ss')) (j : Nat)
    (hj : j < hi' - lo') :
    ∃ (hx : lo + lo' + j < Y.len) (hx' : lo' + j < X.len) (e e₀ e₁ e' e₀' e₁' : Emb),
      ss[2 * (lo' + j) + 1]? = some e ∧ ss[2 * (lo' + j)]? = some e₀ ∧
      ss[2 * (lo' + j) + 2]? = some e₁ ∧
      ss'[2 * j + 1]? = some e' ∧ ss'[2 * j]? = some e₀' ∧ ss'[2 * j + 2]? = some e₁' ∧
      P.good (Y.sing ⟨lo + lo' + j, hx⟩) e ∧
      O.restrict (Y.sing ⟨lo + lo' + j, hx⟩) e = some (X.sing ⟨lo' + j, hx'⟩) ∧
      O.pullback (Y.fwd ⟨lo + lo' + j, hx⟩) e = some (e₀, X.fwd ⟨lo' + j, hx'⟩) ∧
      O.pullback (Y.bwd ⟨lo + lo' + j, hx⟩) e = some (e₁, X.bwd ⟨lo' + j, hx'⟩) ∧
      P.good (X.sing ⟨lo' + j, hx'⟩) e' ∧
      (∀ a, inImg a e₀' ↔ Pre (P.rel (X.fwd ⟨lo' + j, hx'⟩)) (inImg · e') a) ∧
      (∀ a, inImg a e₁' ↔ Pre (P.rel (X.bwd ⟨lo' + j, hx'⟩)) (inImg · e') a) := by
  have hXl := (restrictZ_sem hN hB.uniq hY hg hr).1
  have := hg'.1; have := hg'.2.1; have hl' := hg'.2.2.1
  obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, hge, hre, hpA, hpB, -, -⟩ :=
    win_sing hN hB hY hg hr (lo' + j) (by omega)
  have ey : ∀ {β : Type} (F : Fin Y.len → β), F ⟨lo + (lo' + j), hx⟩ = F ⟨lo + lo' + j, by omega⟩ :=
    fun F => congrArg F (Fin.ext (by simp; omega))
  rw [ey Y.sing] at hge hre
  rw [ey Y.fwd] at hpA
  rw [ey Y.bwd] at hpB
  have gi : ∀ y, y < ss'.length → ∃ e, ss'[y]? = some e := fun y hy =>
    ⟨ss'[y], List.getElem?_eq_getElem hy⟩
  obtain ⟨e', he'⟩ := gi (2 * j + 1) (by omega)
  obtain ⟨e₀', he₀'⟩ := gi (2 * j) (by omega)
  obtain ⟨e₁', he₁'⟩ := gi (2 * j + 2) (by omega)
  obtain ⟨hgood, hF, hBw⟩ := hg'.2.2.2.2 j e' he' (by omega)
  exact ⟨by omega, by omega, e, e₀, e₁, e', e₀', e₁', he, he₀, he₁, he', he₀', he₁', hge, hre, hpA,
    hpB, hgood, hF e₀' he₀', hBw e₁' he₁'⟩

theorem compL_getElem {lo' : Nat} {ss ss' : List Emb} {x : Nat} (hx : x < ss'.length) :
    (Emb.compL (ss.drop (2 * lo')) ss')[x]'(by rw [Emb.compL_length]; exact hx) =
      Emb.comp (ss.getD (2 * lo' + x) .pt) ss'[x] := by
  have := Emb.comp_get (ss := ss) (ss' := ss') (lo' := lo') x
  rw [List.getElem?_eq_getElem (by rw [Emb.compL_length]; exact hx), List.getElem?_eq_getElem hx,
    Option.map_some, Option.some.injEq] at this
  exact this

include hN hB hS in
theorem cimg_zz {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) {E' : Emb} (hg' : goodZ P X E') (c : List Height) :
    inImg c (E.comp E') ↔ ∃ a, inImg a E' ∧ c = E.ptMap a := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases E' with _ | ⟨lo', hi', ss'⟩
  · exact hg'.elim
  have hl' := hg'.2.2.1
  rw [Emb.comp_win]
  rcases c with _ | ⟨h, q⟩
  · refine ⟨fun h => h.elim, fun ⟨a, ha, he⟩ => ?_⟩
    rcases a with _ | ⟨h₀, a₀⟩
    · exact ha.elim
    · simp [Emb.ptMap] at he
  rw [inImg_win, fib_iff]
  simp only [Emb.compL_length]
  constructor
  · rintro ⟨h1, hlt, hq⟩
    have hx := hlt
    rw [compL_getElem hx] at hq
    rcases h with k | t
    · simp only [Height.toNat] at h1 hx hq
      have hi : k - lo - lo' < hi' - lo' + 1 := by omega
      obtain ⟨hxx, hx', e, e', he, he', hge, hre, hge'⟩ := sub_reg hN hB hY hg hr hg' _ hi
      have i1 : 2 * k - 2 * (lo + lo') = 2 * (k - lo - lo') := by omega
      simp only [i1, List.getElem_eq_getElem?_get, he', Option.get_some] at hq
      rw [show 2 * lo' + 2 * (k - lo - lo') = 2 * (lo' + (k - lo - lo')) by omega,
        getD_of_get he] at hq
      obtain ⟨a₀, ha₀, rfl⟩ := (hS.cimg _ _ _ _ (hY.reg_ok _) hge hre hge' q).1 hq
      refine ⟨.regular (lo' + (k - lo - lo')) :: a₀, ⟨by simp [Height.toNat]; omega, e', ?_, ha₀⟩, ?_⟩
      · simp only [Height.toNat, show 2 * (lo' + (k - lo - lo')) - 2 * lo' = 2 * (k - lo - lo') by
          omega]; exact he'
      · rw [Emb.ptMap_cons]
        simp only [Height.toNat]
        rw [getD_of_get he]
        simp only [hShift, List.cons.injEq, Height.regular.injEq, and_true]
        omega
    · simp only [Height.toNat] at h1 hx hq
      have hj : t - lo - lo' < hi' - lo' := by omega
      obtain ⟨hxx, hx', e, -, -, e', -, -, he, -, -, he', -, -, hge, hre, -, -, hge', -, -⟩ :=
        sub_sing hN hB hY hg hr hg' _ hj
      have i1 : 2 * t + 1 - 2 * (lo + lo') = 2 * (t - lo - lo') + 1 := by omega
      simp only [i1, List.getElem_eq_getElem?_get, he', Option.get_some] at hq
      rw [show 2 * lo' + (2 * (t - lo - lo') + 1) = 2 * (lo' + (t - lo - lo')) + 1 by omega,
        getD_of_get he] at hq
      obtain ⟨a₀, ha₀, rfl⟩ := (hS.cimg _ _ _ _ (hY.sing_ok _) hge hre hge' q).1 hq
      refine ⟨.singular (lo' + (t - lo - lo')) :: a₀, ⟨by simp [Height.toNat]; omega, e', ?_, ha₀⟩, ?_⟩
      · simp only [Height.toNat, show 2 * (lo' + (t - lo - lo')) + 1 - 2 * lo' =
          2 * (t - lo - lo') + 1 by omega]; exact he'
      · rw [Emb.ptMap_cons]
        simp only [Height.toNat]
        rw [getD_of_get he]
        simp only [hShift, List.cons.injEq, Height.singular.injEq, and_true]
        omega
  · rintro ⟨a, ha, hc⟩
    rcases a with _ | ⟨h₀, a₀⟩
    · exact ha.elim
    rw [Emb.ptMap_cons, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨h1, e', he', ha₀⟩ := ha
    have hlt := (List.getElem?_eq_some_iff.mp he').1
    rcases h₀ with i | j
    · simp only [Height.toNat] at h1 he' hlt
      have hi : i - lo' < hi' - lo' + 1 := by omega
      obtain ⟨hxx, hx', e, e'', he, he'', hge, hre, hge'⟩ := sub_reg hN hB hY hg hr hg' _ hi
      rw [show 2 * i - 2 * lo' = 2 * (i - lo') by omega, he'', Option.some.injEq] at he'
      subst he'
      have hx : 2 * (lo + i) - 2 * (lo + lo') < ss'.length := by omega
      simp only [hShift, Height.toNat]
      refine ⟨by omega, hx, ?_⟩
      rw [compL_getElem hx]
      have i1 : 2 * (lo + i) - 2 * (lo + lo') = 2 * (i - lo') := by omega
      simp only [i1, List.getElem_eq_getElem?_get, he'', Option.get_some,
        show 2 * lo' + 2 * (i - lo') = 2 * (lo' + (i - lo')) by omega, getD_of_get he]
      rw [show 2 * i = 2 * (lo' + (i - lo')) by omega, getD_of_get he]
      exact (hS.cimg _ _ _ _ (hY.reg_ok _) hge hre hge' _).2 ⟨a₀, ha₀, rfl⟩
    · simp only [Height.toNat] at h1 he' hlt
      have hj : j - lo' < hi' - lo' := by omega
      obtain ⟨hxx, hx', e, -, -, e'', -, -, he, -, -, he'', -, -, hge, hre, -, -, hge', -, -⟩ :=
        sub_sing hN hB hY hg hr hg' _ hj
      rw [show 2 * j + 1 - 2 * lo' = 2 * (j - lo') + 1 by omega, he'', Option.some.injEq] at he'
      subst he'
      have hx : 2 * (lo + j) + 1 - 2 * (lo + lo') < ss'.length := by omega
      simp only [hShift, Height.toNat]
      refine ⟨by omega, hx, ?_⟩
      rw [compL_getElem hx]
      have i1 : 2 * (lo + j) + 1 - 2 * (lo + lo') = 2 * (j - lo') + 1 := by omega
      simp only [i1, List.getElem_eq_getElem?_get, he'', Option.get_some,
        show 2 * lo' + (2 * (j - lo') + 1) = 2 * (lo' + (j - lo')) + 1 by omega, getD_of_get he]
      rw [show 2 * j + 1 = 2 * (lo' + (j - lo')) + 1 by omega, getD_of_get he]
      exact (hS.cimg _ _ _ _ (hY.sing_ok _) hge hre hge' _).2 ⟨a₀, ha₀, rfl⟩

theorem compL_get' {lo' : Nat} {ss ss' : List Emb} {x : Nat} {e : Emb}
    (h : (Emb.compL (ss.drop (2 * lo')) ss')[x]? = some e) :
    ∃ e', ss'[x]? = some e' ∧ e = Emb.comp (ss.getD (2 * lo' + x) .pt) e' := by
  rw [Emb.comp_get, Option.map_eq_some_iff] at h
  obtain ⟨e', he', rfl⟩ := h
  exact ⟨e', he', rfl⟩

include hL hN hB hS in
theorem cgood_zz {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) {E' : Emb} (hg' : goodZ P X E') : goodZ P Y (E.comp E') := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases E' with _ | ⟨lo', hi', ss'⟩
  · exact hg'.elim
  have hX := restrict_ok hN hB hY hg hr
  have hXl := (restrictZ_sem hN hB.uniq hY hg hr).1
  have := hg'.1; have := hg'.2.1; have hl' := hg'.2.2.1; have := hg.2.1; have := hg.1
  rw [Emb.comp_win]
  refine ⟨by omega, by omega, by rw [Emb.compL_length]; omega, fun i e he h => ?_,
    fun j e he h => ?_⟩
  · obtain ⟨e', he', rfl⟩ := compL_get' he
    have hi : i < hi' - lo' + 1 := by
      have := (List.getElem?_eq_some_iff.mp he').1; omega
    obtain ⟨hxx, hx', E₀, e'', hE₀, he'', hge, hre, hge'⟩ := sub_reg hN hB hY hg hr hg' i hi
    rw [he', Option.some.injEq] at he''
    subst he''
    rw [show 2 * lo' + 2 * i = 2 * (lo' + i) by omega, getD_of_get hE₀]
    exact hS.cgood _ _ _ _ (hY.reg_ok _) hge hre hge'
  · obtain ⟨e', he', rfl⟩ := compL_get' he
    have hj : j < hi' - lo' := by
      have := (List.getElem?_eq_some_iff.mp he').1; omega
    obtain ⟨hxx, hx', Es, E₀, E₁, e'', e₀', e₁', hEs, hE₀, hE₁, he'', he₀', he₁', hge, hre, hpA,
      hpB, hge', hF', hB'⟩ := sub_sing hN hB hY hg hr hg' j hj
    rw [he', Option.some.injEq] at he''
    subst he''
    rw [show 2 * lo' + (2 * j + 1) = 2 * (lo' + j) + 1 by omega, getD_of_get hEs]
    obtain ⟨hxa, hxb, eR₀, eR₀', hER₀, heR₀', hgR₀, hrR₀, hgR₀'⟩ := sub_reg hN hB hY hg hr hg' j
      (by omega)
    rw [hE₀, Option.some.injEq] at hER₀
    subst hER₀
    rw [he₀', Option.some.injEq] at heR₀'
    subst heR₀'
    obtain ⟨hxc, hxd, eR₁, eR₁', hER₁, heR₁', hgR₁, hrR₁, hgR₁'⟩ := sub_reg hN hB hY hg hr hg' (j + 1)
      (by omega)
    rw [show 2 * (lo' + (j + 1)) = 2 * (lo' + j) + 2 by omega, hE₁, Option.some.injEq] at hER₁
    subst hER₁
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, he₁', Option.some.injEq] at heR₁'
    subst heR₁'
    have tA := hS.rel _ _ _ _ (hY.fwd_ok _) (by rw [hY.fwd_tgt]; exact hge) hpA
    have tB := hS.rel _ _ _ _ (hY.bwd_ok _) (by rw [hY.bwd_tgt]; exact hge) hpB
    rw [hX.fwd_src, hX.fwd_tgt] at tA
    rw [hX.bwd_src, hX.bwd_tgt] at tB
    -- the fibre condition, along one leg
    have fib : ∀ {m : L.Mor} {Em e₀' : Emb} {m' : L.Mor} {R : L.Obj},
        L.MorOK m → P.good (L.tgt m) Es → O.pullback m Es = some (Em, m') →
        L.ObjOK (L.src m) → P.good (L.src m) Em → O.restrict (L.src m) Em = some R →
        P.good R e₀' → L.src m' = R → L.tgt m' = X.sing ⟨lo' + j, hx'⟩ →
        (∀ a, inImg a e₀' ↔ Pre (P.rel m') (inImg · e') a) →
        (∀ a c, P.le R a a → P.le (X.sing ⟨lo' + j, hx'⟩) c c →
          (P.rel m' a c ↔ P.rel m (Em.ptMap a) (Es.ptMap c))) →
        ∀ a, inImg a (Em.comp e₀') ↔ Pre (P.rel m) (inImg · (Es.comp e')) a := by
      intro m Em e₀' m' R hm hgm hpm hRo hgEm hrEm hge₀' hs ht hF T a
      rw [hS.cimg _ _ _ _ hRo hgEm hrEm hge₀']
      constructor
      · rintro ⟨a₀, ha₀, rfl⟩
        obtain ⟨c₀, hc₀, hrel⟩ := (hF a₀).1 ha₀
        have pa := (hS.relpt _ _ _ (hB.PV _ _ _ _ hm hgm hpm).1 hrel)
        rw [hs, ht] at pa
        refine ⟨Es.ptMap c₀, (hS.cimg _ _ _ _ (hY.sing_ok _) hge hre hge' _).2 ⟨c₀, hc₀, rfl⟩,
          (T a₀ c₀ pa.1 pa.2).1 hrel⟩
      · rintro ⟨c, hc, hrel⟩
        obtain ⟨c₀, hc₀, rfl⟩ := (hS.cimg _ _ _ _ (hY.sing_ok _) hge hre hge' _).1 hc
        have pc := hS.pts _ _ _ hge' hc₀
        obtain ⟨a₀, ha₀, rfl⟩ := mid_pt hL hN hB hS hm hgm hpm (by rw [ht]; exact pc) hrel
        rw [hs] at ha₀
        exact ⟨a₀, (hF a₀).2 ⟨c₀, hc₀, (T a₀ c₀ ha₀ pc).2 hrel⟩, rfl⟩
    refine ⟨hS.cgood _ _ _ _ (hY.sing_ok _) hge hre hge', fun e₀ he₀ => ?_, fun e₁ he₁ => ?_⟩
    · obtain ⟨e₀'', he₀'', rfl⟩ := compL_get' he₀
      rw [he₀', Option.some.injEq] at he₀''
      subst he₀''
      rw [show 2 * lo' + 2 * j = 2 * (lo' + j) by omega, getD_of_get hE₀]
      exact fib (hY.fwd_ok _) (by rw [hY.fwd_tgt]; exact hge) hpA (by rw [hY.fwd_src]; exact hY.reg_ok _)
        (by rw [hY.fwd_src]; exact hgR₀) (by rw [hY.fwd_src]; exact hrR₀) hgR₀'
        (hX.fwd_src _) (hX.fwd_tgt _) hF' tA
    · obtain ⟨e₁'', he₁'', rfl⟩ := compL_get' he₁
      rw [he₁', Option.some.injEq] at he₁''
      subst he₁''
      rw [show 2 * lo' + (2 * j + 2) = 2 * (lo' + j) + 2 by omega, getD_of_get hE₁]
      exact fib (hY.bwd_ok _) (by rw [hY.bwd_tgt]; exact hge) hpB (by rw [hY.bwd_src]; exact hY.reg_ok _)
        (by rw [hY.bwd_src]; exact hgR₁) (by rw [hY.bwd_src]; exact hrR₁) hgR₁'
        (hX.bwd_src _) (hX.bwd_tgt _) hB' tB

include hL hN hB hS in
theorem cres_zz {Y : Zigzag L} (hY : Y.OK) {E : Emb} (hg : goodZ P Y E) {X : Zigzag L}
    (hr : restrictZ O Y E = some X) {E' : Emb} (hg' : goodZ P X E') :
    restrictZ O Y (E.comp E') = restrictZ O X E' := by
  have hX := restrict_ok hN hB hY hg hr
  have hgc := cgood_zz hL hN hB hS hY hg hr hg'
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases E' with _ | ⟨lo', hi', ss'⟩
  · exact hg'.elim
  have hXl := (restrictZ_sem hN hB.uniq hY hg hr).1
  rw [Emb.comp_win] at hgc ⊢
  obtain ⟨N, hN', -⟩ := goodZ_restrict hN hX hg'
  obtain ⟨N', hN'', -⟩ := goodZ_restrict hN hY hgc
  rw [hN', hN'']
  obtain ⟨l1, R1, S1⟩ := restrictZ_sem hN hB.uniq hY hgc hN''
  obtain ⟨l2, R2, S2⟩ := restrictZ_sem hN hB.uniq hX hg' hN'
  have hlen : N'.len = N.len := by rw [l1, l2]; omega
  congr 1
  refine zigzag_ext hlen (fun ⟨i, hi⟩ => ?_) (fun ⟨j, hj⟩ => ?_) (fun ⟨j, hj⟩ => ?_)
    (fun ⟨j, hj⟩ => ?_)
  · obtain ⟨hx, e, he, h1⟩ := R1 i hi
    obtain ⟨hx', e', he', h2⟩ := R2 i (by omega)
    obtain ⟨e'', he'', rfl⟩ := compL_get' he
    rw [he', Option.some.injEq] at he''
    subst he''
    obtain ⟨hxx, hx'', E₀, e₀, hE₀, he₀, hge, hre, hge'⟩ := sub_reg hN hB hY hg hr hg' i (by omega)
    rw [he', Option.some.injEq] at he₀
    subst he₀
    rw [show 2 * lo' + 2 * i = 2 * (lo' + i) by omega, getD_of_get hE₀] at h1
    rw [hS.cres _ _ _ _ (hY.reg_ok _) hge hre hge'] at h1
    exact Option.some.inj (h1.symm.trans h2)
  all_goals
    obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, h1, p1, q1⟩ := S1 j hj
    obtain ⟨hx', e', e₀', e₁', he', he₀', he₁', h2, p2, q2⟩ := S2 j (by omega)
    obtain ⟨e'', he'', rfl⟩ := compL_get' he
    rw [he', Option.some.injEq] at he''
    subst he''
    obtain ⟨hxx, hx'', Es, E₀, E₁, f₀, f₁, f₂, hEs, hE₀, hE₁, hf₀, -, -, hge, hre, hpA, hpB, hge',
      -, -⟩ := sub_sing hN hB hY hg hr hg' j (by omega)
    rw [he', Option.some.injEq] at hf₀
    subst hf₀
    rw [show 2 * lo' + (2 * j + 1) = 2 * (lo' + j) + 1 by omega, getD_of_get hEs] at h1 p1 q1
  · rw [hS.cres _ _ _ _ (hY.sing_ok _) hge hre hge'] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · rw [hS.cpb _ _ _ _ _ _ _ (hY.fwd_ok _) (by rw [hY.fwd_tgt]; exact hge) hpA
      (by rw [hX.fwd_tgt]; exact hge') p2, Option.some.injEq, Prod.mk.injEq] at p1
    exact p1.2.symm
  · rw [hS.cpb _ _ _ _ _ _ _ (hY.bwd_ok _) (by rw [hY.bwd_tgt]; exact hge) hpB
      (by rw [hX.bwd_tgt]; exact hge') q2, Option.some.injEq, Prod.mk.injEq] at q1
    exact q1.2.symm

include hL hP hN hB hS in
theorem cpb_zz {f : ZMap L} (hf : f.OK) {E : Emb} (hg : goodZ P f.cod E) {E₁ : Emb} {g : ZMap L}
    (h : pullbackZ O f E = some (E₁, g)) {E' : Emb} (hg' : goodZ P g.cod E') {E₁' : Emb}
    {g' : ZMap L} (h' : pullbackZ O g E' = some (E₁', g')) :
    pullbackZ O f (E.comp E') = some (E₁.comp E₁', g') := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases E' with _ | ⟨lo', hi', ss'⟩
  · exact hg'.elim
  obtain ⟨hgok, hdomR, hcodR⟩ := pullbackZ_ok hP hN hB hf hg h
  obtain ⟨hgok', hdomR', hcodR'⟩ := pullbackZ_ok hP hN hB hgok hg' h'
  have hgc := cgood_zz hL hN hB hS hf.cod_ok hg hcodR hg'
  have hci := cimg_zz hN hB hS hf.cod_ok hg hcodR hg'
  have hcr := cres_zz hL hN hB hS hf.cod_ok hg hcodR hg'
  obtain ⟨hlo, hhi, D, hE₁, hgE₁, himE₁, -, -, hdl, hcl, -, -, hSng, hRg⟩ :=
    pullbackZ_sem hP hN hB.uniq hf hg h
  subst hE₁
  obtain ⟨hlo', hhi', D', hE₁', hgE₁', himE₁', -, -, hdl', hcl', hreg', -, hSng', hRg'⟩ :=
    pullbackZ_sem hP hN hB.uniq hgok hg' h'
  subst hE₁'
  have hgc₁ := cgood_zz hL hN hB hS hf.dom_ok hgE₁ hdomR hgE₁'
  have hci₁ := cimg_zz hN hB hS hf.dom_ok hgE₁ hdomR hgE₁'
  have hcr₁ := cres_zz hL hN hB hS hf.dom_ok hgE₁ hdomR hgE₁'
  rw [Emb.comp_win] at hgc hci hcr hgc₁ hci₁ hcr₁ ⊢
  rw [Emb.comp_win]
  obtain ⟨⟨E'', g''⟩, hr, hgr, himr⟩ := pullbackZ_spec hP hN hf hgc
  dsimp only at hgr himr
  -- the pulled-back window is the composite
  have hE : E'' = .win ((f.reg ⟨lo, hlo⟩).val + (g.reg ⟨lo', hlo'⟩).val)
      ((f.reg ⟨lo, hlo⟩).val + (g.reg ⟨hi', hhi'⟩).val)
      (Emb.compL (D.drop (2 * (g.reg ⟨lo', hlo'⟩).val)) D') := by
    refine goodZ_uniq hB.ne hB.uniq hgr hgc₁ (fun x => ?_)
    rw [himr x, hci₁ x]
    constructor
    · rintro ⟨c, hc, hrel⟩
      obtain ⟨c₀, hc₀, rfl⟩ := (hci c).1 hc
      have pc := pts_zz hS hg' hc₀
      have hin : inImg ((Emb.win lo hi ss).ptMap c₀) (.win lo hi ss) :=
        (img_zz hN hB hS hf.cod_ok hg hcodR _).2 ⟨c₀, pc, rfl⟩
      obtain ⟨a₀, pa, rfl⟩ := (img_zz hN hB hS hf.dom_ok hgE₁ hdomR x).1
        ((himE₁ x).2 ⟨_, hin, hrel⟩)
      exact ⟨a₀, (himE₁' a₀).2 ⟨c₀, hc₀, (rel_zz hL hP hN hB hS hf hg h a₀ c₀ pa pc).2 hrel⟩, rfl⟩
    · rintro ⟨a₀, ha₀, rfl⟩
      obtain ⟨c₀, hc₀, hrel⟩ := (himE₁' a₀).1 ha₀
      have pa := pts_zz hS hgE₁' ha₀
      have pc := pts_zz hS hg' hc₀
      exact ⟨_, (hci _).2 ⟨c₀, hc₀, rfl⟩, (rel_zz hL hP hN hB hS hf hg h a₀ c₀ pa pc).1 hrel⟩
  subst hE
  obtain ⟨hgok'', hdomR'', hcodR''⟩ := pullbackZ_ok hP hN hB hf hgc hr
  have hd : g''.dom = g'.dom := Option.some.inj (hdomR''.symm.trans (hcr₁.trans hdomR'))
  have hc : g''.cod = g'.cod := Option.some.inj (hcodR''.symm.trans (hcr.trans hcodR'))
  obtain ⟨hlo'', hhi'', D'', hE'', -, -, -, -, hdl'', hcl'', hreg'', -, hSng'', hRg''⟩ :=
    pullbackZ_sem hP hN hB.uniq hf hgc hr
  -- the start of the composite window
  have hcl0 := hg'.2.1
  have hlh' := hg'.1
  obtain ⟨hk0, -, -, hr0, -, -, -⟩ := hRg ⟨lo', by omega⟩
  dsimp only at hk0 hr0
  rw [hr, Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, zmap_ext_dual hd hc (fun ⟨j, hj⟩ => ?_) (fun ⟨j, hj⟩ => ?_) hreg'' hreg'
    (fun ⟨k, hk⟩ => ?_)⟩
  · -- singular maps
    have hj' : j < g'.dom.len := by rw [← hd]; exact hj
    obtain ⟨hp'', e₀'', e₁'', hs'', -, -, -⟩ := hSng'' ⟨j, hj⟩
    obtain ⟨hp', f₀, f₁, hs', -, -, -⟩ := hSng' ⟨j, hj'⟩
    obtain ⟨hp, k₀, k₁, hs, -, -, -⟩ := hSng ⟨_, hp'⟩
    dsimp only at hs'' hs' hs hp'' hp' hp
    have e1 : f.sing ⟨(f.reg ⟨lo + lo', hlo''⟩).val + j, hp''⟩ =
        f.sing ⟨(f.reg ⟨lo, hlo⟩).val + ((g.reg ⟨lo', hlo'⟩).val + j), hp⟩ :=
      congrArg _ (Fin.ext (by simp only; omega))
    rw [e1, hs, hs'] at hs''
    show (g''.sing ⟨j, hj⟩).val = (g'.sing ⟨j, hj'⟩).val
    omega
  · -- singular components
    have hj' : j < g'.dom.len := by rw [← hd]; exact hj
    obtain ⟨hp'', e₀'', e₁'', hs'', he₀'', -, hpb''⟩ := hSng'' ⟨j, hj⟩
    obtain ⟨hp', f₀, f₁, hs', hf₀, -, hpb'⟩ := hSng' ⟨j, hj'⟩
    obtain ⟨hp, k₀, k₁, hs, hk₀, -, hpb⟩ := hSng ⟨_, hp'⟩
    dsimp only at hs'' hs' hs hp'' hp' hp he₀'' hf₀ hk₀ hpb'' hpb' hpb
    have e1 : (⟨(f.reg ⟨lo + lo', hlo''⟩).val + j, hp''⟩ : Fin f.dom.len) =
        ⟨(f.reg ⟨lo, hlo⟩).val + ((g.reg ⟨lo', hlo'⟩).val + j), hp⟩ := Fin.ext (by simp only; omega)
    have hsj : (g''.sing ⟨j, hj⟩).val = (g'.sing ⟨j, hj'⟩).val := by
      have := hs''; rw [congrArg f.sing e1, hs, hs'] at this; omega
    rw [e1] at hpb''
    obtain ⟨f₀', hf₀', rfl⟩ := compL_get' he₀''
    rw [hsj, hf₀, Option.some.injEq] at hf₀'
    subst hf₀'
    rw [show 2 * lo' + (2 * (g''.sing ⟨j, hj⟩).val + 1) = 2 * (g.sing ⟨_, hp'⟩).val + 1 by omega,
      getD_of_get hk₀] at hpb''
    -- goodness of the two embeddings
    have gk₀ : P.good (L.tgt (f.singC ⟨_, hp⟩)) k₀ := by
      rw [hf.singC_tgt]
      have hb : lo + (g.sing ⟨_, hp'⟩).val < f.cod.len := by have := (g.sing ⟨_, hp'⟩).isLt; omega
      have := (hg.2.2.2.2 _ k₀ hk₀ hb).1
      rwa [show f.sing ⟨_, hp⟩ = ⟨lo + (g.sing ⟨_, hp'⟩).val, hb⟩ from Fin.ext hs]
    have gf₀ : P.good (L.tgt (g.singC ⟨_, hp'⟩)) f₀ := by
      rw [hgok.singC_tgt]
      have hb : lo' + (g'.sing ⟨j, hj'⟩).val < g.cod.len := by
        have := (g'.sing ⟨j, hj'⟩).isLt; have := hgok'.cod_ok; omega
      have := (hg'.2.2.2.2 _ f₀ hf₀ hb).1
      rwa [show g.sing ⟨_, hp'⟩ = ⟨lo' + (g'.sing ⟨j, hj'⟩).val, hb⟩ from Fin.ext hs']
    rw [hS.cpb _ _ _ _ _ _ _ (hf.singC_ok _) gk₀ hpb gf₀ hpb', Option.some.injEq,
      Prod.mk.injEq] at hpb''
    exact hpb''.2.symm
  · -- regular components
    have hk' : k < g'.cod.len + 1 := by rw [← hc]; exact hk
    obtain ⟨hq'', e₀'', e₁'', hr'', he₀'', -, hpb''⟩ := hRg'' ⟨k, hk⟩
    obtain ⟨hq', f₀, f₁, hr', hf₀, -, hpb'⟩ := hRg' ⟨k, hk'⟩
    obtain ⟨hq, k₀, k₁, hr₀, hk₀, -, hpb⟩ := hRg ⟨_, hq'⟩
    dsimp only at hq'' hq' hq hr'' hr' hr₀ he₀'' hf₀ hk₀ hpb'' hpb' hpb
    have e1 : (⟨lo + lo' + k, hq''⟩ : Fin (f.cod.len + 1)) = ⟨lo + (lo' + k), hq⟩ :=
      Fin.ext (by simp only; omega)
    rw [e1] at hpb''
    obtain ⟨f₀', hf₀', rfl⟩ := compL_get' he₀''
    rw [hf₀, Option.some.injEq] at hf₀'
    subst hf₀'
    rw [show 2 * lo' + 2 * k = 2 * (lo' + k) by omega, getD_of_get hk₀] at hpb''
    have gk₀ : P.good (L.tgt (f.regC ⟨_, hq⟩)) k₀ := by
      rw [hf.regC_tgt]; exact hg.2.2.2.1 _ k₀ hk₀ hq
    have gf₀ : P.good (L.tgt (g.regC ⟨_, hq'⟩)) f₀ := by
      rw [hgok.regC_tgt]; exact hg'.2.2.2.1 _ f₀ hf₀ hq'
    rw [hS.cpb _ _ _ _ _ _ _ (hf.regC_ok _) gk₀ hpb gf₀ hpb', Option.some.injEq,
      Prod.mk.injEq] at hpb''
    exact hpb''.2.symm

end Comp

end Zz

/-- The sub-diagram facts one level up. -/
theorem SubBnd.zz {O : NbOps L} {P : PtOps L} (hL : Lawful L) (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P)
    (hS : SubBnd O P) : SubBnd O.zz P.zz where
  pts _ _ _ hg ha := pts_zz hS hg ha
  relpt _ a c hf h := relpt_zz hS hf a c h
  img _ _ _ hY hg hr c := img_zz hN hB hS hY hg hr c
  le _ _ _ hY hg hr a b ha hb := le_zz hN hB hS hY hg hr a b ha hb
  rel _ _ _ _ hf hg h a c ha hc := rel_zz hL hP hN hB hS hf hg h a c ha hc
  cgood _ _ _ _ hY hg hr hg' := cgood_zz hL hN hB hS hY hg hr hg'
  cimg _ _ _ _ hY hg hr hg' c := cimg_zz hN hB hS hY hg hr hg' c
  cres _ _ _ _ hY hg hr hg' := cres_zz hL hN hB hS hY hg hr hg'
  cpb _ _ _ _ _ _ _ hf hg h hg' h' := cpb_zz hL hP hN hB hS hf hg h hg' h'

/-- The sub-diagram facts in every dimension, over a lawful level. -/
theorem SubBnd.iter {L : Level} (hL : Lawful L) :
    (n : Nat) → SubBnd (NbOps.iter L n) (PtOps.iter L n)
  | 0 => SubBnd.base L
  | n + 1 => (SubBnd.iter hL n).zz (hL.iter n) (PtBnd.iter L n) (NbBnd.iter L n) (PbBnd.iter hL n)

end Diagram.Typing
