module

public import Diagram.Typing.ConstDeg

/-!
# Diagram.Typing.IdEmb — identity embeddings, and full windows at every level

The identity embedding `idE L n X` of an object of level `n` is the whole of `X`: the point at
level zero, and every height with the identity embedding of its slice one level up. It is
good, restricts to `X`, pulls back along any valid map to the identity embedding of its source
with the map itself, is downward closed and contains every point (`IdEmbOK`, `idOK_iter`).

The full window `fullE ι X lo hi` of a zigzag is the window of heights `[lo, hi]` with the
identity embedding of every slice. Over the base level it is the window `full lo hi`. Full
windows are good, downward closed, restrict to the window of slices and legs
(`restrict_fullE_eq`), and pull back to full windows with the window components of the map
(`pb_fullE_eq`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {L : Level}

/-- The identity embeddings of one level. -/
structure IdEmbOK (O : NbOps L) (P : PtOps L) (ι : L.Obj → Emb) : Prop where
  good : ∀ X, L.ObjOK X → P.good X (ι X)
  res : ∀ X, L.ObjOK X → O.restrict X (ι X) = some X
  pb : ∀ f, L.MorOK f → O.pullback f (ι (L.tgt f)) = some (ι (L.src f), f)
  down : ∀ X, L.ObjOK X → ∀ c p, inImg p (ι X) → P.le X c p → inImg c (ι X)
  all : ∀ X, L.ObjOK X → ∀ p, P.le X p p → inImg p (ι X)

theorem IdEmbOK.base (L : Level) : IdEmbOK (NbOps.base L) (PtOps.base L) (fun _ => .pt) where
  good _ _ := rfl
  res _ _ := rfl
  pb _ _ := rfl
  down _ _ c _ _ h := by rw [h.1]; trivial
  all _ _ p h := by rw [h.1]; trivial

section Zz

variable {O : NbOps L} {P : PtOps L} {ι : L.Obj → Emb}

theorem IdEmbOK.part (hL : Lawful L) (hI : IdEmbOK O P ι) :
    PartOK O P (opId L) (opId L) ι L.ObjOK L.MorOK where
  okO _ h := h
  okM _ h := h
  vsrc f h := hL.src_ok f h
  vtgt f h := hL.tgt_ok f h
  src _ _ := rfl
  tgt _ _ := rfl
  good := hI.good
  res := hI.res
  pb := hI.pb
  down := hI.down

theorem vOz_id {X : Zigzag L} (hX : X.OK) : VOz (opId L) L.ObjOK L.MorOK X :=
  ⟨hX, hX, hX.reg_ok, hX.sing_ok, hX.fwd_ok, hX.bwd_ok⟩

theorem vMz_id {f : ZMap L} (hf : f.OK) : VMz (opId L) L.ObjOK L.MorOK f :=
  ⟨hf, hf, vOz_id hf.dom_ok, vOz_id hf.cod_ok, hf.singC_ok, hf.regC_ok⟩

theorem IdEmbOK.zz (hL : Lawful L) (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P)
    (hI : IdEmbOK O P ι) : IdEmbOK O.zz P.zz (peZ ι) where
  good X hX := ((hI.part hL).zz hP hN hB).good X (vOz_id hX)
  res X hX := ((hI.part hL).zz hP hN hB).res X (vOz_id hX)
  pb f hf := ((hI.part hL).zz hP hN hB).pb f (vMz_id hf)
  down X hX := ((hI.part hL).zz hP hN hB).down X (vOz_id hX)
  all X hX p hp := by
    obtain ⟨-, h⟩ := cover_zz (ι := Unit) (pe := fun _ => ι) (F := opId L) (VO := L.ObjOK)
      (VM := L.MorOK) (fun X hX p hp => ⟨(), hI.all X hX p hp⟩) (vOz_id hX) p hp
    exact h

end Zz

/-- The identity embeddings in every dimension. -/
def idE (L : Level) : (n : Nat) → (L.iter n).Obj → Emb
  | 0 => fun _ => .pt
  | n + 1 => peZ (idE L n)

theorem idOK_iter {L : Level} (hL : Lawful L) :
    ∀ n, IdEmbOK (NbOps.iter L n) (PtOps.iter L n) (idE L n)
  | 0 => IdEmbOK.base L
  | n + 1 => (idOK_iter hL n).zz (hL.iter n) (PtBnd.iter L n) (NbBnd.iter L n) (PbBnd.iter hL n)

/-! ## Full windows -/

section Window

variable {O : NbOps L} {P : PtOps L} {ι : L.Obj → Emb}

/-- The identity embeddings of the slices of `X` at heights `[lo, hi]`, interleaved. -/
def ilvW (ι : L.Obj → Emb) (X : Zigzag L) (lo hi : Nat) : List Emb :=
  List.ofFn (n := 2 * (hi - lo) + 1) fun y =>
    if y.val % 2 = 0 then
      (if h : lo + y.val / 2 < X.len + 1 then ι (X.reg ⟨lo + y.val / 2, h⟩) else .pt)
    else (if h : lo + y.val / 2 < X.len then ι (X.sing ⟨lo + y.val / 2, h⟩) else .pt)

/-- The full window `[lo, hi]`: every height, with the identity embedding of its slice. -/
def fullE (ι : L.Obj → Emb) (X : Zigzag L) (lo hi : Nat) : Emb := .win lo hi (ilvW ι X lo hi)

theorem ilvW_length (ι : L.Obj → Emb) (X : Zigzag L) (lo hi : Nat) :
    (ilvW ι X lo hi).length = 2 * (hi - lo) + 1 := by
  simp [ilvW]

theorem ilvW_reg (ι : L.Obj → Emb) (X : Zigzag L) {lo hi i : Nat} (hi' : i ≤ hi - lo)
    (h : lo + i < X.len + 1) : (ilvW ι X lo hi)[2 * i]? = some (ι (X.reg ⟨lo + i, h⟩)) := by
  simp only [ilvW, List.getElem?_ofFn]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [Option.some.injEq]
  rw [show (2 * i) % 2 = 0 by omega]
  simp only [↓reduceIte]
  have e : 2 * i / 2 = i := by omega
  simp only [e, h, ↓reduceDIte]

theorem ilvW_sing (ι : L.Obj → Emb) (X : Zigzag L) {lo hi j : Nat} (hj' : j < hi - lo)
    (h : lo + j < X.len) : (ilvW ι X lo hi)[2 * j + 1]? = some (ι (X.sing ⟨lo + j, h⟩)) := by
  simp only [ilvW, List.getElem?_ofFn]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [Option.some.injEq]
  rw [show (2 * j + 1) % 2 = 1 by omega]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  have e : (2 * j + 1) / 2 = j := by omega
  simp only [e, h, ↓reduceDIte]

theorem ilvW_reg' (ι : L.Obj → Emb) (X : Zigzag L) {lo hi i : Nat} {e : Emb}
    (he : (ilvW ι X lo hi)[2 * i]? = some e) (h : lo + i < X.len + 1) :
    e = ι (X.reg ⟨lo + i, h⟩) := by
  have hl : 2 * i < (ilvW ι X lo hi).length := by
    rcases Nat.lt_or_ge (2 * i) (ilvW ι X lo hi).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at he; cases he
  rw [ilvW_length] at hl
  rw [ilvW_reg ι X (by omega) h, Option.some.injEq] at he
  exact he.symm

theorem ilvW_sing' (ι : L.Obj → Emb) (X : Zigzag L) {lo hi j : Nat} {e : Emb}
    (he : (ilvW ι X lo hi)[2 * j + 1]? = some e) (h : lo + j < X.len) :
    e = ι (X.sing ⟨lo + j, h⟩) := by
  have hl : 2 * j + 1 < (ilvW ι X lo hi).length := by
    rcases Nat.lt_or_ge (2 * j + 1) (ilvW ι X lo hi).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at he; cases he
  rw [ilvW_length] at hl
  rw [ilvW_sing ι X (by omega) h, Option.some.injEq] at he
  exact he.symm

theorem inImg_fullE_reg {X : Zigzag L} {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ X.len) (i : Nat)
    (a : List Height) :
    inImg (.regular i :: a) (fullE ι X lo hi) ↔
      lo ≤ i ∧ i ≤ hi ∧ ∃ h : i < X.len + 1, inImg a (ι (X.reg ⟨i, h⟩)) := by
  rw [fullE, inImg_win]
  simp only [Height.toNat]
  constructor
  · rintro ⟨h0, e, he, ha⟩
    have hl : 2 * i - 2 * lo < (ilvW ι X lo hi).length := by
      rcases Nat.lt_or_ge (2 * i - 2 * lo) (ilvW ι X lo hi).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at he; cases he
    rw [ilvW_length] at hl
    have e2 : 2 * i - 2 * lo = 2 * (i - lo) := by omega
    rw [e2] at he
    have hx : lo + (i - lo) < X.len + 1 := by omega
    have := ilvW_reg' ι X he hx
    subst this
    refine ⟨by omega, by omega, by omega, ?_⟩
    have e3 : lo + (i - lo) = i := by omega
    simp only [e3] at ha
    exact ha
  · rintro ⟨h0, h3, hx, ha⟩
    refine ⟨by omega, ι (X.reg ⟨lo + (i - lo), by omega⟩), ?_, ?_⟩
    · rw [show 2 * i - 2 * lo = 2 * (i - lo) by omega]
      exact ilvW_reg ι X (by omega) _
    · have e3 : lo + (i - lo) = i := by omega
      simp only [e3]
      exact ha

theorem inImg_fullE_sing {X : Zigzag L} {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ X.len) (j : Nat)
    (a : List Height) :
    inImg (.singular j :: a) (fullE ι X lo hi) ↔
      lo ≤ j ∧ j < hi ∧ ∃ h : j < X.len, inImg a (ι (X.sing ⟨j, h⟩)) := by
  rw [fullE, inImg_win]
  simp only [Height.toNat]
  constructor
  · rintro ⟨h0, e, he, ha⟩
    have hl : 2 * j + 1 - 2 * lo < (ilvW ι X lo hi).length := by
      rcases Nat.lt_or_ge (2 * j + 1 - 2 * lo) (ilvW ι X lo hi).length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at he; cases he
    rw [ilvW_length] at hl
    have e2 : 2 * j + 1 - 2 * lo = 2 * (j - lo) + 1 := by omega
    rw [e2] at he
    have hx : lo + (j - lo) < X.len := by omega
    have := ilvW_sing' ι X he hx
    subst this
    refine ⟨by omega, by omega, by omega, ?_⟩
    have e3 : lo + (j - lo) = j := by omega
    simp only [e3] at ha
    exact ha
  · rintro ⟨h0, h3, hx, ha⟩
    refine ⟨by omega, ι (X.sing ⟨lo + (j - lo), by omega⟩), ?_, ?_⟩
    · rw [show 2 * j + 1 - 2 * lo = 2 * (j - lo) + 1 by omega]
      exact ilvW_sing ι X (by omega) _
    · have e3 : lo + (j - lo) = j := by omega
      simp only [e3]
      exact ha

theorem inImg_fullE_nil {X : Zigzag L} {lo hi : Nat} : ¬ inImg [] (fullE ι X lo hi) :=
  fun h => h

variable (hN : NbBnd O P) (hI : IdEmbOK O P ι)
include hN hI

/-- The preimage of an identity embedding is the identity embedding. -/
theorem IdEmbOK.pre (hL : Lawful L) {f : L.Mor} (hf : L.MorOK f) (a : List Height) :
    Pre (P.rel f) (inImg · (ι (L.tgt f))) a ↔ inImg a (ι (L.src f)) := by
  obtain ⟨e', g', hpb, -, him⟩ := hN.PB f (ι (L.tgt f)) hf (hI.good _ (hL.tgt_ok f hf))
  rw [hI.pb f hf, Option.some.injEq, Prod.mk.injEq] at hpb
  obtain ⟨rfl, rfl⟩ := hpb
  exact (him a).symm

theorem goodZ_fullE (hL : Lawful L) {X : Zigzag L} (hX : X.OK) {lo hi : Nat} (h1 : lo ≤ hi)
    (h2 : hi ≤ X.len) : goodZ P X (fullE ι X lo hi) := by
  refine ⟨h1, h2, ilvW_length ι X lo hi, fun i e he h => ?_, fun j e he h => ?_⟩
  · rw [ilvW_reg' ι X he h]; exact hI.good _ (hX.reg_ok _)
  · rw [ilvW_sing' ι X he h]
    refine ⟨hI.good _ (hX.sing_ok _), fun e₀ he₀ a => ?_, fun e₁ he₁ a => ?_⟩
    · rw [ilvW_reg' ι X he₀ (by omega)]
      have := hI.pre hN hL (hX.fwd_ok ⟨lo + j, h⟩) a
      rw [hX.fwd_tgt, hX.fwd_src] at this
      exact this.symm
    · rw [show 2 * j + 2 = 2 * (j + 1) by omega] at he₁
      rw [ilvW_reg' ι X he₁ (by omega)]
      have := hI.pre hN hL (hX.bwd_ok ⟨lo + j, h⟩) a
      rw [hX.bwd_tgt, hX.bwd_src] at this
      exact this.symm

theorem down_fullE (hL : Lawful L) {X : Zigzag L} (hX : X.OK) {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ X.len)
    (c p : List Height) (hp : inImg p (fullE ι X lo hi)) (hle : leZ P X c p) :
    inImg c (fullE ι X lo hi) := by
  match c, p, hle with
  | .regular i :: c₀, .regular k :: p₀, hle =>
    obtain ⟨rfl, hk, hcp⟩ := hle
    obtain ⟨hl, hh, hk', hp₀⟩ := (inImg_fullE_reg h1 h2 _ _).1 hp
    exact (inImg_fullE_reg h1 h2 _ _).2 ⟨hl, hh, hk,
      hI.down _ (hX.reg_ok _) c₀ p₀ hp₀ hcp⟩
  | .singular i :: c₀, .singular k :: p₀, hle =>
    obtain ⟨rfl, hk, hcp⟩ := hle
    obtain ⟨hl, hh, hk', hp₀⟩ := (inImg_fullE_sing h1 h2 _ _).1 hp
    exact (inImg_fullE_sing h1 h2 _ _).2 ⟨hl, hh, hk,
      hI.down _ (hX.sing_ok _) c₀ p₀ hp₀ hcp⟩
  | .regular i :: c₀, .singular k :: p₀, hle =>
    obtain ⟨hk, hrel⟩ := hle
    obtain ⟨hl, hh, hk', hp₀⟩ := (inImg_fullE_sing h1 h2 _ _).1 hp
    rcases hrel with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · have := (hI.pre hN hL (hX.fwd_ok ⟨i, hk⟩) c₀).1 ⟨p₀, by rw [hX.fwd_tgt]; exact hp₀, hr⟩
      rw [hX.fwd_src] at this
      exact (inImg_fullE_reg h1 h2 _ _).2 ⟨hl, by omega, by omega, this⟩
    · have := (hI.pre hN hL (hX.bwd_ok ⟨k, hk⟩) c₀).1 ⟨p₀, by rw [hX.bwd_tgt]; exact hp₀, hr⟩
      rw [hX.bwd_src] at this
      exact (inImg_fullE_reg h1 h2 _ _).2 ⟨by omega, by omega, by omega, this⟩
  | [], _, hle => exact absurd hle (by cases p <;> simp [leZ])
  | .singular _ :: _, .regular _ :: _, hle => exact hle.elim
  | _ :: _, [], hle => exact absurd hle (by simp [leZ])

/-- **Restriction to a full window**: the window of slices and legs. -/
theorem restrict_fullE_eq (hL : Lawful L) {X Y : Zigzag L} (hX : X.OK) {lo hi : Nat}
    (h1 : lo ≤ hi) (h2 : hi ≤ X.len) (hl : Y.len = hi - lo)
    (hr : ∀ i (h : i < Y.len + 1) (hx : lo + i < X.len + 1), X.reg ⟨lo + i, hx⟩ = Y.reg ⟨i, h⟩)
    (hs : ∀ j (h : j < Y.len) (hx : lo + j < X.len), X.sing ⟨lo + j, hx⟩ = Y.sing ⟨j, h⟩ ∧
      X.fwd ⟨lo + j, hx⟩ = Y.fwd ⟨j, h⟩ ∧ X.bwd ⟨lo + j, hx⟩ = Y.bwd ⟨j, h⟩) :
    restrictZ O X (fullE ι X lo hi) = some Y := by
  have hg := goodZ_fullE hN hI hL hX h1 h2
  obtain ⟨N, hN', -⟩ := goodZ_restrict hN hX hg
  obtain ⟨-, -, -, hNl, hR, hS⟩ := restrictZ_spec O hN'
  show restrictZ O X (.win lo hi (ilvW ι X lo hi)) = some Y
  rw [hN']
  congr 1
  refine zigzag_ext (by omega) (fun ⟨i, h⟩ => ?_) (fun ⟨j, h⟩ => ?_) (fun ⟨j, h⟩ => ?_)
    (fun ⟨j, h⟩ => ?_)
  · obtain ⟨hx, e, he, hre⟩ := hR i h
    rw [ilvW_reg' ι X he hx, hI.res _ (hX.reg_ok _), Option.some.injEq] at hre
    rw [← hre]; exact hr i (by omega) hx
  all_goals
    obtain ⟨hx, e, he, hre, ⟨e₀, hf⟩, ⟨e₁, hb⟩⟩ := hS j h
    rw [ilvW_sing' ι X he hx] at hre hf hb
    have := hs j (by omega) hx
  · rw [hI.res _ (hX.sing_ok _), Option.some.injEq] at hre
    rw [← hre]; exact this.1
  · have hpb := hI.pb _ (hX.fwd_ok ⟨lo + j, hx⟩)
    rw [hX.fwd_tgt, hf, Option.some.injEq, Prod.mk.injEq] at hpb
    rw [hpb.2]; exact this.2.1
  · have hpb := hI.pb _ (hX.bwd_ok ⟨lo + j, hx⟩)
    rw [hX.bwd_tgt, hb, Option.some.injEq, Prod.mk.injEq] at hpb
    rw [hpb.2]; exact this.2.2

variable (hP : PtBnd P) (hB : PbBnd O P)
include hP hB

/-- **Pullback of a full window**: the full window between the regular images, with the window
components of the map. -/
theorem pb_fullE_eq (hL : Lawful L) {f g₀ : ZMap L} (hf : f.OK) {lo hi lo' hi' : Nat}
    (h1 : lo ≤ hi) (h2 : hi ≤ f.cod.len) (hlo : ∀ h, (f.reg ⟨lo, h⟩).val = lo')
    (hhi : ∀ h, (f.reg ⟨hi, h⟩).val = hi')
    (hd : restrictZ O f.dom (fullE ι f.dom lo' hi') = some g₀.dom)
    (hc : restrictZ O f.cod (fullE ι f.cod lo hi) = some g₀.cod)
    (hreg : g₀.reg = regDual g₀.sing)
    (hs : ∀ j (hj : j < g₀.dom.len) (hp : lo' + j < f.dom.len),
      (f.sing ⟨lo' + j, hp⟩).val = lo + (g₀.sing ⟨j, hj⟩).val ∧
        f.singC ⟨lo' + j, hp⟩ = g₀.singC ⟨j, hj⟩)
    (hrc : ∀ k (hk : k < g₀.cod.len + 1) (hk' : lo + k < f.cod.len + 1),
      f.regC ⟨lo + k, hk'⟩ = g₀.regC ⟨k, hk⟩) :
    pullbackZ O f (fullE ι f.cod lo hi) = some (fullE ι f.dom lo' hi', g₀) := by
  have hg := goodZ_fullE hN hI hL hf.cod_ok h1 h2
  obtain ⟨⟨E', g⟩, hr, -, -⟩ := pullbackZ_spec hP hN hf hg
  obtain ⟨hlo', hhi', D, hE, hgE, -, hX', hY', hdN, hcN, hreg', -, hS, hR⟩ :=
    pullbackZ_sem hP hN hB.uniq hf hg hr
  simp only [hlo, hhi] at hE hdN hS hR
  subst hE
  have hDl : D.length = 2 * (hi' - lo') + 1 := hgE.2.2.1
  have hlh' : lo' ≤ hi' := hgE.1
  have hhiv : hi' < f.dom.len + 1 := hhi hhi' ▸ (f.reg ⟨hi, hhi'⟩).isLt
  -- the singular entries, and the singular components
  have hsing : ∀ j (hj : j < g.dom.len), ∃ hp : lo' + j < f.dom.len,
      D[2 * j + 1]? = some (ι (f.dom.sing ⟨lo' + j, hp⟩)) ∧
      g.singC ⟨j, hj⟩ = f.singC ⟨lo' + j, hp⟩ ∧
      (f.sing ⟨lo' + j, hp⟩).val = lo + (g.sing ⟨j, hj⟩).val := by
    intro j hj
    obtain ⟨hp, e₀, e₁, hsv, he₀, he₁, hpb⟩ := hS ⟨j, hj⟩
    refine ⟨hp, ?_⟩
    have hgs : (g.sing ⟨j, hj⟩).val < hi - lo := hcN ▸ (g.sing ⟨j, hj⟩).isLt
    rw [ilvW_sing' ι f.cod he₀ (by omega)] at hpb
    have e : f.cod.sing ⟨lo + (g.sing ⟨j, hj⟩).val, by omega⟩ =
        L.tgt (f.singC ⟨lo' + j, hp⟩) := by
      rw [hf.singC_tgt]; congr 1; exact Fin.ext hsv.symm
    rw [e, hI.pb _ (hf.singC_ok _), Option.some.injEq, Prod.mk.injEq, hf.singC_src] at hpb
    exact ⟨by rw [he₁, hpb.1], hpb.2.symm, hsv⟩
  -- the regular components
  have hregC : ∀ k (hk : k < g.cod.len + 1), ∃ hk' : lo + k < f.cod.len + 1,
      g.regC ⟨k, hk⟩ = f.regC ⟨lo + k, hk'⟩ ∧
      D[2 * (g.reg ⟨k, hk⟩).val]? = some (ι (f.dom.reg (f.reg ⟨lo + k, hk'⟩))) := by
    intro k hk
    obtain ⟨hk', e₀, e₁, -, he₀, he₁, hpb⟩ := hR ⟨k, hk⟩
    refine ⟨hk', ?_⟩
    rw [ilvW_reg' ι f.cod he₀ hk'] at hpb
    have e : f.cod.reg ⟨lo + k, hk'⟩ = L.tgt (f.regC ⟨lo + k, hk'⟩) := by rw [hf.regC_tgt]
    rw [e, hI.pb _ (hf.regC_ok _), Option.some.injEq, Prod.mk.injEq, hf.regC_src] at hpb
    exact ⟨hpb.2.symm, by rw [he₁, hpb.1]⟩
  have hD : D = ilvW ι f.dom lo' hi' := by
    apply List.ext_getElem? 
    intro y
    rcases Nat.lt_or_ge y (2 * (hi' - lo') + 1) with hy | hy
    · obtain ⟨i, rfl | rfl⟩ : ∃ i, y = 2 * i ∨ y = 2 * i + 1 := ⟨y / 2, by omega⟩
      · rcases Nat.lt_or_ge i (hi' - lo') with hi2 | hi2
        · -- a regular height followed by a singular one
          obtain ⟨hp, hDs, -, -⟩ := hsing i (by omega)
          obtain ⟨hxi, e, he, hgood⟩ : ∃ hxi : lo' + i < f.dom.len + 1, ∃ e,
              D[2 * i]? = some e ∧ P.good (f.dom.reg ⟨lo' + i, hxi⟩) e :=
            ⟨by omega, D[2 * i], List.getElem?_eq_getElem (by omega),
              hgE.2.2.2.1 i _ (List.getElem?_eq_getElem (by omega)) _⟩
          have him := (hgE.2.2.2.2 i _ hDs hp).2.1 e he
          rw [he, ilvW_reg ι f.dom (by omega) hxi]
          congr 1
          refine hB.uniq _ _ _ hgood (hI.good _ (hf.dom_ok.reg_ok _)) fun a => (him a).trans ?_
          have := hI.pre hN hL (hf.dom_ok.fwd_ok ⟨lo' + i, hp⟩) a
          rw [hf.dom_ok.fwd_tgt, hf.dom_ok.fwd_src] at this
          exact this
        · -- the last regular height
          have hi3 : i = hi' - lo' := by omega
          subst hi3
          obtain ⟨hk', -, hDr⟩ := hregC g.cod.len (by omega)
          have hl : g.reg ⟨g.cod.len, by omega⟩ = Fin.last _ := by
            rw [hreg']; exact regDual_last g.sing
          rw [hl] at hDr
          simp only [Fin.val_last, hdN] at hDr
          rw [hDr, ilvW_reg ι f.dom (le_refl _) (by omega)]
          congr 2
          congr 1
          apply Fin.ext
          have e1 : (⟨lo + g.cod.len, hk'⟩ : Fin (f.cod.len + 1)) = ⟨hi, hhi'⟩ :=
            Fin.ext (by simp only [hcN]; omega)
          rw [e1, hhi]
          dsimp only
          omega
      · obtain ⟨hp, hDs, -, -⟩ := hsing i (by omega)
        rw [hDs, ilvW_sing ι f.dom (by omega) hp]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [ilvW_length]; omega)]
  subst hD
  show pullbackZ O f (.win lo hi (ilvW ι f.cod lo hi)) = _
  rw [hr]
  have hdd : g.dom = g₀.dom := Option.some.inj (hX'.symm.trans hd)
  have hcc : g.cod = g₀.cod := Option.some.inj (hY'.symm.trans hc)
  congr 2
  refine zmap_ext_dual hdd hcc (fun j => ?_) (fun j => ?_) hreg' hreg (fun k => ?_)
  · obtain ⟨hp, -, -, hv⟩ := hsing j.val j.isLt
    have := (hs j.val (by rw [← hdd]; exact j.isLt) hp).1
    show (g.sing ⟨j.val, j.isLt⟩).val = (g₀.sing ⟨j.val, _⟩).val
    omega
  · obtain ⟨hp, -, hsc, -⟩ := hsing j.val j.isLt
    rw [hsc]
    exact (hs j.val (by rw [← hdd]; exact j.isLt) hp).2
  · obtain ⟨hk', hrk, -⟩ := hregC k.val k.isLt
    rw [hrk]
    exact hrc k.val (by rw [← hcc]; exact k.isLt) hk'

end Window

end Diagram.Typing
