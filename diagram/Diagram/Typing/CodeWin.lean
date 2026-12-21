module

public import Diagram.Typing.ConeNbhd3

/-!
# Diagram.Typing.CodeWin — windows of checked rewrites, at every level

A checked rewrite `cones : d → d'` cuts into windows of target heights. The target window
`[c, c+m]` comes from the source window `[segStart c, segStart (c+m)]`. Its cones,
`conesOf 0 ((segs.drop c).take m)`, form a checked rewrite from the source window to the
target window (`checkR_win`).

Ingredients, for any level operations: slices of a window are the window of the slices
(`slicesAux_win`), and segment forms move down to windows that contain them (`segsOK_down`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- The converse of `slicesAux_spec`. -/
theorem slicesAux_of_spec {r : D} {cs : List (Cospan R)} {sl : List D}
    (hl : sl.length = 2 * cs.length + 1) (hh : sl.getD 0 default = r)
    (hs : ∀ i (hi : i < cs.length),
      o.fwd cs[i].fwd (sl.getD (2 * i) default) = .ok (sl.getD (2 * i + 1) default) ∧
      o.bwd cs[i].bwd (sl.getD (2 * i + 1) default) = .ok (sl.getD (2 * (i + 1)) default)) :
    slicesAux o r cs = .ok sl := by
  induction cs generalizing r sl with
  | nil =>
    obtain ⟨x, rfl⟩ : ∃ x, sl = [x] := List.length_eq_one_iff.mp (by simpa using hl)
    simp only [List.getD_cons_zero] at hh
    subst hh
    rfl
  | cons c cs ih =>
    match sl, hl with
    | x :: y :: sl', hl =>
      simp only [List.getD_cons_zero] at hh
      subst hh
      obtain ⟨h1, h2⟩ := hs 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.mul_zero, List.getD_cons_zero, Nat.zero_add,
        List.getD_cons_succ] at h1 h2
      have ht : slicesAux o (sl'.getD 0 default) cs = .ok sl' := by
        refine ih (by simp at hl; omega) rfl fun i hi => ?_
        obtain ⟨a, b⟩ := hs (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
          List.getD_cons_succ, show 2 * (i + 1 + 1) = 2 * (i + 1) + 1 + 1 by omega] at a b
        refine ⟨?_, ?_⟩
        · simpa [show 2 * i + 1 + 1 = 2 * i + 2 by omega] using a
        · simpa [show 2 * (i + 1) + 1 + 1 = 2 * (i + 1) + 2 by omega,
            show 2 * i + 1 + 1 = 2 * i + 2 by omega, Nat.mul_add] using b
      rw [List.getD_eq_getElem?_getD] at ht
      simp [slicesAux, h1, h2, ht, bind, Except.bind, pure, Except.pure]
    | [], hl => simp at hl
    | [_], hl => simp at hl

/-- **Slices of a window of cospans** are the window of the slices. -/
theorem slicesAux_win {r : D} {cs : List (Cospan R)} {sl : List D}
    (h : slicesAux o r cs = .ok sl) {P W : Nat} (hPW : P + W ≤ cs.length) :
    slicesAux o (sl.getD (2 * P) default) ((cs.drop P).take W) =
      .ok ((sl.drop (2 * P)).take (2 * W + 1)) := by
  obtain ⟨hl, hs⟩ := slicesAux_spec h
  have gd : ∀ i, i < 2 * W + 1 →
      ((sl.drop (2 * P)).take (2 * W + 1)).getD i default = sl.getD (2 * P + i) default := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
      List.getElem?_drop]
  refine slicesAux_of_spec (by simp; omega) (by rw [gd 0 (by omega)]; rfl) fun i hi => ?_
  have hi' : i < W := by simp at hi; omega
  have hcs : ((cs.drop P).take W)[i] = cs[P + i]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [hcs, gd _ (by omega), gd _ (by omega), gd _ (by omega)]
  obtain ⟨a, b⟩ := hs (P + i) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show 2 * P + 2 * i = 2 * (P + i) by omega, show 2 * P + (2 * i + 1) = 2 * (P + i) + 1 by omega]
    exact a
  · rw [show 2 * P + (2 * i + 1) = 2 * (P + i) + 1 by omega,
      show 2 * P + 2 * (i + 1) = 2 * (P + i + 1) by omega]
    exact b

/-- **A segment form moves down to a window that contains it.** -/
theorem segsOK_down {sl sl' : List D} {cs cs' : List (Cospan R)} {P : Nat}
    (hag : ∀ i, i < sl'.length → sl'.getD i default = sl.getD (i + 2 * P) default)
    (hlen : sl'.length = 2 * cs'.length + 1)
    (hcs : ∀ i, i < cs'.length → cs'[i]? = cs[i + P]?) :
    ∀ {p : Nat} {ss : List (Seg R)} {out : List (Cospan R)}, SegsOK o sl cs (p + P) ss out →
      p + segsWidth ss ≤ cs'.length → SegsOK o sl' cs' p ss out := by
  intro p ss out h hw
  generalize hq : p + P = q at h
  induction h generalizing p with
  | nil => exact .nil _
  | keep q c ss out hc _ ih =>
    subst hq
    simp only [segsWidth, Seg.width] at hw
    refine .keep _ c ss out ?_ (ih (by omega) (by omega))
    rw [hcs _ (by omega), hc]
  | cone q b ss out e1 e2 e3 _ ih =>
    subst hq
    simp only [segsWidth, Seg.width] at hw
    refine .cone _ b ss out (by omega) ?_ ?_ (ih (by omega) (by omega))
    · refine Eq.trans ?_ e2
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
      by_cases hi : i < b.source.length
      · simp only [hi, ↓reduceIte]
        rw [hcs _ (by omega), show p + i + P = p + P + i by omega]
      · simp only [hi, ↓reduceIte]
    · obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp e3
      refine checkCone_iff.mpr ⟨hid, ts, ?_, ?_, h3, h4, chain_down hag ?_ (by show 2 * (p + b.source.length) < sl'.length; omega)⟩
      · show o.checkR _ (sl'.getD (2 * p) default) = _
        rw [hag _ (by omega), show 2 * p + 2 * P = 2 * (p + P) by omega]; exact h1
      · show o.checkR _ (sl'.getD (2 * (p + b.source.length)) default) = _
        rw [hag _ (by omega), show 2 * (p + b.source.length) + 2 * P =
          2 * (p + P + b.source.length) by omega]
        exact h2
      · exact h5

/-- **A target window of a checked rewrite**: its cones are a checked rewrite from the
corresponding source window. -/
theorem checkR_win {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') {sl : List D} {fs : List (Seg R)}
    (hsl : slicesAux o d.source d.cospans = .ok sl)
    (hfs : segsOf 0 d.cospans.length cones = some fs) (c m : Nat) :
    (succOps o).checkR (conesOf 0 ((fs.drop c).take m))
        ⟨sl.getD (2 * segStart fs c) default,
          (d.cospans.drop (segStart fs c)).take (segsWidth ((fs.drop c).take m))⟩ =
      .ok ⟨sl.getD (2 * segStart fs c) default, (d'.cospans.drop c).take m⟩ := by
  obtain ⟨sl₀, fs₀, hsl₀, hfs₀, hseg, -⟩ := checkR_segsOK h
  rw [hsl] at hsl₀
  obtain rfl := Except.ok.inj hsl₀
  rw [hfs] at hfs₀
  obtain rfl := Option.some.inj hfs₀
  have hw : segsWidth fs = d.cospans.length := by
    have := segsOf_width hfs
    rw [Nat.zero_add] at this
    exact this
  have hsplit : segsWidth fs = segStart fs c + segsWidth ((fs.drop c).take m) +
      segsWidth ((fs.drop c).drop m) := by
    rw [← List.take_append_drop c fs, segsWidth_append, ← List.take_append_drop m (fs.drop c),
      segsWidth_append]
    simp [segStart, List.take_append_drop]
    omega
  obtain ⟨-, h2⟩ := hseg.split c
  obtain ⟨h3, -⟩ := h2.split m
  simp only [Nat.zero_add] at h3
  set P := segStart fs c
  set W := segsWidth ((fs.drop c).take m)
  have hPW : P + W ≤ d.cospans.length := by omega
  have hsw := slicesAux_win hsl hPW
  obtain ⟨hl, -⟩ := slicesAux_spec hsw
  have h4 : SegsOK o ((sl.drop (2 * P)).take (2 * W + 1)) ((d.cospans.drop P).take W) 0
      ((fs.drop c).take m) ((d'.cospans.drop c).take m) := by
    refine segsOK_down (P := P) (fun i hi => ?_) hl (fun i hi => ?_)
      (by rw [Nat.zero_add]; exact h3) (by simp; omega)
    · have hi' : i < 2 * W + 1 := by simp at hi; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi',
        List.getElem?_drop, Nat.add_comm]
    · have hi' : i < W := by simp at hi; omega
      rw [List.getElem?_take_of_lt hi', List.getElem?_drop, Nat.add_comm]
  obtain ⟨hsp, hck⟩ := segsOK_spliceFwd h4 0 le_rfl (by simp; omega)
  simp only [List.drop_zero, Nat.sub_self, List.take_zero, List.nil_append] at hsp
  exact checkR_of_parts hsw hsp (checkCones_of_mem hck)

/-- Windows of checked codes are checked. -/
theorem checkD_win (hf : FwdSound o) {d : DiagN D R} (hd : (succOps o).checkD d = .ok ())
    {sl : List D} (hsl : slicesAux o d.source d.cospans = .ok sl) {P W : Nat}
    (hPW : P + W ≤ d.cospans.length) :
    (succOps o).checkD ⟨sl.getD (2 * P) default, (d.cospans.drop P).take W⟩ = .ok () := by
  obtain ⟨sl', hsl', hok⟩ := checkD_slices hf hd
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hw := slicesAux_win hsl hPW
  have gd : ∀ i, i < 2 * W + 1 →
      ((sl.drop (2 * P)).take (2 * W + 1)).getD i default = sl.getD (2 * P + i) default := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
      List.getElem?_drop]
  have hcs : ∀ i (hi : i < ((d.cospans.drop P).take W).length),
      ((d.cospans.drop P).take W)[i] = d.cospans[P + i]'(by simp at hi; omega) := by
    intro i hi; simp [List.getElem_take, List.getElem_drop]
  have hlen : ((d.cospans.drop P).take W).length = W := by simp; omega
  have hok' : SliceOK o ((sl.drop (2 * P)).take (2 * W + 1)) ((d.cospans.drop P).take W) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hlen] at hi
      rw [gd _ (by omega), show 2 * P + 2 * i = 2 * (P + i) by omega]
      exact hok.reg_ok _ (by omega)
    · rw [hcs, gd _ (by omega), gd _ (by omega), show 2 * P + 2 * i = 2 * (P + i) by omega,
        show 2 * P + (2 * i + 1) = 2 * (P + i) + 1 by omega]
      exact hok.fwd_ok _ _
    · rw [hcs, gd _ (by omega), gd _ (by omega), show 2 * P + 2 * (i + 1) = 2 * (P + i + 1) by omega,
        show 2 * P + (2 * i + 1) = 2 * (P + i) + 1 by omega]
      exact hok.bwd_ok _ _
  obtain ⟨h1, h2⟩ := (walk_ok_iff hf 0 _ _).mpr ⟨_, hw, hok'⟩
  change (do o.checkD (sl.getD (2 * P) default); walkCheck o 0 (sl.getD (2 * P) default) ((d.cospans.drop P).take W)) = Except.ok ()
  rw [h1]
  exact h2

/-- The window `[lo, lo + n]` of a zigzag over any level. -/
def zwin {L : Level} (X : Zigzag L) (lo n : Nat) (h : lo + n ≤ X.len) : Zigzag L where
  len := n
  reg i := X.reg ⟨lo + i.val, by omega⟩
  sing j := X.sing ⟨lo + j.val, by omega⟩
  fwd j := X.fwd ⟨lo + j.val, by omega⟩
  bwd j := X.bwd ⟨lo + j.val, by omega⟩

theorem winZ_eq_zwin {sig : Signature} (X : Zigzag (labLevel sig)) (lo n : Nat)
    (h : lo + n ≤ X.len) : winZ X lo n h = zwin X lo n h := rfl

/-- **Windows of codes decode to windows.** -/
theorem decZ_win {L : Level} {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}
    {d : DiagN D R} {X : Zigzag L} (hX : decZ o L dO dM d = some X) {sl : List D}
    (hsl : slicesAux o d.source d.cospans = .ok sl) {P W : Nat} (hPW : P + W ≤ X.len) :
    decZ o L dO dM ⟨sl.getD (2 * P) default, (d.cospans.drop P).take W⟩ = some (zwin X P W hPW) := by
  obtain ⟨sl', hsl', hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some hX
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have gd : ∀ i, i < 2 * W + 1 →
      ((sl.drop (2 * P)).take (2 * W + 1)).getD i default = sl.getD (2 * P + i) default := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
      List.getElem?_drop]
  have hcs : ∀ i (hi : i < ((d.cospans.drop P).take W).length),
      ((d.cospans.drop P).take W)[i] = d.cospans[P + i]'(by simp at hi; omega) := by
    intro i hi; simp [List.getElem_take, List.getElem_drop]
  refine decZ_eq o (slicesAux_win hsl (by omega)) _ (by simp [zwin]; omega)
    (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have hi : i.val < W + 1 := i.isLt
    rw [gd _ (by omega), show 2 * P + 2 * i.val = 2 * (P + i.val) by omega]
    exact hreg ⟨P + i.val, by omega⟩
  · have hj : j.val < W := j.isLt
    rw [gd _ (by omega), show 2 * P + (2 * j.val + 1) = 2 * (P + j.val) + 1 by omega]
    exact hsing ⟨P + j.val, by omega⟩
  · have hj : j.val < W := j.isLt
    rw [hcs, gd _ (by omega), show 2 * P + 2 * j.val = 2 * (P + j.val) by omega]
    exact hfwd ⟨P + j.val, by omega⟩
  · have hj : j.val < W := j.isLt
    rw [hcs, gd _ (by omega), show 2 * P + 2 * (j.val + 1) = 2 * (P + j.val + 1) by omega]
    exact hbwd ⟨P + j.val, by omega⟩

end Diagram.Typing
