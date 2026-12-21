module

public import Diagram.Typing.ColWin
public import Diagram.Typing.CompKeep

/-!
# Diagram.Typing.CompWin — the window of a composite of 1-rewrites (K2, MergeCover)

`compS X f g` merges `f`'s segments under `g`'s, one `g`-segment at a time. The composite's
segment at a target column `v` is the merge of the block of `f`'s segments under `gs[v]` alone
(`mergeSegs_col`), and that merge reads only the slices of the block's window
(`mergeSegs_unindex`). So the window of a composite at `v` is the composite of the windows
(`comp_win`).

* `mergeSegs_col`: one column of a merge.
* `segSing_go_unindex`, `blockSing_unindex`, `regsOf_unindex`, `mergeSegs_unindex`: the converse
  of `mergeSegs_reindex` for one column, when the slices agree on the column's window.
* `comp_nil_left`, `comp_nil_right`: the identity laws of composition at level 1.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

section Generic

variable {D R : Type} {o : LevelOps D R}

/-- The width of a merged segment is the width of its source block. -/
theorem mkSeg_width {cs : List (Cospan R)} {p w : Nat} (hw : p + w ≤ cs.length)
    (t : Cospan R) (reg sing : List R) :
    (mkSeg o ⟨(cs.drop p).take w, t, reg, sing⟩).width = w := by
  unfold mkSeg
  split
  · rename_i h
    simp only [isIdentityBody, isIdBody, Bool.and_eq_true, decide_eq_true_eq] at h
    have := congrArg List.length h.1
    simp only [List.length_take, List.length_drop, List.length_singleton] at this
    simp only [Seg.width]
    omega
  · simp only [Seg.width, List.length_take, List.length_drop]
    omega

theorem segStart_cons_succ (f : Seg R) (fs : List (Seg R)) (k : Nat) :
    segStart (f :: fs) (k + 1) = f.width + segStart fs k := by
  simp only [segStart, List.take_succ_cons, segsWidth]

/-- **One column of a merge.** The composite's segment at `v` is the merge of the block of `f`'s
segments under `gs[v]` alone, at the block's position; it is as wide as the block, and it starts
where the block starts. -/
theorem mergeSegs_col {sl : List D} {cs : List (Cospan R)} :
    ∀ (gs fs : List (Seg R)) (p : Nat) (ms : List (Seg R)),
      mergeSegs o sl cs p fs gs = .ok ms → p + segsWidth fs ≤ cs.length →
      ms.length = gs.length ∧ ∀ v (hv : v < gs.length), ∃ seg, ms[v]? = some seg ∧
        mergeSegs o sl cs (p + segStart fs (segStart gs v))
          ((fs.drop (segStart gs v)).take gs[v].width) [gs[v]] = .ok [seg] ∧
        seg.width = segsWidth ((fs.drop (segStart gs v)).take gs[v].width) ∧
        segStart ms v = segStart fs (segStart gs v)
  | [], fs, p, ms, h, _ => by
    match fs, h with
    | [], h =>
      simp only [mergeSegs, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, fun v hv => by simp at hv⟩
    | _ :: _, h => simp [mergeSegs, raise] at h
  | .keep :: gs, fs, p, ms, h, hw => by
    match fs, h with
    | [], h => simp [mergeSegs, raise] at h
    | f :: fs, h =>
      simp only [mergeSegs] at h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hl, ih⟩ := mergeSegs_col gs fs (p + f.width) rest hrest
        (by simp only [segsWidth] at hw; omega)
      refine ⟨by simp [hl], fun v hv => ?_⟩
      cases v with
      | zero =>
        refine ⟨f, rfl, ?_, ?_, rfl⟩
        · simp only [List.getElem_cons_zero, segStart, List.take_zero, Seg.width]
          simp [mergeSegs, segsWidth, bind, Except.bind, pure, Except.pure]
        · simp only [List.getElem_cons_zero, segStart, List.take_zero, Seg.width]
          simp [segsWidth, Seg.width]
      | succ v =>
        have hv' : v < gs.length := by simpa using hv
        obtain ⟨seg, h1, h2, h3, h4⟩ := ih v hv'
        have e1 : segStart (Seg.keep :: gs) (v + 1) = segStart gs v + 1 := by
          rw [segStart_cons_succ]; simp only [Seg.width]; omega
        refine ⟨seg, by simpa using h1, ?_, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, e1, List.drop_succ_cons]
          rw [show p + segStart (f :: fs) (segStart gs v + 1) =
            p + f.width + segStart fs (segStart gs v) by rw [segStart_cons_succ]; omega]
          exact h2
        · simp only [List.getElem_cons_succ, e1, List.drop_succ_cons]; exact h3
        · rw [segStart_cons_succ, h4, e1, segStart_cons_succ]
  | .cone b :: gs, fs, p, ms, h, hw => by
    obtain ⟨hlen, sing, reg, rest, hb, hreg, hr, rfl⟩ := mergeSegs_cone_iff.mp h
    have hw1 := segsWidth_take_drop fs b.source.length
    obtain ⟨hl, ih⟩ := mergeSegs_col gs _ _ rest hr (by omega)
    have hmk := mkSeg_width (o := o) (cs := cs) (p := p) (w := segsWidth (fs.take b.source.length))
      (by omega) b.target reg sing
    refine ⟨by simp [hl], fun v hv => ?_⟩
    cases v with
    | zero =>
      refine ⟨_, rfl, ?_, ?_, rfl⟩
      · simp only [List.getElem_cons_zero, segStart, List.take_zero, segsWidth, List.drop_zero,
          Nat.add_zero, Seg.width]
        refine mergeSegs_cone_iff.mpr ⟨by simp; omega, sing, reg, [], ?_, ?_, ?_, ?_⟩
        · rw [List.take_take, Nat.min_self]; exact hb
        · rw [List.take_take, Nat.min_self]; exact hreg
        · rw [List.take_take, Nat.min_self, List.drop_take_self]; simp [mergeSegs]
        · rw [List.take_take, Nat.min_self]
      · simp only [List.getElem_cons_zero, segStart, List.take_zero, segsWidth, List.drop_zero,
          Seg.width]
        exact hmk
    | succ v =>
      have hv' : v < gs.length := by simpa using hv
      obtain ⟨seg, h1, h2, h3, h4⟩ := ih v hv'
      have e1 : segStart (Seg.cone b :: gs) (v + 1) = b.source.length + segStart gs v := by
        rw [segStart_cons_succ]; rfl
      refine ⟨seg, by simpa using h1, ?_, ?_, ?_⟩
      · simp only [List.getElem_cons_succ, e1]
        rw [← List.drop_drop, segStart_add, ← Nat.add_assoc]
        exact h2
      · simp only [List.getElem_cons_succ, e1]
        rw [← List.drop_drop]; exact h3
      · rw [segStart_cons_succ, h4, e1, segStart_add, hmk]

/-- A merge keeps the total width. -/
theorem mergeSegs_width {sl : List D} {cs : List (Cospan R)} {gs fs : List (Seg R)} {p : Nat}
    {ms : List (Seg R)} (h : mergeSegs o sl cs p fs gs = .ok ms)
    (hw : p + segsWidth fs ≤ cs.length) (hgw : segsWidth gs = fs.length) :
    segsWidth ms = segsWidth fs := by
  obtain ⟨hl, hc⟩ := mergeSegs_col gs fs p ms h hw
  have key : ∀ v, v ≤ gs.length → segStart ms v = segStart fs (segStart gs v) := by
    intro v hv
    rcases Nat.lt_or_ge v gs.length with h' | h'
    · obtain ⟨_, -, -, -, e⟩ := hc v h'
      exact e
    · have : v = gs.length := by omega
      subst this
      cases gs with
      | nil =>
        have hms : ms = [] := List.length_eq_zero_iff.mp (by simpa using hl)
        subst hms
        rfl
      | cons g gs' =>
        obtain ⟨seg, h1, -, h3, e⟩ := hc gs'.length (by simp)
        have hs1 := segStart_succ ms gs'.length (by rw [hl]; simp)
        have hs2 := segStart_succ (g :: gs') gs'.length (by simp)
        obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp h1
        rw [e1] at hs1
        simp only [List.length_cons] at hs2 ⊢
        rw [hs1, e, h3, hs2, ← segStart_add]
  have := key gs.length le_rfl
  simp only [segStart] at this
  rw [List.take_of_length_le (le_of_eq hl), List.take_of_length_le le_rfl, hgw,
    List.take_of_length_le le_rfl] at this
  exact this

/-! ### Reading only the window's slices -/

variable {sl sl' : List D} {k W : Nat}

theorem nthE_unindex (hB : ∀ i, i ≤ 2 * W → nth? sl i = nth? sl' (2 * k + i)) {e i : Nat} {a : D}
    (hi : i ≤ 2 * W) (h : nthE e sl' (2 * k + i) = .ok a) : nthE e sl i = .ok a := by
  unfold nthE at h ⊢
  rw [hB i hi]
  rcases e' : nth? sl' (2 * k + i) with _ | b
  · rw [e'] at h; simp [raise] at h
  · rw [e'] at h; exact h

theorem segSing_go_unindex (hB : ∀ i, i ≤ 2 * W → nth? sl i = nth? sl' (2 * k + i)) {q : Nat}
    {gs : R} : ∀ (ss : List R) (u : Nat) (out : List R), q + u + ss.length ≤ W →
      segSing.go o sl' (k + q) gs u ss = .ok out → segSing.go o sl q gs u ss = .ok out
  | [], u, out, _, h => h
  | s :: ss, u, out, hw, h => by
    simp only [segSing.go] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [show 2 * (k + q + u) + 1 = 2 * k + (2 * (q + u) + 1) by omega] at hy
    have hy' := nthE_unindex hB (by simp at hw; omega) hy
    have := segSing_go_unindex hB ss (u + 1) rest (by simp at hw; omega) hrest
    simp only [segSing.go, hy', hx, this, bind, Except.bind, pure, Except.pure]

theorem blockSing_unindex (hB : ∀ i, i ≤ 2 * W → nth? sl i = nth? sl' (2 * k + i)) :
    ∀ (fs : List (Seg R)) (q : Nat) (gss out : List R),
      (∀ s ∈ fs, (s.sings o.idR).length = s.width) → q + segsWidth fs ≤ W →
      blockSing o sl' (k + q) fs gss = .ok out → blockSing o sl q fs gss = .ok out
  | [], q, gss, out, _, _, h => by
    match gss, h with
    | [], h => exact h
    | _ :: _, h => simp [blockSing, raise] at h
  | f :: fs, q, gss, out, hS, hw, h => by
    match gss, h with
    | [], h => simp [blockSing, raise] at h
    | g :: gss, h =>
      simp only [blockSing] at h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [segsWidth] at hw
      have ha' : segSing o sl q g f = .ok a := by
        cases f with
        | keep => exact ha
        | cone b =>
          have hs := hS _ (List.mem_cons_self ..)
          simp only [Seg.sings, Seg.width] at hs hw
          exact segSing_go_unindex hB b.sing 0 a (by omega) ha
      rw [Nat.add_assoc] at hrest
      have := blockSing_unindex hB fs (q + f.width) gss rest
        (fun s hs => hS s (List.mem_cons_of_mem _ hs)) (by omega) hrest
      simp only [blockSing, ha', this, bind, Except.bind, pure, Except.pure]

theorem regsOf_unindex (hB : ∀ i, i ≤ 2 * W → nth? sl i = nth? sl' (2 * k + i)) (p : Nat) :
    ∀ (j : Nat) (cs : List (Cospan R)) (ss out : List R), p + j + cs.length ≤ W →
      regsOf o sl' (k + p) j cs ss = .ok out → regsOf o sl p j cs ss = .ok out
  | j, c :: cs, s :: ss, out, hw, h => by
    simp only [List.length_cons] at hw
    by_cases hn : cs = [] ∧ ss = []
    · obtain ⟨rfl, rfl⟩ := hn
      simp only [regsOf] at h
      obtain ⟨y, hy, h⟩ := bind_ok.mp h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨y', hy', h⟩ := bind_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [show 2 * (k + p + j) = 2 * k + 2 * (p + j) by omega] at hy
      rw [show 2 * (k + p + j + 1) = 2 * k + 2 * (p + j + 1) by omega] at hy'
      have e1 := nthE_unindex hB (by omega) hy
      have e2 := nthE_unindex hB (by omega) hy'
      simp only [regsOf, e1, e2, ha, hb, bind, Except.bind, pure, Except.pure]
    have hn' : cs = [] → ss = [] → False := fun a b => hn ⟨a, b⟩
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn'] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [show 2 * (k + p + j) = 2 * k + 2 * (p + j) by omega] at hy
    have e1 := nthE_unindex hB (by omega) hy
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn']
    simp only [e1, ha, regsOf_unindex hB p (j + 1) cs ss rest (by omega) hrest, bind,
      Except.bind, pure, Except.pure]
  | j, [], _, out, _, h => by simp [regsOf, raise] at h
  | j, _ :: _, [], out, _, h => by simp [regsOf, raise] at h

/-- **One column of a merge reads only its window.** -/
theorem mergeSegs_unindex {cs : List (Cospan R)} {block : List (Seg R)} {g seg : Seg R}
    (hB : ∀ i, i ≤ 2 * segsWidth block → nth? sl i = nth? sl' (2 * k + i))
    (hS : ∀ s ∈ block, (s.sings o.idR).length = s.width)
    (h : mergeSegs o sl' cs k block [g] = .ok [seg]) :
    mergeSegs o sl ((cs.drop k).take (segsWidth block)) 0 block [g] = .ok [seg] := by
  cases g with
  | keep =>
    match block, h with
    | [], h => simp [mergeSegs, raise] at h
    | f :: fs, h =>
      simp only [mergeSegs] at h ⊢
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      match fs, hrest with
      | [], hrest =>
        simp only [mergeSegs, Except.ok.injEq] at hrest
        subst hrest
        simpa [mergeSegs, bind, Except.bind, pure, Except.pure] using h
      | _ :: _, hrest => simp [mergeSegs, raise] at hrest
  | cone b =>
    obtain ⟨hl, sing, reg, rest, hb, hreg, hr, hout⟩ := mergeSegs_cone_iff.mp h
    have hw1 := segsWidth_take_drop block b.source.length
    have hdrop : block.drop b.source.length = [] := by
      rcases hd : block.drop b.source.length with _ | ⟨x, xs⟩
      · rfl
      · rw [hd] at hr; simp [mergeSegs, raise] at hr
    rw [hdrop] at hr
    simp only [mergeSegs, Except.ok.injEq] at hr
    subst hr
    have hsrc : (((cs.drop k).take (segsWidth block)).drop 0).take
        (segsWidth (block.take b.source.length)) =
        (cs.drop k).take (segsWidth (block.take b.source.length)) := by
      rw [List.drop_zero, List.take_take]; congr 1; omega
    refine mergeSegs_cone_iff.mpr ⟨hl, sing, reg, [], ?_, ?_, ?_, ?_⟩
    · rw [← Nat.add_zero k] at hb
      exact blockSing_unindex (W := segsWidth block) hB _ 0 _ _
        (fun s hs => hS s (List.mem_of_mem_take hs)) (by omega) hb
    · rw [hsrc]
      split
      · rename_i h0; simpa [h0] using hreg
      · rename_i h0
        simp only [h0, ↓reduceIte] at hreg
        rw [← Nat.add_zero k] at hreg
        refine regsOf_unindex (W := segsWidth block) hB 0 0 _ _ _ ?_ hreg
        simp only [List.length_take]; omega
    · rw [hdrop]; simp [mergeSegs]
    · rw [hsrc]; exact hout

end Generic

variable {sig : Signature}

theorem nth?_win {α : Type} (sl : List α) (P W : Nat) :
    ∀ i, i ≤ 2 * W → nth? ((sl.drop (2 * P)).take (2 * W + 1)) i = nth? sl (2 * P + i) := by
  intro i hi
  rw [nth?_eq_getElem?, nth?_eq_getElem?, List.getElem?_take_of_lt (by omega), List.getElem?_drop]

section GenericWin

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- `comp_win` for any level. -/
theorem compS_win {X : DiagN D R} {sl : List D}
    (hsl : slicesAux o X.source X.cospans = .ok sl)
    {f g r : List (Cone R)} (hc : compS o X f g = .ok r)
    {fsf fsg fsr : List (Seg R)} (hfs : segsOf 0 X.cospans.length f = some fsf)
    (hgs : segsOf 0 fsf.length g = some fsg) (hrs : segsOf 0 X.cospans.length r = some fsr)
    (hS : ∀ s ∈ fsf, (s.sings o.idR).length = s.width)
    {v : Nat} (hv : v < fsg.length) :
    v < fsr.length ∧ segStart fsr v = segStart fsf (segStart fsg v) ∧
      winW fsr v 1 = winW fsf (segStart fsg v) (winW fsg v 1) ∧
      compS o ⟨sl.getD (2 * segStart fsf (segStart fsg v)) default,
          (X.cospans.drop (segStart fsf (segStart fsg v))).take
            (winW fsf (segStart fsg v) (winW fsg v 1))⟩
        (winC fsf (segStart fsg v) (winW fsg v 1)) (winC fsg v 1) = .ok (winC fsr v 1) := by
  obtain ⟨sl0, fs0, gs0, ms, hsl0, hfs0, hgs0, hm, rfl⟩ := compS_parts hc
  obtain rfl := Except.ok.inj (hsl.symm.trans hsl0)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs0)
  obtain rfl := Option.some.inj (hgs.symm.trans hgs0)
  have hwf : segsWidth fsf = X.cospans.length := by
    have := segsOf_width hfs; omega
  have hwg : segsWidth fsg = fsf.length := by
    have := segsOf_width hgs; omega
  obtain ⟨hl, hcol⟩ := mergeSegs_col fsg fsf 0 ms hm (by omega)
  have hwm : segsWidth ms = X.cospans.length := (mergeSegs_width hm (by omega) hwg).trans hwf
  have hms : fsr = ms := by
    have h0 : segsOf 0 (0 + segsWidth ms) (conesOf 0 ms) = some ms := segsOf_conesOf 0 ms
    rw [Nat.zero_add, hwm] at h0
    exact Option.some.inj (hrs.symm.trans h0)
  subst hms
  obtain ⟨seg, h1, h2, h3, h4⟩ := hcol v hv
  have hvr : v < fsr.length := by rw [hl]; exact hv
  have hgv : (fsg.drop v).take 1 = [fsg[v]] := by
    rw [List.drop_eq_getElem_cons hv]; rfl
  have hrv : (fsr.drop v).take 1 = [seg] := by
    obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.mp h1
    rw [List.drop_eq_getElem_cons hvr, e1]; rfl
  have hwv : winW fsg v 1 = fsg[v].width := by
    simp only [winW, hgv, segsWidth]; omega
  have hcw : segStart fsg v + fsg[v].width ≤ fsf.length := by
    have e1 := segStart_succ fsg v hv
    have e2 : segStart fsg (v + 1) ≤ segsWidth fsg := segsWidth_take_le fsg (v + 1)
    omega
  have hblen : ((fsf.drop (segStart fsg v)).take fsg[v].width).length = fsg[v].width := by
    simp only [List.length_take, List.length_drop]; omega
  have hPW : segStart fsf (segStart fsg v) +
      segsWidth ((fsf.drop (segStart fsg v)).take fsg[v].width) ≤ X.cospans.length := by
    have e1 : segStart fsf (segStart fsg v) + segsWidth (fsf.drop (segStart fsg v)) =
      segsWidth fsf := segsWidth_take_drop fsf (segStart fsg v)
    have e2 := segsWidth_take_le (fsf.drop (segStart fsg v)) fsg[v].width
    omega
  refine ⟨hvr, h4, ?_, ?_⟩
  · rw [hwv]
    simp only [winW, hrv, segsWidth, h3]
    omega
  · rw [hwv]
    have hwin := slicesAux_win hsl hPW
    unfold compS
    simp only [winW, winC]
    rw [hgv, hrv]
    have hlc : ((X.cospans.drop (segStart fsf (segStart fsg v))).take
        (segsWidth ((fsf.drop (segStart fsg v)).take fsg[v].width))).length =
        segsWidth ((fsf.drop (segStart fsg v)).take fsg[v].width) := by
      simp only [List.length_take, List.length_drop]; omega
    have e1 : segsOf 0 ((X.cospans.drop (segStart fsf (segStart fsg v))).take
        (segsWidth ((fsf.drop (segStart fsg v)).take fsg[v].width))).length
        (conesOf 0 ((fsf.drop (segStart fsg v)).take fsg[v].width)) =
        some ((fsf.drop (segStart fsg v)).take fsg[v].width) := by
      rw [hlc]; simpa using segsOf_conesOf 0 ((fsf.drop (segStart fsg v)).take fsg[v].width)
    have e2 : segsOf 0 ((fsf.drop (segStart fsg v)).take fsg[v].width).length
        (conesOf 0 [fsg[v]]) = some [fsg[v]] := by
      rw [hblen]; simpa [segsWidth] using segsOf_conesOf 0 [fsg[v]]
    have hm' := mergeSegs_unindex (k := segStart fsf (segStart fsg v))
      (hB := fun i hi => nth?_win sl (segStart fsf (segStart fsg v)) _ i hi)
      (fun s hs => hS s (List.mem_of_mem_drop (List.mem_of_mem_take hs))) (by simpa using h2)
    simp only [hwin, e1, e2, hm', bind, Except.bind, pure, Except.pure]

end GenericWin

set_option linter.unusedVariables false in
/-- **The window of a composite** at the target column `v` of `g` is the composite of the
windows: of `f` at the source block of `g`'s column, and of `g` at the column, out of the source
window of `f` there. -/
theorem comp_win {X Y Z : DiagN Cell0 Rew0} {sl : List (Diag 0)}
    (hX : Diag.check (n := 1) sig X = .ok ())
    (hsl : slicesAux (ops sig 0) X.source X.cospans = .ok sl)
    {f g r : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y)
    (hg : (ops sig 1).checkR g Y = .ok Z) (hc : (ops sig 1).comp X f g = .ok r)
    {fsf fsg fsr : List (Seg Rew0)} (hfs : segsOf 0 X.cospans.length f = some fsf)
    (hgs : segsOf 0 fsf.length g = some fsg) (hrs : segsOf 0 X.cospans.length r = some fsr)
    {v : Nat} (hv : v < fsg.length) :
    v < fsr.length ∧ segStart fsr v = segStart fsf (segStart fsg v) ∧
      winW fsr v 1 = winW fsf (segStart fsg v) (winW fsg v 1) ∧
      (ops sig 1).comp (winD X sl fsf (segStart fsg v) (winW fsg v 1))
        (winC fsf (segStart fsg v) (winW fsg v 1)) (winC fsg v 1) = .ok (winC fsr v 1) := by
  let _ := instInhabitedDiag 0
  obtain ⟨slf, fsf', hslf, hfsf', hseg, -⟩ := checkR_segsOK (o := ops sig 0) hf
  obtain rfl := Except.ok.inj (hsl.symm.trans hslf)
  obtain rfl := Option.some.inj (hfs.symm.trans hfsf')
  exact compS_win (o := ops sig 0) hsl hc hfs hgs hrs (segsOK_sings hseg) hv

/-- Composing with the identity on the left. -/
theorem comp_nil_left {X Z : DiagN Cell0 Rew0} (hX : Diag.check (n := 1) sig X = .ok ())
    {g : List (Cone Rew0)} (hg : (ops sig 1).checkR g X = .ok Z) :
    (ops sig 1).comp X [] g = .ok g :=
  (idOK_leftUnit_ops sig 1).2 X g Z hX hg

theorem mergeSegs_keeps_right {D R : Type} {o : LevelOps D R} {sl : List D}
    {cs : List (Cospan R)} : ∀ (fs : List (Seg R)) (p : Nat),
      mergeSegs o sl cs p fs (List.replicate fs.length .keep) = .ok fs
  | [], p => by simp [mergeSegs]
  | f :: fs, p => by
    simp only [List.length_cons, List.replicate_succ, mergeSegs, mergeSegs_keeps_right fs, bind,
      Except.bind, pure, Except.pure]

theorem compS_nil_right {D R : Type} {o : LevelOps D R} {X : DiagN D R} {sl : List D}
    (hsl : slicesAux o X.source X.cospans = .ok sl) {f : List (Cone R)} {fs : List (Seg R)}
    (hfs : segsOf 0 X.cospans.length f = some fs) : compS o X f [] = .ok f := by
  unfold compS
  have h0 : segsOf 0 fs.length ([] : List (Cone R)) =
      some (List.replicate fs.length .keep) := by simp [segsOf]
  simp only [hsl, hfs, h0, mergeSegs_keeps_right, bind, Except.bind, pure, Except.pure,
    conesOf_segsOf hfs]

set_option linter.unusedVariables false in
/-- Composing with the identity on the right. -/
theorem comp_nil_right {X Y : DiagN Cell0 Rew0} (hX : Diag.check (n := 1) sig X = .ok ())
    {f : List (Cone Rew0)} (hf : (ops sig 1).checkR f X = .ok Y) :
    (ops sig 1).comp X f [] = .ok f := by
  let _ := instInhabitedDiag 0
  obtain ⟨sl, fs, hsl, hfs, -, -⟩ := checkR_segsOK (o := ops sig 0) hf
  exact compS_nil_right (o := ops sig 0) hsl hfs

end Diagram.Typing
