module

public import Diagram.Internal.Eval.Resolve3Main
public import Diagram.Internal.Eval.ResolveTyped
public import Diagram.Internal.Eval.Unit4

/-!
# Diagram.Internal.Eval.Window — the windows of the 3-cells of a merge cone, from the checker

`MergeG.Window` (`Eval.MergeCells`) asks that each 3-cell's block of the word below a forward
merge cone be the source word of its generator, starting at its start point. It comes from the
checker, with one decidable check on the presentation.

* `splice_height`, `slices_heights`: **the regular 1-slices of a 2-diagram whose cospans are the
  codes of heights** are the words after the heights below them (`seqApply` of `flat`). Splicing
  the forward cones of the code of a height in and the backward cones out applies its events
  right to left (`AtomBdry`, `AtomCone`). Only the slices are used, not their typing.
* `Apex3` (decided by `apex3B`): the forward cone of the atomic cone of each 3-generator has, in
  the forward leg of its target, exactly one cone, the apex, at offset `0`, with the source word
  of the generator as its source and a target starting at its start point.
* `MergeG.window_of_checkCone`: the target of a forward merge cone is the pieces' targets side
  by side, so the apex of each 3-cell is a cone at its offset (`splice_same`). The checker splices
  it into the slice below the cone (`spliceFwd_mem`: its source is the block there) and checks
  its point against the point of the slice there, which is where the prefix of the typed word
  ends (`wEnd_slice`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core

variable {P : CheckedPres}

/-! ## Splicing one cone -/

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_cons_ok {pos : Nat} {c : Cone R} {cones : List (Cone R)} {cs v : List (Cospan R)}
    (h : spliceFwd o pos (c :: cones) cs = .ok v) :
    pos ≤ c.index ∧ c.index - pos + c.body.source.length ≤ cs.length ∧
      (cs.drop (c.index - pos)).take c.body.source.length = c.body.source ∧
      ∃ tl, spliceFwd o (c.index + c.body.source.length) cones
          ((cs.drop (c.index - pos)).drop c.body.source.length) = .ok tl ∧
        v = cs.take (c.index - pos) ++ c.body.target :: tl := by
  simp only [spliceFwd] at h
  by_cases h1 : c.index < pos
  · simp [h1, raise] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : cs.length < c.index - pos + c.body.source.length
  · simp [h2, raise] at h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
  · simp [h3, raise] at h
  simp only [h3, ↓reduceIte] at h
  obtain ⟨tl, htl, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨by omega, by omega, not_not.mp h3, tl, htl, h.symm⟩

theorem spliceBwd_cons_of {pos : Nat} {c : Cone R} {cones : List (Cone R)} {cs rest tl : List (Cospan R)}
    (hp : pos ≤ c.index) (hd : cs.drop (c.index - pos) = c.body.target :: rest)
    (ht : spliceBwd o (c.index + c.body.source.length) cones rest = .ok tl) :
    spliceBwd o pos (c :: cones) cs = .ok (cs.take (c.index - pos) ++ c.body.source ++ tl) := by
  have hl : c.index - pos + 1 ≤ cs.length := by
    have := congrArg List.length hd
    simp at this; omega
  have hn : ¬ (cs.length < c.index - pos + 1 ∨ c.body.target ≠ c.body.target) := by
    simp only [ne_eq, not_true_eq_false, or_false, not_lt]; omega
  simp only [spliceBwd, show ¬ c.index < pos by omega, ↓reduceIte, hd, hn]
  simp [ht, bind, Except.bind, pure, Except.pure]

end Splice

/-! ## The slices of a height -/

theorem heightAux_cons' (hA : AtomBdry P) {S T : Nat} {e : Event} {es : List Event}
    {F B : List (Cone Rew0)} (h : heightAux P S T (e :: es) = some (F, B)) :
    ∃ (c : Cospan (Rew 1)) (s t : Diag 1) (k kb : Cone Rew0) (F' B' : List (Cone Rew0)),
      atom2 P e.2 = some c ∧ bd2 P .cell e.2 = some (s, t) ∧
      (show List (Cone Rew0) from c.fwd) = [k] ∧ (show List (Cone Rew0) from c.bwd) = [kb] ∧
      (show Word from k.body.source) = s.cospans ∧ (show Word from kb.body.source) = t.cospans ∧
      F = { k with index := e.1 } :: F' ∧ B = { kb with index := e.1 + T - S } :: B' ∧
      heightAux P (S + s.cospans.length) (T + t.cospans.length) es = some (F', B') := by
  simp only [heightAux] at h
  rcases ha : atom2 P e.2 with _ | c
  · simp [ha] at h
  rcases hb : bd2 P .cell e.2 with _ | ⟨s, t⟩
  · simp [ha, hb] at h
  simp only [ha, hb] at h
  obtain ⟨⟨F', B'⟩, h', hFB⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hFB
  obtain ⟨rfl, rfl⟩ := hFB
  obtain ⟨s', t', k, kb, hst, hf, hbw, hk, hkb, hs, ht⟩ := hA _ _ ha
  rw [hb] at hst
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
  refine ⟨c, s, t, k, kb, F', B', rfl, rfl, hf, hbw, hs, ht, ?_, ?_, h'⟩
  · rcases c with ⟨cf', cb'⟩
    change List (Cone Rew0) at cf' cb'
    simp only at hf
    subst hf
    erw [shift_single' k hk]; rfl
  · rcases c with ⟨cf', cb'⟩
    change List (Cone Rew0) at cf' cb'
    simp only at hbw
    subst hbw
    erw [shift_single' kb hkb]; rfl

/-- `spliceFwd_cons_ok` on words. -/
theorem spliceFwd0_cons_ok {pos : Nat} {c : Cone Rew0} {cones : List (Cone Rew0)} {cs v : Word}
    (h : spliceFwd (ops0 P.sig) pos (c :: cones) cs = .ok v) :
    pos ≤ c.index ∧ c.index - pos + (show Word from c.body.source).length ≤ cs.length ∧
      (cs.drop (c.index - pos)).take (show Word from c.body.source).length =
        (show Word from c.body.source) ∧
      ∃ tl : Word, spliceFwd (ops0 P.sig) (c.index + (show Word from c.body.source).length) cones
          ((cs.drop (c.index - pos)).drop (show Word from c.body.source).length) = .ok tl ∧
        v = cs.take (c.index - pos) ++ (show Cospan (Rew 0) from c.body.target) :: tl :=
  spliceFwd_cons_ok _ h

/-- `spliceBwd_cons_of` on words. -/
theorem spliceBwd0_cons_of {pos : Nat} {c : Cone Rew0} {cones : List (Cone Rew0)} {cs rest tl : Word}
    (hp : pos ≤ c.index) (hd : cs.drop (c.index - pos) = (show Cospan (Rew 0) from c.body.target) :: rest)
    (ht : spliceBwd (ops0 P.sig) (c.index + (show Word from c.body.source).length) cones rest = .ok tl) :
    spliceBwd (ops0 P.sig) pos (c :: cones) cs =
      .ok (show Word from cs.take (c.index - pos) ++ (show Word from c.body.source) ++ tl) :=
  spliceBwd_cons_of _ hp hd ht

/-- **The slices of the code of a height.** Splicing the forward cones of the code of a height
into a word and the backward cones out of the result applies the events right to left. -/
theorem splice_height (hA : AtomBdry P) (hC : AtomCone P) : ∀ {es : List Event} {S T pos posb : Nat}
    {F B : List (Cone Rew0)} {U x v : Word},
    heightAux P S T es = some (F, B) → S ≤ pos → T ≤ posb → posb + S = pos + T → U.length = pos →
    spliceFwd (ops0 P.sig) pos F x = .ok v →
    ∃ y : Word, spliceBwd (ops0 P.sig) posb B v = .ok y ∧ seqApply P (U ++ x) es.reverse = U ++ y
  | [], S, T, pos, posb, F, B, U, x, v, h, _, _, _, _, hf => by
    obtain ⟨rfl, rfl⟩ := heightAux_nil h
    simp only [spliceFwd] at hf
    obtain rfl := Except.ok.inj hf
    exact ⟨x, rfl, rfl⟩
  | e :: es, S, T, pos, posb, F, B, U, x, v, h, hS, hT, hST, hU, hf => by
    obtain ⟨c, s, t, k, kb, F', B', ha, hst, hk, hkb, hks, hkbs, rfl, rfl, h'⟩ := heightAux_cons' hA h
    obtain ⟨hp, hlen, hsrc, tl, htl, rfl⟩ := spliceFwd0_cons_ok hf
    obtain ⟨htg, -⟩ := hC _ _ s t ha hst k (by rw [hk]; exact List.mem_singleton_self _) kb
      (by rw [hkb]; exact List.mem_singleton_self _)
    simp only at hp hlen hsrc htl hks hkbs ⊢
    rw [hks] at hlen hsrc htl
    set g := e.1 - pos
    set x' := (x.drop g).drop s.cospans.length
    have hx : x = x.take g ++ s.cospans ++ x' := by
      conv_lhs => rw [← List.take_append_drop g x, ← List.take_append_drop s.cospans.length (x.drop g)]
      rw [hsrc, List.append_assoc]
    obtain ⟨y', hy', happ⟩ := splice_height hA hC (U := U ++ x.take g ++ s.cospans)
      (pos := e.1 + s.cospans.length) (posb := e.1 + T - S + t.cospans.length) h'
      (by omega) (by omega) (by omega) (by simp [hU]; omega) htl
    have hg : g = e.1 + T - S - posb := by omega
    have htk : (x.take g).length = g := by simp; omega
    have hdrop : (x.take g ++ (show Cospan (Rew 0) from k.body.target) :: tl).drop
        (e.1 + T - S - posb) = (show Cospan (Rew 0) from kb.body.target) :: tl := by
      rw [← hg, List.drop_left' htk]
      simp only [htg]
    have hB := spliceBwd0_cons_of (pos := posb) (c := { kb with index := e.1 + T - S })
        (cones := B') (rest := tl) (tl := y') (by simp; omega) hdrop (by
          simp only; rw [hkbs]; exact hy')
    refine ⟨x.take g ++ t.cospans ++ y', ?_, ?_⟩
    · rw [hB, ← hg, List.take_left' htk]
      simp only
      rw [hkbs]
    · have happ' : seqApply P (U ++ x.take g ++ s.cospans ++ x') es.reverse =
          U ++ x.take g ++ s.cospans ++ y' := happ
      rw [List.reverse_cons, seqApply_append]
      conv_lhs => rw [hx]
      rw [show U ++ (x.take g ++ s.cospans ++ x') = U ++ x.take g ++ s.cospans ++ x' by
        simp only [List.append_assoc], happ']
      have hl : (U ++ x.take g).length = e.1 := by simp [hU]; omega
      show evApply P _ e = _
      have := evApply_split P (u := U ++ x.take g) (v := y') hst
      rw [hl] at this
      rw [this]
      simp only [List.append_assoc]

/-- **The regular 1-slices of a 2-diagram whose cospans are the codes of heights** are the words
after the heights below them, each applied right to left. -/
theorem slices_heights (hA : AtomBdry P) (hC : AtomCone P) : ∀ {hs : List (List Event)}
    {r : Diag 1} {cs : List (Cospan (Rew 1))} {sl : List (Diag 1)},
    slicesAux (ops P.sig 1) r cs = .ok sl → heightsCode P hs = some cs →
    ∀ (i : Nat) (W : Diag 1), sl[2 * i]? = some W →
      W.cospans = seqApply P r.cospans (flat (hs.take i))
  | [], r, cs, sl, h, hc, i, W, hW => by
    simp only [heightsCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    simp only [slicesAux, Except.ok.injEq] at h
    subst h
    rcases i with _ | i
    · simp at hW; subst hW; rfl
    · simp at hW
  | es :: hs, r, cs, sl, h, hc, i, W, hW => by
    obtain ⟨c, cs', hc1, hc2, rfl⟩ := heightsCode_cons hc
    simp only [slicesAux] at h
    obtain ⟨s, hs₁, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases i with _ | i
    · simp at hW; subst hW; rfl
    · have hW' : tl[2 * i]? = some W := by
        rw [show 2 * (i + 1) = 2 * i + 2 by omega] at hW; simpa using hW
      rw [slices_heights hA hC htl hc2 i W hW', List.take_succ_cons, flat_cons, seqApply_append]
      congr 1
      obtain ⟨⟨F, B⟩, hFB, rfl⟩ := Option.map_eq_some_iff.mp hc1
      have hf : spliceFwd (ops0 P.sig) 0 F r.cospans = .ok s.cospans :=
        (succ_fwd_source (o := ops P.sig 0) hs₁).1
      have hb : spliceBwd (ops0 P.sig) 0 B s.cospans = .ok r'.cospans :=
        (succ_bwd_source (o := ops P.sig 0) hr').1
      obtain ⟨y, hy, happ⟩ := splice_height hA hC (U := []) (pos := 0) (posb := 0) hFB
        le_rfl le_rfl rfl rfl hf
      rw [hb] at hy
      obtain rfl := Except.ok.inj hy
      exact happ.symm

/-! ## Cones in a splice -/

section Splice

variable {D R : Type} (o : LevelOps D R)

/-- Every cone of a successful splice has its source at its index. -/
theorem spliceFwd_mem : ∀ (cones : List (Cone R)) (pos : Nat) (cs out : List (Cospan R)),
    spliceFwd o pos cones cs = .ok out → ∀ c ∈ cones,
      pos ≤ c.index ∧ c.index - pos + c.body.source.length ≤ cs.length ∧
        (cs.drop (c.index - pos)).take c.body.source.length = c.body.source
  | [], _, _, _, _, c, hc => absurd hc (by simp)
  | c :: cones, pos, cs, out, h, c', hc' => by
    obtain ⟨hp, hlen, hsrc, tl, htl, -⟩ := spliceFwd_cons_ok o h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨hp, hlen, hsrc⟩
    · obtain ⟨hp', hlen', hsrc'⟩ := spliceFwd_mem cones _ _ _ htl c' hc'
      simp only [List.drop_drop, List.length_drop] at hlen' hsrc'
      refine ⟨by omega, by omega, ?_⟩
      rw [← hsrc']
      congr 2
      omega

end Splice

/-- Local cones side by side, each with the same length in its slice as in `W₀`: each is shifted
by its offset. -/
theorem splice_same : ∀ (S : Nat) (es : List (Nat × Nat × Nat × Rew 1)),
    (∀ e ∈ es, e.2.1 = e.2.2.1) →
    (show List (Cone Rew0) from splice S S es) =
      es.flatMap (fun e => (show List (Cone Rew0) from Rew.shift 1 [e.1] e.2.2.2))
  | _, [], _ => rfl
  | S, (o, s, l, r) :: es, h => by
    have hl : s = l := h _ List.mem_cons_self
    subst hl
    have ih := splice_same (S + s) es fun e he => h e (List.mem_cons_of_mem _ he)
    show (show List (Cone Rew0) from Rew.shift 1 [o + S - S] r) ++
        (show List (Cone Rew0) from splice (S + s) (S + s) es) =
      (show List (Cone Rew0) from Rew.shift 1 [o] r) ++
        es.flatMap (fun e => (show List (Cone Rew0) from Rew.shift 1 [e.1] e.2.2.2))
    rw [Nat.add_sub_cancel, ih]

/-! ## The apex check -/

variable (P) in
/-- **The apex check.** The forward cone of the atomic cone of every 3-generator has one cone in
the forward leg of its target: the apex, at offset `0`, whose source is the source word of the
generator and whose target starts at its start point. -/
def Apex3 : Prop :=
  ∀ g A d kA, atom3 P g = some A → bd3Ev? P g = some d →
    (show List (Cone (Rew 1)) from A.fwd) = [kA] →
    ∃ x pt g' l, (show List (Cone Rew0) from kA.body.target.fwd) = [x] ∧ x.index = 0 ∧
      (show Word from x.body.source) = d.w ∧ x.body.target.fwd = .step pt g' l ∧ pt.gen.id = d.a

variable (P) in
/-- The apex check on one atomic cone. -/
def apex1 (kA : Cone (Rew 1)) (d : Bd3 P) : Bool :=
  match (show List (Cone Rew0) from kA.body.target.fwd) with
  | [x] => decide (x.index = 0) && decide ((show Word from x.body.source) = d.w) &&
      match x.body.target.fwd with
      | .step pt _ _ => decide (pt.gen.id = d.a)
      | .id => false
  | _ => false

variable (P) in
/-- Decide `Apex3` (atomic cones beyond the list are absent). -/
def apex3B : Bool :=
  (List.range P.cones.length).all fun g =>
    match atom3 P g, bd3Ev? P g with
    | some A, some d =>
      match (show List (Cone (Rew 1)) from A.fwd) with
      | [kA] => apex1 P kA d
      | _ => true
    | _, _ => true

theorem apex3_of_apex3B (h : apex3B P = true) : Apex3 P := by
  intro g A d kA hA hd hk
  by_cases hg : g < P.cones.length
  · have := List.all_eq_true.mp h g (List.mem_range.mpr hg)
    simp only [hA, hd, hk] at this
    unfold apex1 at this
    split at this
    · rename_i x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      split at h3
      · rename_i pt g' l hpt
        exact ⟨x, pt, g', l, hx, h1, h2, hpt, by simpa using h3⟩
      · cases h3
    · cases this
  · rw [atom3_none P (Nat.le_of_not_lt hg)] at hA
    cases hA

/-! ## The window -/

theorem letters_of_wEnd {a b : Nat} : {w : Word} → wEnd P a w = some b →
    ∀ c ∈ w, ∃ a L, letter? P a c = some L
  | [], _, c, hc => absurd hc (by simp)
  | c :: w, h, c', hc' => by
    simp only [wEnd] at h
    rcases hl : letter? P a c with _ | L
    · rw [hl] at h; cases h
    · rw [hl] at h
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨a, L, hl⟩
      · exact letters_of_wEnd h c' hc'

theorem MergeG.cone_target {m : MergeG} {k : Cone (Rew 1)} (hm : m.cone P = some k) :
    ∃ ps, m.pieces P = some ps ∧ k.index = m.j ∧ k.body.target = targetOf P ps := by
  unfold MergeG.cone at hm
  split at hm
  · rename_i ps hps
    obtain ⟨body, hb, rfl⟩ := Option.map_eq_some_iff.mp hm
    unfold MergeG.bodyOf at hb
    obtain ⟨src, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨ps, hps, rfl, rfl⟩
  · cases hm

/-- **The window of the 3-cells of a forward merge cone, from the checker.** For a cone of the
forward leg of a cospan out of the regular slice `R`, whose cospans are the codes of typed
heights, each 3-cell's block of the word below the cone is the source word of its generator,
starting at its start point. The checker matches the apex of the 3-cell in the target of the
cone with the letters and the point of that word (`checkCone`). -/
theorem MergeG.window_of_checkCone (hA : AtomBdry P) (hC : AtomCone P) (hX : Apex3 P)
    {R : Diag 2} {sl₁ : List (Diag 1)} (hsl : R.slices P.sig = .ok sl₁)
    {k : Cone (Rew 1)} (hk : checkCone (ops P.sig 1) sl₁ k = .ok ())
    {m : MergeG} (hm : m.cone P = some k) (hb : m.back = false)
    {hs : List (List Event)} (hcode : heightsCode P hs = some R.cospans) {b : Nat}
    (hok : seqOK P R.src.src.gen.id b R.src.cospans (flat hs)) :
    m.Window (P := P) R.src.src.gen.id (seqApply P R.src.cospans (flat (hs.take m.j))) := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  intro o g hts d hit hd3
  obtain ⟨ps, hps, hidx, htgt⟩ := MergeG.cone_target hm
  -- the piece of the 3-cell
  obtain ⟨p, hp, hpiece⟩ := mem_of_mapM hps _ hit
  rw [hb] at hpiece
  simp only [MItem.piece] at hpiece
  rcases hA3 : atom3 P g with _ | A
  · simp [hA3] at hpiece
  rw [hA3, hd3] at hpiece
  simp only at hpiece
  split at hpiece
  · rename_i kA hkA
    obtain rfl := Option.some.inj hpiece
    obtain ⟨x, pt, g', l, hx, hx0, hxs, hxt, hpt⟩ := hX g A d kA hA3 hd3 (by simpa using hkA)
    -- the slice below the cone
    obtain ⟨r₀, rₘ, ts, h0, -, hts, -⟩ := checkCone_target hk
    have hlt := lt_of_nthE h0
    have hr₀ : sl₁[2 * k.index]? = some r₀ := by
      rw [← nth?_eq_getElem?]; exact nthE_ok h0
    have hsl' : slicesAux (ops P.sig 1) R.src R.cospans = .ok sl₁ := hsl
    have hW := slices_heights hA hC hsl' hcode _ _ hr₀
    rw [hidx] at hW
    have hsrc₀ : r₀.src = R.src.src := by
      have := slices_source (o := ops P.sig 0) hsl' (2 * k.index) hlt
      have h0' := h0
      rw [nthE_of_lt hlt] at h0'
      obtain rfl := Except.ok.inj h0'
      exact this
    -- the word is typed
    have hWok : wEnd P R.src.src.gen.id (seqApply P R.src.cospans (flat (hs.take m.j))) = some b := by
      have e : flat hs = flat (hs.take m.j) ++ flat (hs.drop m.j) := by
        rw [← flat_append, List.take_append_drop]
      rw [e] at hok
      exact ((seqOK_append P).mp hok).2.src_end
    rw [← hW] at hWok ⊢
    -- the apex cone in the target
    have hmap : ∀ l : List (Cospan Rew0), l.map (fun c => (⟨c.fwd, c.bwd⟩ : Cospan Rew0)) = l := by
      intro l; induction l with
      | nil => rfl
      | cons c l ih => simp [ih]
    have hsh : ∃ c ∈ (show List (Cone Rew0) from Rew.shift 1 [o] kA.body.target.fwd),
        c.index = o ∧ (show Word from c.body.source) = d.w ∧ c.body.target.fwd = .step pt g' l := by
      simp only [Rew.shift, Rew.mk]
      simp only at hx
      rw [hx]
      refine ⟨_, List.mem_singleton_self _, ?_, ?_, ?_⟩
      · simp [hx0]
      · show List.map _ x.body.source = d.w
        erw [hmap]; exact hxs
      · exact hxt
    obtain ⟨c, hc1, hci, hcs, hct⟩ := hsh
    have hc : c ∈ (show List (Cone Rew0) from k.body.target.fwd) := by
      rw [htgt]
      show c ∈ (show List (Cone Rew0) from
        splice 0 0 (ps.map fun p => (p.off, p.S, p.S, p.body.target.fwd)))
      rw [splice_same 0 _ (by simp)]
      exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_, hp, rfl⟩, hc1⟩
    -- the checker on the slice below the cone
    obtain ⟨out, hsp⟩ : ∃ out, spliceFwd (ops0 P.sig) 0 (show List (Cone Rew0) from k.body.target.fwd)
        r₀.cospans = .ok out := checkR_splice (o := ops P.sig 0) (src := r₀.src) (cs := r₀.cospans) hts
    obtain ⟨-, hlen, hblk⟩ := spliceFwd_mem (ops0 P.sig) _ 0 _ _ hsp c hc
    obtain ⟨sl₀, hsl₀, hcs₀⟩ := checkR_cones (o := ops P.sig 0) hts
    obtain ⟨p₀, -, ts₀, hp₀, -, hts₀, -⟩ := checkCone_target (hcs₀ c hc)
    have hlt₀ := lt_of_nthE hp₀
    rw [nthE_of_lt hlt₀] at hp₀
    obtain rfl := Except.ok.inj hp₀
    have hpt₀ : pt = sl₀.getD (2 * c.index) default := by
      rw [hct] at hts₀
      rcases Diagram.Typing.checkR0_cases hts₀ with ⟨h1, -⟩ | ⟨l', h1, -⟩
      · cases h1
      · exact (Rew0.step.inj h1).1
    have hcs' : (show Word from c.body.source).length = d.w.length := by rw [hcs]
    have hblk' : (r₀.cospans.drop c.index).take d.w.length = d.w := by
      rw [← hcs', ← hcs]; exact hblk
    have hlen' : c.index - 0 + (show Word from c.body.source).length ≤ r₀.cospans.length := hlen
    simp only [Nat.sub_zero] at hlen'
    rw [hcs'] at hlen'
    rw [hci] at hblk' hpt₀ hlen'
    refine ⟨hlen', hblk', ?_⟩
    have hwe := wEnd_slice P hsl₀ (letters_of_wEnd hWok) o (by omega)
    rw [← hsrc₀]
    change wEnd P r₀.source.gen.id _ = _
    rw [hwe, ← hpt]
    exact congrArg (fun z : Cell0 => some z.gen.id) hpt₀.symm
  · cases hpiece
