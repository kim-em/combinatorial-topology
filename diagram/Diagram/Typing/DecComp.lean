module

public import Diagram.Typing.SoundMor

/-!
# Diagram.Typing.DecComp — decoding respects composition

* `mergeSegs_flat`: the singular witnesses of a merged composite, by position. Under a `keep`
  of `g` the witness is `f`'s; under a cone of `g` it is `g`'s witness (over a `keep` of `f`)
  or `f`'s witness composed with `g`'s (over a cone of `f`). Identity-body stripping does not
  change the witnesses.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Theory.Normalize.Relative

section Flat

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

theorem segStart_append (a b : List (Seg R)) (i : Nat) :
    segStart (a ++ b) (a.length + i) = segsWidth a + segStart b i := by
  simp only [segStart, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, segsWidth_append]

theorem segStart_take (fs : List (Seg R)) {i l : Nat} (h : i ≤ l) :
    segStart (fs.take l) i = segStart fs i := by
  simp only [segStart, List.take_take, Nat.min_eq_left h]

theorem blockSing_length {sl : List D} :
    ∀ (block : List (Seg R)) (q : Nat) (gsing sing : List R),
      (∀ s ∈ block, (s.sings o.idR).length = s.width) →
      blockSing o sl q block gsing = .ok sing → sing.length = segsWidth block
  | [], _, gsing, sing, _, h => by
    match gsing, h with
    | [], h => simp only [blockSing, Except.ok.injEq] at h; subst h; rfl
    | _ :: _, h => simp [blockSing, raise] at h
  | f :: fs, q, gsing, sing, hw, h => by
    match gsing, h with
    | g :: gss, h =>
      simp only [blockSing] at h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hla : a.length = f.width := by
        rw [← hw f (by simp)]
        cases f with
        | keep => simp only [segSing, Except.ok.injEq] at ha; subst ha; rfl
        | cone fb => exact (segSing_go_at _ 0 a ha).1
      have := blockSing_length fs (q + f.width) gss rest (fun s hs => hw s (by simp [hs])) hrest
      simp [segsWidth, hla, this]
    | [], h => simp [blockSing, raise] at h

omit [Inhabited D] in
theorem sings_strip (b : ConeBody R) :
    (if isIdentityBody o b then Seg.keep else Seg.cone b).sings o.idR = b.sing := by
  split
  · rename_i h
    simp only [isIdentityBody, isIdBody, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]; rfl
  · rfl

omit [Inhabited D] in
/-- The shape of a successful merge under a cone of `g`. -/
theorem mergeSegs_cone_ok {sl : List D} {cospans : List (Cospan R)} {p : Nat}
    {fs gs m : List (Seg R)} {b : ConeBody R}
    (h : mergeSegs o sl cospans p fs (.cone b :: gs) = .ok m) :
    ∃ sing rest seg, (fs.take b.source.length).length = b.source.length ∧
      blockSing o sl p (fs.take b.source.length) b.sing = .ok sing ∧
      mergeSegs o sl cospans (p + segsWidth (fs.take b.source.length)) (fs.drop b.source.length)
        gs = .ok rest ∧ m = seg :: rest ∧ seg.sings o.idR = sing := by
  simp only [mergeSegs, List.length_take] at h
  by_cases hl : fs.length < b.source.length
  · have : min b.source.length fs.length < b.source.length := by omega
    simp [this, raise, bind, Except.bind] at h
  have hlen : (fs.take b.source.length).length = b.source.length := by simp; omega
  have hl' : ¬ min b.source.length fs.length < b.source.length := by omega
  rcases hb : blockSing o sl p (fs.take b.source.length) b.sing with e | sing
  · simp [hl', hb, bind, Except.bind] at h
  rcases hr : mergeSegs o sl cospans (p + segsWidth (fs.take b.source.length))
      (fs.drop b.source.length) gs with e | rest
  · simp only [hl', hb, hr, ↓reduceIte, bind, Except.bind] at h
    split at h
    · simp [pure, Except.pure] at h
    · split at h <;> simp at h
  refine ⟨sing, rest, ?_⟩
  simp only [hl', hb, hr, ↓reduceIte, bind, Except.bind] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨_, hlen, rfl, rfl, h.symm, sings_strip _⟩
  · split at h
    · simp at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, hlen, rfl, rfl, h.symm, sings_strip _⟩

omit [Inhabited D] in
theorem segStart_lt (fs : List (Seg R)) {i u : Nat} (hi : i < fs.length) (hu : u < fs[i].width) :
    segStart fs i + u < segsWidth fs := by
  have h1 := segStart_succ fs i hi
  have h2 : segStart fs (i + 1) ≤ segsWidth fs := by
    have := segsWidth_append (fs.take (i + 1)) (fs.drop (i + 1))
    rw [List.take_append_drop] at this
    simp only [segStart]; omega
  omega

/-- **The witnesses of a merged composite, by position.**  Let `m` merge the `f`-segments
`fs` (from source position `p`) under the `g`-segments `gs`.  Take the `u'`-th source height
of `g`-segment `i'`, i.e. `f`-segment `n`, and the `u`-th source height of that.  The merged
witness there is `x`:
* under a `keep` of `g`, `x` is `f`'s witness;
* under a cone `gb` of `g`, with `g`'s witness `g0`: over a `keep` of `f`, `x = g0`; over a
  cone of `f` with witness `s`, `x = s ≫ g0` (lower composite). -/
theorem mergeSegs_flat {sl : List D} {cospans : List (Cospan R)} :
    ∀ (gs fs : List (Seg R)) (p : Nat) (m : List (Seg R)),
      (∀ s ∈ fs, (s.sings o.idR).length = s.width) →
      mergeSegs o sl cospans p fs gs = .ok m →
      ∀ i' gseg, gs[i']? = some gseg → ∀ u', u' < gseg.width →
      ∀ n, n = segStart gs i' + u' → ∀ fseg, fs[n]? = some fseg → ∀ u, u < fseg.width →
      ∃ x, (flatSing o.idR m)[segStart fs n + u]? = some x ∧
        (gseg = .keep → (fseg.sings o.idR)[u]? = some x) ∧
        (∀ gb, gseg = .cone gb → ∃ g0, gb.sing[u']? = some g0 ∧
          (fseg = .keep → x = g0) ∧
          (∀ fb, fseg = .cone fb → ∃ s, fb.sing[u]? = some s ∧
            o.comp (sl.getD (2 * (p + segStart fs n + u) + 1) default) s g0 = .ok x))
  | [], _, _, _, _, _, _, _, hg, _, _, _, _, _, _, _, _ => by simp at hg
  | .keep :: gs, fs, p, m, hw, h, i', gseg, hg, u', hu', n, hn, fseg, hf, u, hu => by
    match fs, h with
    | [], h => simp [mergeSegs, raise] at h
    | f :: fs, h =>
      simp only [mergeSegs] at h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hfw : (f.sings o.idR).length = f.width := hw f (by simp)
      cases i' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        subst hg
        have : u' = 0 := by simp [Seg.width] at hu'; omega
        subst this
        simp only [segStart, List.take_zero, segsWidth, Nat.add_zero] at hn
        subst hn
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
        subst hf
        have hlt : u < (f.sings o.idR).length := by omega
        refine ⟨(f.sings o.idR)[u], ?_, fun _ => List.getElem?_eq_getElem hlt,
          fun gb hgb => by simp at hgb⟩
        simp only [segStart, List.take_zero, segsWidth, Nat.zero_add, flatSing]
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hg
        have hn' : n = (segStart gs k + u') + 1 := by
          simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at hn ⊢; omega
        subst hn'
        simp only [List.getElem?_cons_succ] at hf
        obtain ⟨x, h1, h2, h3⟩ := mergeSegs_flat gs fs (p + f.width) rest
          (fun s hs => hw s (by simp [hs])) hrest k gseg hg u' hu' _ rfl fseg hf u hu
        have hpos : segStart (f :: fs) (segStart gs k + u' + 1) + u =
            (f.sings o.idR).length + (segStart fs (segStart gs k + u') + u) := by
          simp only [segStart, List.take_succ_cons, segsWidth, hfw]; omega
        refine ⟨x, ?_, h2, fun gb hgb => ?_⟩
        · rw [hpos, flatSing, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h1
        · obtain ⟨g0, e1, e2, e3⟩ := h3 gb hgb
          refine ⟨g0, e1, e2, fun fb hfb => ?_⟩
          obtain ⟨s, e4, e5⟩ := e3 fb hfb
          refine ⟨s, e4, ?_⟩
          rw [show p + segStart (f :: fs) (segStart gs k + u' + 1) + u =
              p + f.width + segStart fs (segStart gs k + u') + u by
            simp only [segStart, List.take_succ_cons, segsWidth]; omega]
          exact e5
  | .cone gb :: gs, fs, p, m, hw, h, i', gseg, hg, u', hu', n, hn, fseg, hf, u, hu => by
    obtain ⟨sing, rest, seg, hlen, hbs, hrest, rfl, hseg⟩ := mergeSegs_cone_ok h
    have hwb : ∀ s ∈ fs.take gb.source.length, (s.sings o.idR).length = s.width :=
      fun s hs => hw s (List.mem_of_mem_take hs)
    have hsl := blockSing_length _ _ _ _ hwb hbs
    cases i' with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      simp only [segStart, List.take_zero, segsWidth, Nat.zero_add] at hn
      subst hn
      simp only [Seg.width] at hu'
      have hi : n < (fs.take gb.source.length).length := by omega
      have hbe : (fs.take gb.source.length)[n] = fseg := by
        have : (fs.take gb.source.length)[n]? = some fseg := by
          rw [List.getElem?_take_of_lt hu']; exact hf
        rw [List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      obtain ⟨g0, h1, h2, h3⟩ := blockSing_at (fs.take gb.source.length) p gb.sing sing hwb hbs
        n hi u (by rw [hbe]; exact hu)
      have hst : segStart (fs.take gb.source.length) n = segStart fs n := segStart_take fs hu'.le
      have hlt : segStart fs n + u < sing.length := by
        rw [hsl, ← hst]; exact segStart_lt _ hi (by rw [hbe]; exact hu)
      have hx : (flatSing o.idR (seg :: rest))[segStart fs n + u]? =
          some sing[segStart fs n + u] := by
        rw [flatSing, hseg, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      refine ⟨_, hx, fun hk => by simp at hk, fun gb' hgb => ?_⟩
      simp only [Seg.cone.injEq] at hgb
      subst hgb
      rw [hst] at h2 h3
      refine ⟨g0, h1, fun hk => ?_, fun fb hfb => ?_⟩
      · have := h2 (by rw [hbe]; exact hk)
        rw [List.getElem?_eq_getElem hlt] at this
        exact Option.some.inj this
      · obtain ⟨s, x, e1, e2, e3⟩ := h3 fb (by rw [hbe]; exact hfb)
        rw [List.getElem?_eq_getElem hlt] at e2
        obtain rfl := Option.some.inj e2
        exact ⟨s, e1, e3⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hg
      have hn' : n = gb.source.length + (segStart gs k + u') := by
        simp only [segStart, List.take_succ_cons, segsWidth, Seg.width] at hn ⊢; omega
      subst hn'
      have hf' : (fs.drop gb.source.length)[segStart gs k + u']? = some fseg := by
        rw [List.getElem?_drop]; exact hf
      obtain ⟨x, h1, h2, h3⟩ := mergeSegs_flat gs (fs.drop gb.source.length)
        (p + segsWidth (fs.take gb.source.length)) rest
        (fun s hs => hw s (List.mem_of_mem_drop hs)) hrest k gseg hg u' hu' _ rfl fseg hf' u hu
      have hss : segStart fs (gb.source.length + (segStart gs k + u')) =
          segsWidth (fs.take gb.source.length) +
            segStart (fs.drop gb.source.length) (segStart gs k + u') := by
        have := segStart_append (fs.take gb.source.length) (fs.drop gb.source.length)
          (segStart gs k + u')
        rwa [List.take_append_drop, hlen] at this
      refine ⟨x, ?_, h2, fun gb' hgb => ?_⟩
      · rw [hss, flatSing, hseg, Nat.add_assoc, List.getElem?_append_right (by omega), hsl,
          Nat.add_sub_cancel_left]
        exact h1
      · obtain ⟨g0, e1, e2, e3⟩ := h3 gb' hgb
        refine ⟨g0, e1, e2, fun fb hfb => ?_⟩
        obtain ⟨s, e4, e5⟩ := e3 fb hfb
        refine ⟨s, e4, ?_⟩
        rw [hss, ← Nat.add_assoc p]
        exact e5

end Flat

/-! ## Checked rewrites, by position -/

section Wit

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- The slices of a checked diagram are valid. -/
theorem sliceOK_of_checkD (hf : FwdSound o) {d : DiagN D R} (hd : (succOps o).checkD d = .ok ()) :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ SliceOK o sl d.cospans := by
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  exact (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩

/-- **The witnesses of a checked rewrite, by position.**  At a `keep` segment `i` the singular
slices of domain and codomain agree; at a cone the `u`-th singular witness is a checked
rewrite from the domain's singular slice to the codomain's singular slice `i`. -/
theorem segsOK_wit (hf : FwdSound o) (hb : BwdComplete o) {sld sle : List D}
    {dcs ecs : List (Cospan R)} (hsd : SlSpec o sld dcs) (hse : SlSpec o sle ecs)
    {fs : List (Seg R)} (hF : SegsOK o sld dcs 0 fs ecs)
    (h0 : sle.getD 0 default = sld.getD 0 default) :
    ∀ i (hi : i < fs.length) u, u < fs[i].width →
      (fs[i] = .keep → u = 0 ∧
        sle.getD (2 * i + 1) default = sld.getD (2 * (segStart fs i + u) + 1) default) ∧
      (∀ b, fs[i] = .cone b → ∃ s, b.sing[u]? = some s ∧
        o.checkR s (sld.getD (2 * (segStart fs i + u) + 1) default) =
          .ok (sle.getD (2 * i + 1) default)) := by
  obtain ⟨-, hsing'⟩ := segsOK_slices hf hb hsd hse hF 0 (by simp) (by simpa using h0)
  have hat := segsOK_at hF
  simp only [Nat.zero_add] at hsing' hat
  intro i hi u hu
  refine ⟨fun hk => ?_, fun b hb' => ?_⟩
  · have : u = 0 := by rw [hk] at hu; simp [Seg.width] at hu; omega
    subst this
    exact ⟨rfl, (hsing' i hi).1 hk⟩
  · obtain ⟨hcc, -, -, -⟩ := (hat i hi).2 b hb'
    have htsl := (hsing' i hi).2 b hb'
    obtain ⟨-, -, l1, -, hS, -⟩ := checkCone_facts hcc htsl
    rw [hb'] at hu
    simp only [Seg.width] at hu
    have hu' : u < b.sing.length := by omega
    exact ⟨b.sing[u], List.getElem?_eq_getElem hu', hS u _ (List.getElem?_eq_getElem hu')⟩

end Wit

/-! ## Decoding respects composition -/

section Comp

variable {D R : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

theorem getElem?_composeMap {A B : List Nat} {j a : Nat} (h : A[j]? = some a) :
    (composeMap A B)[j]? = some (B.getD a 0) := by
  simp [composeMap, h]

theorem getD_of_getElem? {α : Type} {l : List α} {i : Nat} {d x : α} (h : l[i]? = some x) :
    l.getD i d = x := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- **Decoding respects composition, one level up.**  If the level below decodes soundly,
decodes identities and composites, has checked associative composites (`CompOK`,
`CompAssoc`), and the label level is `Lawful`, then the dense map of the sparse composite
`compS d f g` of checked rewrites is `ZMap.comp` of their dense maps. -/
theorem decComp_succOps (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o) (hL : Lawful L)
    (ho : ObjSound o L dO) (hm : MorSound o L dO dM) (hdi : DecId o L dO dM)
    (hdc : DecComp o L dM) (hc : CompOK o) (ha : CompAssoc o) :
    DecComp (succOps o) L.zz (decZM o L dO dM) := by
  intro d f e g e' h F G hd hfc hgc hcomp hF hG
  have he : (succOps o).checkD e = .ok () := codOK_succOps hf hb _ _ _ hd hfc
  have he' : (succOps o).checkD e' = .ok () := codOK_succOps hf hb _ _ _ he hgc
  obtain ⟨h', hc', hhc⟩ := compOK_succOps hf hb hcod hc ha d f e g e' hd hfc hgc
  rw [hcomp] at hc'
  obtain rfl := Except.ok.inj hc'
  have hms := morSound_succOps hf hb hcod hL ho hm hdi hdc
  obtain ⟨H, hH, hHok, hHd, hHc⟩ := hms d h e' hd hhc
  obtain ⟨F', hF', hFok, hFd, hFc⟩ := hms d f e hd hfc
  obtain rfl := some_inj_eq hF hF'
  obtain ⟨G', hG', hGok, hGd, hGc⟩ := hms e g e' he hgc
  obtain rfl := some_inj_eq hG hG'
  -- segments and slices
  obtain ⟨sld, fs, hsld, hfs, hFs, hee⟩ := checkR_segsOK hfc
  obtain ⟨sle, gs, hsle, hgs, hGs, he'e⟩ := checkR_segsOK hgc
  obtain ⟨sl₁, hsl₁, hokd⟩ := sliceOK_of_checkD hf hd
  rw [hsld] at hsl₁; obtain rfl := Except.ok.inj hsl₁
  obtain ⟨sl₂, hsl₂, hoke⟩ := sliceOK_of_checkD hf he
  rw [hsle] at hsl₂; obtain rfl := Except.ok.inj hsl₂
  obtain ⟨sle', hsle', -⟩ := sliceOK_of_checkD hf he'
  have hes : e.source = d.source := by rw [hee]
  have he's : e'.source = e.source := by rw [he'e]
  have hsd := slicesAux_spec hsld
  have hse := slicesAux_spec hsle
  have hse' := slicesAux_spec hsle'
  have h0 : sle.getD 0 default = sld.getD 0 default := by
    rw [slicesAux_head hsld, slicesAux_head hsle, hes]
  have h0' : sle'.getD 0 default = sle.getD 0 default := by
    rw [slicesAux_head hsle, slicesAux_head hsle', he's]
  have hwf := segsOf_width hfs
  have hwg := segsOf_width hgs
  have hfl : fs.length = e.cospans.length := hFs.length.symm
  have hgs' : segsOf 0 fs.length g = some gs := by rw [hfl]; exact hgs
  obtain ⟨m, hmg, hhm⟩ : ∃ m, mergeSegs o sld d.cospans 0 fs gs = .ok m ∧ h = conesOf 0 m := by
    change compS o d f g = _ at hcomp
    simp only [compS, hsld, hfs, hgs', bind, Except.bind, pure, Except.pure] at hcomp
    rcases hmm : mergeSegs o sld d.cospans 0 fs gs with err | m
    · rw [hmm] at hcomp; cases hcomp
    · rw [hmm] at hcomp; exact ⟨m, rfl, (Except.ok.inj hcomp).symm⟩
  have hwm := (mergeSegs_segMap o sld d.cospans 0 0 fs gs m (by omega) hmg).2
  -- dense bodies
  obtain ⟨sl₃, -, bf, hsl₃, -, hbf, -, -, hFsing, hFreg, hFsc, hFrc⟩ := decZM_some hF
  obtain ⟨sl₄, -, bg, hsl₄, -, hbg, -, -, hGsing, hGreg, hGsc, hGrc⟩ := decZM_some hG
  obtain ⟨sl₅, -, bh, hsl₅, -, hbh, -, -, hHsing, hHreg, hHsc, hHrc⟩ := decZM_some hH
  rw [hsld] at hsl₃ hsl₅; obtain rfl := Except.ok.inj hsl₃; obtain rfl := Except.ok.inj hsl₅
  rw [hsle] at hsl₄; obtain rfl := Except.ok.inj hsl₄
  have ebf : bf = expandSegs o.idR d.cospans fs := by
    simp only [sparseToDense, hfs, Option.map_some, Option.some.injEq] at hbf; exact hbf.symm
  have ebg : bg = expandSegs o.idR e.cospans gs := by
    simp only [sparseToDense, hgs, Option.map_some, Option.some.injEq] at hbg; exact hbg.symm
  have hsm : segsOf 0 d.cospans.length h = some m := by
    have := segsOf_conesOf (R := R) 0 m
    rw [Nat.zero_add, hwm, show segsWidth fs = d.cospans.length by omega] at this
    rw [hhm]; exact this
  have ebh : bh = expandSegs o.idR d.cospans m := by
    simp only [sparseToDense, hsm, Option.map_some, Option.some.injEq] at hbh; exact hbh.symm
  have hbfl : e.cospans.length = bf.length := by
    rw [ebf, (bodiesMap_expandSegs o.idR 0 d.cospans fs (by omega)).2]; exact hfl.symm
  obtain ⟨bh', hbh', hmap⟩ := compS_dense o d e.cospans hcomp hbf hbg hbfl
  rw [hbh] at hbh'; obtain rfl := Option.some.inj hbh'
  have hsings := segsOK_sings hFs
  have hgsings := segsOK_sings hGs
  -- the decoded maps, as data
  obtain ⟨X, Y, fsm, frm, fsc, frc⟩ := F
  obtain ⟨Y', Z, gsm, grm, gsc, grc⟩ := G
  obtain ⟨X', Z', hsmap, hrm, hsc, hrc⟩ := H
  dsimp only [Level.zz] at hFd hFc hGd hGc hHd hHc hFsing hGsing hHsing hFok hGok hHok
  dsimp only at hFreg hGreg hHreg hFsc hGsc hHsc hFrc hGrc hHrc
  obtain rfl := some_inj_eq hFc hGd
  obtain rfl := some_inj_eq hFd hHd
  obtain rfl := some_inj_eq hGc hHc
  obtain ⟨sl₇, hsl₇, hk, -, hXsing, -, -⟩ := decZ_some hFd
  rw [hsld] at hsl₇; obtain rfl := Except.ok.inj hsl₇
  obtain ⟨sl₆, hsl₆, hk', -, hYsing, -, -⟩ := decZ_some hFc
  rw [hsle] at hsl₆; obtain rfl := Except.ok.inj hsl₆
  rw [hH]
  show some _ = some (ZMap.comp _ _)
  rw [ZMap.comp_mk]
  -- the singular map
  have hsing_eq : ∀ j, hsmap j = gsm (fsm j) := by
    intro j
    ext
    have h1 := hHsing j
    rw [hmap, getElem?_composeMap (hFsing j)] at h1
    rw [getD_of_getElem? (hGsing (fsm j))] at h1
    exact (Option.some.inj h1).symm
  have hreg_eq : ∀ i, hrm i = frm (grm i) := by
    intro i
    rw [hHreg, hFreg, hGreg, ← regDual_comp hGok.mono fsm i]
    congr 1
    funext t; exact hsing_eq t
  congr 1
  refine ZMap.ext' rfl rfl (fun j => ?_) (fun i => ?_) (fun j => ?_) (fun i => ?_) <;>
    simp only [Fin.cast_eq_self]
  · rw [hsing_eq]
  · rw [hreg_eq]
  · -- the singular components
    have hjl : j.val < segsWidth fs := by have := j.isLt; dsimp only at this; omega
    obtain ⟨i, u, hi, hu, hj⟩ := seg_block fs j.val hjl
    have hbmf : bodiesMap 0 bf = segMap 0 fs := by
      rw [ebf]; exact (bodiesMap_expandSegs o.idR 0 d.cospans fs (by omega)).1
    have hfi : (fsm j).val = i := by
      have h1 := hFsing j
      rw [hbmf, hj, segMap_at 0 fs i u hi hu, Nat.zero_add] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨i', u', hi', hu', hij⟩ := seg_block gs i (by omega)
    obtain ⟨x, hx1, hx2, hx3⟩ := mergeSegs_flat gs fs 0 m hsings hmg i' gs[i']
      (List.getElem?_eq_getElem hi') u' hu' i hij fs[i] (List.getElem?_eq_getElem hi) u hu
    have hHx : dM (sld.getD (2 * j.val + 1) default) x = some (hsc j) := by
      have h1 := hHsc j
      have e : ((expandSegs o.idR d.cospans m).flatMap ConeBody.sing).getD j.val o.idR = x := by
        rw [flatMap_sing_expandSegs _ _ _ (by omega), hj, getD_of_getElem? hx1]
      rwa [ebh, e] at h1
    have hFx : dM (sld.getD (2 * j.val + 1) default) ((fs[i].sings o.idR).getD u o.idR) =
        some (fsc j) := by
      have h1 := hFsc j
      have e : ((expandSegs o.idR d.cospans fs).flatMap ConeBody.sing).getD j.val o.idR =
          (fs[i].sings o.idR).getD u o.idR := by
        rw [flatMap_sing_expandSegs _ _ _ (by omega), List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, hj, flatSing_at o.idR fs hsings i u hi hu]
      rwa [ebf, e] at h1
    have hGx : dM (sle.getD (2 * i + 1) default) ((gs[i'].sings o.idR).getD u' o.idR) =
        some (gsc (fsm j)) := by
      have h1 := hGsc (fsm j)
      have e : ((expandSegs o.idR e.cospans gs).flatMap ConeBody.sing).getD (fsm j).val o.idR =
          (gs[i'].sings o.idR).getD u' o.idR := by
        rw [flatMap_sing_expandSegs _ _ _ (by omega), List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, hfi, hij, flatSing_at o.idR gs hgsings i' u' hi' hu']
      rwa [ebg, e, hfi] at h1
    have hwF := segsOK_wit hf hb hsd hse hFs h0 i hi u hu
    have hwG := segsOK_wit hf hb hse hse' hGs h0' i' hi' u' hu'
    rw [← hij] at hwG
    rw [← hj] at hwF
    have hdsing : o.checkD (sld.getD (2 * j.val + 1) default) = .ok () :=
      sliceOK_sing hcod hokd (by omega)
    have hesing : o.checkD (sle.getD (2 * i + 1) default) = .ok () :=
      sliceOK_sing hcod hoke (by omega)
    have hXs := hXsing j
    have hYs : dO (sle.getD (2 * i + 1) default) = some (Y.sing (fsm j)) := by
      have := hYsing (fsm j); rwa [hfi] at this
    cases hgi : gs[i'] with
    | keep =>
      have hx := hx2 hgi
      rw [getD_of_getElem? hx] at hFx
      have hu0 : u' = 0 := by have := hu'; rw [hgi] at this; simp [Seg.width] at this; omega
      rw [hgi, hu0] at hGx
      have e1 : hsc j = fsc j := some_inj_eq hHx hFx
      have e2 : gsc (fsm j) = L.id (Y.sing (fsm j)) := some_inj_eq hGx (hdi _ _ hesing hYs)
      rw [e1, e2, ← hFok.singC_tgt j, hL.comp_id _ (hFok.singC_ok j)]
    | cone gb =>
      obtain ⟨g0, hg0, hk, hcn⟩ := hx3 gb hgi
      rw [hgi] at hGx
      simp only [Seg.sings] at hGx
      rw [getD_of_getElem? hg0] at hGx
      cases hfi' : fs[i] with
      | keep =>
        obtain ⟨hu0, hsl⟩ := hwF.1 hfi'
        subst hu0
        rw [hfi'] at hFx
        simp only [Seg.sings, List.getD_cons_zero] at hFx
        have e1 : fsc j = L.id (X.sing j) := some_inj_eq hFx (hdi _ _ hdsing hXs)
        rw [hk hfi', ← hsl] at hHx
        have e2 : hsc j = gsc (fsm j) := some_inj_eq hHx hGx
        have e3 : X.sing j = L.src (gsc (fsm j)) := by
          rw [hGok.singC_src]
          rw [← hsl] at hXs
          exact some_inj_eq hXs hYs
        rw [e1, e2, e3, hL.id_comp _ (hGok.singC_ok _)]
      | cone fb =>
        obtain ⟨sx, hsx, hcx⟩ := hcn fb hfi'
        obtain ⟨sx', hsx', hcs⟩ := hwF.2 fb hfi'
        obtain rfl := some_inj_eq hsx hsx'
        obtain ⟨g0', hg0', hcg⟩ := hwG.2 gb hgi
        obtain rfl := some_inj_eq hg0 hg0'
        rw [hfi'] at hFx
        simp only [Seg.sings] at hFx
        rw [getD_of_getElem? hsx] at hFx
        rw [Nat.zero_add, ← hj] at hcx
        exact some_inj_eq hHx (hdc _ _ _ _ _ _ _ _ hdsing hcs hcg hcx hFx hGx)
  · have hYX : ∀ k, Y.reg k = X.reg (frm k) := by
      intro k
      have := hFok.regC_tgt k
      dsimp only at this
      rw [hFrc, hL.tgt_id] at this
      exact this.symm
    rw [hHrc, hFrc, hGrc, hreg_eq, ← hYX, hYX, hL.id_id _ (hFok.dom_ok.reg_ok _)]

end Comp

end Diagram.Typing
