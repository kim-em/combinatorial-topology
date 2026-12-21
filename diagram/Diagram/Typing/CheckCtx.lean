module

public import Diagram.Typing.CheckLift
public import Diagram.Typing.DecLift

/-!
# Diagram.Typing.CheckCtx — checking and composing in a context, at every level

A context operation on one level is `φ` on objects and `ρ` on rewrites, with a side condition `Q`
on objects (`CtxOK`): both commute with applying, checking and composing rewrites, `ρ` is
injective and fixes the identity rewrite, and checked rewrites keep `Q`. Such an operation lifts
one level up (`CtxOK.succ`), acting on the source and on every leg (`phiZ φ ρ`, with rewrites
`liftR ρ`). The cone checks one level up only read the slices, the legs and the lower composites
(`chain_map`, `checkCone_map`); composites one level up are merges of segments, built from the
same data (`mergeSegs_map`, `compS_map`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

/-! ## Lists -/

section Lists

theorem nth?_mem {α : Type} : ∀ {l : List α} {i : Nat} {x : α}, nth? l i = some x → x ∈ l
  | [], _, _, h => by simp [nth?] at h
  | a :: l, 0, x, h => by simp only [nth?, Option.some.injEq] at h; subst h; simp
  | a :: l, i + 1, x, h => List.mem_cons_of_mem _ (nth?_mem (l := l) (i := i) h)

theorem nthE_mem {α : Type} {d : Nat} {l : List α} {i : Nat} {x : α} (h : nthE d l i = .ok x) :
    x ∈ l := nth?_mem (nthE_ok h)

theorem nth?_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat),
    nth? (l.map f) i = (nth? l i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth?_map f l i

theorem nthE_map {α β : Type} (f : α → β) {d : Nat} {l : List α} {i : Nat} {x : α}
    (h : nthE d l i = .ok x) : nthE d (l.map f) i = .ok (f x) := by
  simp [nthE, nth?_map, nthE_ok h]

end Lists

/-! ## The context hypotheses -/

section Ctx

variable {D R : Type} (o : LevelOps D R) (φ : D → D) (ρ : R → R) (Q : D → Prop)

/-- A context operation on one level: `φ` on objects and `ρ` on rewrites commute with applying,
checking and composing rewrites, for checked objects satisfying `Q`. -/
structure CtxOK : Prop where
  fwd : ∀ r x y, o.fwd r x = .ok y → o.fwd (ρ r) (φ x) = .ok (φ y)
  bwd : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y)
  checkR : ∀ r x y, o.checkD x = .ok () → Q x → o.checkR r x = .ok y →
    o.checkR (ρ r) (φ x) = .ok (φ y)
  checkD : ∀ x, o.checkD x = .ok () → Q x → o.checkD (φ x) = .ok ()
  qR : ∀ r x y, o.checkD x = .ok () → o.checkR r x = .ok y → (Q x ↔ Q y)
  comp : ∀ x f g h, o.checkD x = .ok () → Q x → o.comp x f g = .ok h →
    o.comp (φ x) (ρ f) (ρ g) = .ok (ρ h)
  injR : ∀ r s, ρ r = ρ s → r = s
  idR : ρ o.idR = o.idR

end Ctx

/-! ## Mapping the data of one level up -/

section Map

variable {D R : Type} {o : LevelOps D R} {φ : D → D} {ρ : R → R} {Q : D → Prop}

theorem slicesAux_mapC (H : CtxOK o φ ρ Q) :
    ∀ (cs : List (Cospan R)) (r : D) (sl : List D), slicesAux o r cs = .ok sl →
      slicesAux o (φ r) (cs.map (cmap ρ)) = .ok (sl.map φ)
  | [], r, sl, h => by
    simp only [slicesAux, Except.ok.injEq] at h; subst h; rfl
  | c :: cs, r, sl, h => by
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.map_cons, slicesAux, cmap, H.fwd _ _ _ hs, H.bwd _ _ _ hr',
      slicesAux_mapC H cs r' tl htl, bind, Except.bind, pure, Except.pure]

theorem isIdentityBody_map (H : CtxOK o φ ρ Q) (b : ConeBody R) :
    isIdentityBody o (bmap ρ b) = isIdentityBody o b := by
  let _ := o.decR
  have hc : ∀ x y : Cospan R, cmap ρ x = cmap ρ y ↔ x = y := fun x y => by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    simp only [cmap, Cospan.mk.injEq] at h
    rw [H.injR _ _ h.1, H.injR _ _ h.2]
  have hs : b.source.map (cmap ρ) = [cmap ρ b.target] ↔ b.source = [b.target] := by
    rw [← List.map_singleton]
    exact ⟨fun h => List.map_injective_iff.mpr (fun x y => (hc x y).mp) h, fun h => by rw [h]⟩
  have hg : b.sing.map ρ = [o.idR] ↔ b.sing = [o.idR] := by
    conv_lhs => rw [← H.idR, ← List.map_singleton]
    exact ⟨fun h => List.map_injective_iff.mpr H.injR h, fun h => by rw [h]⟩
  unfold isIdentityBody isIdBody
  simp only [bmap]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (decide_eq_true_iff.trans hs) (decide_eq_true_iff.trans hg)

variable [Inhabited D]

/-- Every slice is checked and satisfies `Q`. -/
def GoodSl (o : LevelOps D R) (Q : D → Prop) (sl : List D) : Prop :=
  ∀ s ∈ sl, o.checkD s = .ok () ∧ Q s

theorem getD_mem_of_lt {l : List D} {i : Nat} (h : i < l.length) : l.getD i default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem chain_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) {ts : D} :
    ∀ {q : Nat} {cs : List (Cospan R)} {ss rs : List R}, Chain o sl ts q cs ss rs →
      Chain o (sl.map φ) (φ ts) q (cs.map (cmap ρ)) (ss.map ρ) (rs.map ρ) := by
  intro q cs ss rs h
  induction h with
  | nil q r h1 h2 =>
    have g := hg _ (getD_mem_of_lt h1)
    refine .nil q (ρ r) (by simpa using h1) ?_
    rw [getD_map_lt φ _ _ h1]
    exact H.checkR _ _ _ g.1 g.2 h2
  | cons q c cs s ss r r' rest h1 h2 h3 h4 h5 _ ih =>
    have l0 : 2 * q < sl.length := by omega
    have l1 : 2 * q + 1 < sl.length := by omega
    have g0 := hg _ (getD_mem_of_lt l0)
    have g1 := hg _ (getD_mem_of_lt l1)
    have g2 := hg _ (getD_mem_of_lt h1)
    refine .cons q (cmap ρ c) _ (ρ s) _ (ρ r) (ρ r') _ (by simpa using h1) ?_ ?_ ?_ ?_ ih
    · rw [getD_map_lt φ _ _ l0]; exact H.checkR _ _ _ g0.1 g0.2 h2
    · rw [getD_map_lt φ _ _ l1]; exact H.checkR _ _ _ g1.1 g1.2 h3
    · rw [getD_map_lt φ _ _ l0]; exact H.comp _ _ _ _ g0.1 g0.2 h4
    · rw [getD_map_lt φ _ _ h1]; exact H.comp _ _ _ _ g2.1 g2.2 h5

theorem checkCone_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) {c : Cone R}
    (h : checkCone o sl c = .ok ()) :
    checkCone o (sl.map φ) ⟨c.index, bmap ρ c.body⟩ = .ok () := by
  obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp h
  obtain ⟨-, -, l3, l4⟩ := h5.lengths
  have g0 := hg _ (getD_mem_of_lt l4)
  have g1 := hg _ (getD_mem_of_lt l3)
  refine checkCone_iff.mpr ⟨by rw [isIdentityBody_map H]; exact hid, φ ts, ?_, ?_, ?_, ?_,
    chain_map H hg h5⟩
  · show o.checkR (ρ c.body.target.fwd) _ = _
    rw [getD_map_lt φ _ _ l4]; exact H.checkR _ _ _ g0.1 g0.2 h1
  · show o.checkR (ρ c.body.target.bwd) ((sl.map φ).getD (2 * (c.index +
      (c.body.source.map (cmap ρ)).length)) default) = _
    rw [List.length_map, getD_map_lt φ _ _ l3]; exact H.checkR _ _ _ g1.1 g1.2 h2
  · show (c.body.reg.map ρ).head? = some (ρ c.body.target.fwd)
    rw [List.head?_map, h3]; rfl
  · show (c.body.reg.map ρ).getLast? = some (ρ c.body.target.bwd)
    rw [List.getLast?_map, h4]; rfl

theorem checkCones_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) :
    ∀ (i : Nat) (cones : List (Cone R)), checkCones o sl i cones = .ok () →
      checkCones o (sl.map φ) i (liftR ρ cones) = .ok ()
  | _, [], _ => rfl
  | i, c :: cs, h => by
    simp only [checkCones] at h
    obtain ⟨⟨⟩, h1, h2⟩ := bind_ok.mp h
    rw [withCtx_ok] at h1
    rw [liftR_cons]
    simp only [checkCones, checkCone_map H hg h1, withCtx, checkCones_map H hg (i + 1) cs h2,
      bind, Except.bind]

theorem smap_width (f : Seg R) : (smap ρ f).width = f.width := by
  cases f <;> simp [smap, Seg.width, bmap]

theorem segsWidth_map (fs : List (Seg R)) : segsWidth (fs.map (smap ρ)) = segsWidth fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, segsWidth, smap_width, ih]

omit [Inhabited D] in
theorem segSing_go_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) {q : Nat} {gs : R} :
    ∀ (ss : List R) (u : Nat) (out : List R), segSing.go o sl q gs u ss = .ok out →
      segSing.go o (sl.map φ) q (ρ gs) u (ss.map ρ) = .ok (out.map ρ)
  | [], u, out, h => by simp only [segSing.go, Except.ok.injEq] at h; subst h; rfl
  | s :: ss, u, out, h => by
    simp only [segSing.go] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have g := hg _ (nthE_mem hy)
    simp only [List.map_cons, segSing.go, nthE_map φ hy, H.comp _ _ _ _ g.1 g.2 hx,
      segSing_go_map H hg ss (u + 1) rest hrest, bind, Except.bind, pure, Except.pure]

omit [Inhabited D] in
theorem blockSing_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) :
    ∀ (fs : List (Seg R)) (q : Nat) (gss out : List R), blockSing o sl q fs gss = .ok out →
      blockSing o (sl.map φ) q (fs.map (smap ρ)) (gss.map ρ) = .ok (out.map ρ)
  | [], q, gss, out, h => by
    match gss, h with
    | [], h => simp only [blockSing, Except.ok.injEq] at h; subst h; rfl
    | _ :: _, h => simp [blockSing, raise] at h
  | f :: fs, q, gss, out, h => by
    match gss, h with
    | [], h => simp [blockSing, raise] at h
    | g :: gss, h =>
      simp only [blockSing] at h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have ha' : segSing o (sl.map φ) q (ρ g) (smap ρ f) = .ok (a.map ρ) := by
        cases f with
        | keep => simp only [segSing, Except.ok.injEq] at ha ⊢; subst ha; rfl
        | cone b => exact segSing_go_map H hg b.sing 0 a ha
      simp only [List.map_cons, blockSing, ha', smap_width,
        blockSing_map H hg fs (q + f.width) gss rest hrest, bind, Except.bind, pure, Except.pure,
        List.map_append]

omit [Inhabited D] in
theorem regsOf_map1 (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) (p : Nat) :
    ∀ (j : Nat) (c : Cospan R) (s : R) (out : List R), regsOf o sl p j [c] [s] = .ok out →
      regsOf o (sl.map φ) p j ([c].map (cmap ρ)) ([s].map ρ) = .ok (out.map ρ)
  | j, c, s, out, h => by
    simp only [regsOf] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨y', hy', h⟩ := bind_ok.mp h
    obtain ⟨b, hb, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have g := hg _ (nthE_mem hy)
    have g' := hg _ (nthE_mem hy')
    simp only [List.map_cons, List.map_nil, regsOf, nthE_map φ hy, nthE_map φ hy', cmap,
      H.comp _ _ _ _ g.1 g.2 ha, H.comp _ _ _ _ g'.1 g'.2 hb, bind, Except.bind, pure,
      Except.pure]

omit [Inhabited D] in
theorem regsOf_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl) (p : Nat) :
    ∀ (j : Nat) (cs : List (Cospan R)) (ss out : List R), regsOf o sl p j cs ss = .ok out →
      regsOf o (sl.map φ) p j (cs.map (cmap ρ)) (ss.map ρ) = .ok (out.map ρ)
  | j, c :: cs, s :: ss, out, h => by
    by_cases hn : cs = [] ∧ ss = []
    · obtain ⟨rfl, rfl⟩ := hn
      exact regsOf_map1 H hg p j c s out h
    have hn' : cs = [] → ss = [] → False := fun a b => hn ⟨a, b⟩
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn'] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have g := hg _ (nthE_mem hy)
    have hn'' : cs.map (cmap ρ) = [] → ss.map ρ = [] → False := fun a b =>
      hn' (List.map_eq_nil_iff.mp a) (List.map_eq_nil_iff.mp b)
    simp only [List.map_cons]
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn'']
    simp only [nthE_map φ hy, cmap, H.comp _ _ _ _ g.1 g.2 ha,
      regsOf_map H hg p (j + 1) cs ss rest hrest, bind, Except.bind, pure, Except.pure]
  | j, [], _, out, h => by simp [regsOf, raise] at h
  | j, _ :: _, [], out, h => by simp [regsOf, raise] at h

theorem bmap_mk' (src : List (Cospan R)) (t : Cospan R) (reg sing : List R) :
    (⟨src.map (cmap ρ), cmap ρ t, reg.map ρ, sing.map ρ⟩ : ConeBody R) = bmap ρ ⟨src, t, reg, sing⟩ :=
  rfl

theorem smap_keep : smap ρ (.keep : Seg R) = .keep := rfl

theorem smap_cone (b : ConeBody R) : smap ρ (.cone b) = .cone (bmap ρ b) := rfl

/-- The segment of a merged body: `keep` if the body is an identity. -/
def mkSeg (o : LevelOps D R) (b : ConeBody R) : Seg R :=
  if isIdentityBody o b then .keep else .cone b

omit [Inhabited D] in
/-- What a merge under a cone of `g` computes. -/
theorem mergeSegs_cone_iff {sl : List D} {cs : List (Cospan R)} {p : Nat} {fs gs out : List (Seg R)}
    {b : ConeBody R} :
    mergeSegs o sl cs p fs (.cone b :: gs) = .ok out ↔
      b.source.length ≤ fs.length ∧ ∃ sing reg rest,
        blockSing o sl p (fs.take b.source.length) b.sing = .ok sing ∧
        (if segsWidth (fs.take b.source.length) = 0 then reg = [b.target.fwd] else
          regsOf o sl p 0 ((cs.drop p).take (segsWidth (fs.take b.source.length))) sing = .ok reg) ∧
        mergeSegs o sl cs (p + segsWidth (fs.take b.source.length)) (fs.drop b.source.length) gs =
          .ok rest ∧
        out = mkSeg o ⟨(cs.drop p).take (segsWidth (fs.take b.source.length)), b.target, reg,
          sing⟩ :: rest := by
  rw [mergeSegs.eq_3]
  simp only [List.length_take]
  by_cases hl : fs.length < b.source.length
  · have : min b.source.length fs.length < b.source.length := by omega
    simp only [this, ↓reduceIte, raise, bind, Except.bind, reduceCtorEq, false_iff, not_and,
      not_exists]
    omega
  have hl' : ¬ min b.source.length fs.length < b.source.length := by omega
  simp only [hl', ↓reduceIte, bind, Except.bind, show b.source.length ≤ fs.length by omega,
    true_and]
  constructor
  · intro h
    rcases hb : blockSing o sl p (fs.take b.source.length) b.sing with e | sing <;>
      simp only [hb] at h
    · cases h
    split at h
    · rename_i hw
      rcases hr : mergeSegs o sl cs (p + segsWidth (fs.take b.source.length))
          (fs.drop b.source.length) gs with e | rest <;>
        simp only [hr, pure, Except.pure] at h
      · cases h
      refine ⟨sing, [b.target.fwd], rest, rfl, by simp [hw], rfl, ?_⟩
      exact (Except.ok.inj h).symm
    · rename_i hw
      rcases hg : regsOf o sl p 0 ((cs.drop p).take (segsWidth (fs.take b.source.length))) sing
          with e | reg <;> simp only [hg] at h
      · cases h
      rcases hr : mergeSegs o sl cs (p + segsWidth (fs.take b.source.length))
          (fs.drop b.source.length) gs with e | rest <;>
        simp only [hr, pure, Except.pure] at h
      · cases h
      exact ⟨sing, reg, rest, rfl, by simp [hw, hg], rfl, (Except.ok.inj h).symm⟩
  · rintro ⟨sing, reg, rest, hb, hreg, hr, rfl⟩
    simp only [hb]
    split
    · rename_i hw
      simp only [hw, ↓reduceIte] at hreg
      subst hreg
      simp only [hr, pure, Except.pure]
      rfl
    · rename_i hw
      simp only [hw, ↓reduceIte] at hreg
      simp only [hreg, hr, pure, Except.pure]
      rfl

omit [Inhabited D] in
theorem mergeSegs_map (H : CtxOK o φ ρ Q) {sl : List D} (hg : GoodSl o Q sl)
    (cs : List (Cospan R)) :
    ∀ (p : Nat) (fs gs out : List (Seg R)), mergeSegs o sl cs p fs gs = .ok out →
      mergeSegs o (sl.map φ) (cs.map (cmap ρ)) p (fs.map (smap ρ)) (gs.map (smap ρ)) =
        .ok (out.map (smap ρ))
  | p, [], [], out, h => by
    simp only [mergeSegs, Except.ok.injEq] at h; subst h; rfl
  | p, f :: fs, .keep :: gs, out, h => by
    simp only [mergeSegs] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have e := mergeSegs_map H hg cs (p + f.width) fs gs rest hrest
    rw [← smap_width (ρ := ρ) f] at e
    simp only [List.map_cons, smap_keep, mergeSegs, e, bind, Except.bind, pure, Except.pure]
  | p, fs, .cone b :: gs, out, h => by
    obtain ⟨hl, sing, reg, rest, hb, hreg, hr, rfl⟩ := mergeSegs_cone_iff.mp h
    rw [List.map_cons, smap_cone, mergeSegs_cone_iff]
    have hw : segsWidth ((fs.map (smap ρ)).take (bmap ρ b).source.length) =
        segsWidth (fs.take b.source.length) := by
      rw [show (bmap ρ b).source.length = b.source.length by simp [bmap], ← List.map_take,
        segsWidth_map]
    have hlen : (bmap ρ b).source.length = b.source.length := by simp [bmap]
    have hsrc : ((cs.map (cmap ρ)).drop p).take (segsWidth (fs.take b.source.length)) =
        ((cs.drop p).take (segsWidth (fs.take b.source.length))).map (cmap ρ) := by
      rw [← List.map_drop, ← List.map_take]
    rw [hw, hlen, hsrc]
    refine ⟨by simpa using hl, sing.map ρ, reg.map ρ, rest.map (smap ρ), ?_, ?_, ?_, ?_⟩
    · rw [← List.map_take]; exact blockSing_map H hg _ _ _ _ hb
    · split
      · rename_i h0; simp only [h0, ↓reduceIte] at hreg; subst hreg; rfl
      · rename_i h0; simp only [h0, ↓reduceIte] at hreg
        exact regsOf_map H hg p 0 _ _ _ hreg
    · rw [← List.map_drop]; exact mergeSegs_map H hg cs _ _ gs rest hr
    · have hid := isIdentityBody_map H
        (⟨(cs.drop p).take (segsWidth (fs.take b.source.length)), b.target, reg, sing⟩ : ConeBody R)
      have ht : (bmap ρ b).target = cmap ρ b.target := rfl
      rw [List.map_cons, ht, bmap_mk', mkSeg, mkSeg, hid]
      cases isIdentityBody o
        (⟨(cs.drop p).take (segsWidth (fs.take b.source.length)), b.target, reg, sing⟩ : ConeBody R)
      · rfl
      · rfl
  | p, _ :: _, [], out, h => by simp [mergeSegs, raise] at h
  | p, [], .keep :: _, out, h => by simp [mergeSegs, raise] at h

theorem conesOf_map : ∀ (p : Nat) (m : List (Seg R)),
    conesOf p (m.map (smap ρ)) = liftR ρ (conesOf p m)
  | _, [] => rfl
  | p, .keep :: m => conesOf_map (p + 1) m
  | p, .cone b :: m => by
    show (⟨p, bmap ρ b⟩ :: conesOf (p + (bmap ρ b).source.length) (m.map (smap ρ))) = _
    rw [conesOf_map]
    simp [bmap, conesOf, liftR_cons]

/-- The slices of a checked diagram whose source satisfies `Q` are checked and satisfy `Q`. -/
theorem goodSl_of_check (H : CtxOK o φ ρ Q) (hf : FwdSound o) (hc : CodOK o) {d : DiagN D R}
    (hd : (succOps o).checkD d = .ok ()) (hq : Q d.source) {sl : List D}
    (hsl : slicesAux o d.source d.cospans = .ok sl) : GoodSl o Q sl := by
  obtain ⟨sl', hsl', hok⟩ := checkD_slices hf hd
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hlen := (slicesAux_spec hsl).1
  have hreg : ∀ i, i ≤ d.cospans.length → Q (sl.getD (2 * i) default) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.mul_zero, slicesAux_head hsl]; exact hq
    | succ i ih =>
      intro hi
      have h1 := hok.fwd_ok i (by omega)
      have h2 := hok.bwd_ok i (by omega)
      have q1 := (H.qR _ _ _ (hok.reg_ok i (by omega)) h1).mp (ih (by omega))
      exact (H.qR _ _ _ (hok.reg_ok (i + 1) hi) h2).mpr q1
  intro s hs
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
  have e : sl[idx] = sl.getD idx default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  rw [e]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, idx = 2 * i ∨ idx = 2 * i + 1 := ⟨idx / 2, by omega⟩
  · exact ⟨hok.reg_ok i (by omega), hreg i (by omega)⟩
  · have h1 := hok.fwd_ok i (by omega)
    exact ⟨hc _ _ _ (hok.reg_ok i (by omega)) h1,
      (H.qR _ _ _ (hok.reg_ok i (by omega)) h1).mp (hreg i (by omega))⟩

theorem compS_map (H : CtxOK o φ ρ Q) (hf : FwdSound o) (hc : CodOK o) {x : DiagN D R}
    (hx : (succOps o).checkD x = .ok ()) (hq : Q x.source) {f g out : List (Cone R)}
    (h : compS o x f g = .ok out) :
    compS o (phiZ φ ρ x) (liftR ρ f) (liftR ρ g) = .ok (liftR ρ out) := by
  unfold compS at h ⊢
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  have hg := goodSl_of_check H hf hc hx hq hsl
  simp only [phiZ, slicesAux_mapC H _ _ _ hsl, List.length_map, segsOf_map, bind, Except.bind]
  dsimp only at h
  rcases hfs : segsOf 0 x.cospans.length f with _ | fs
  · simp [hfs, raise, bind, Except.bind] at h
  simp only [hfs, Option.map_some, List.length_map, pure, Except.pure, bind, Except.bind] at h ⊢
  rcases hgs : segsOf 0 fs.length g with _ | gs
  · simp [hgs, raise] at h
  simp only [hgs, Option.map_some] at h ⊢
  rcases hm : mergeSegs o sl x.cospans 0 fs gs with e | m
  · simp [hm] at h
  simp only [hm, Except.ok.injEq] at h
  subst h
  simp only [mergeSegs_map H hg _ _ _ _ _ hm, conesOf_map]

omit [Inhabited D] in
theorem liftR_inj (H : CtxOK o φ ρ Q) : ∀ r s : List (Cone R), liftR ρ r = liftR ρ s → r = s := by
  have hc : ∀ x y : Cospan R, cmap ρ x = cmap ρ y → x = y := fun x y h => by
    obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
    simp only [cmap, Cospan.mk.injEq] at h
    rw [H.injR _ _ h.1, H.injR _ _ h.2]
  have hb : ∀ x y : ConeBody R, bmap ρ x = bmap ρ y → x = y := fun x y h => by
    obtain ⟨s, t, r, g⟩ := x; obtain ⟨s', t', r', g'⟩ := y
    simp only [bmap, ConeBody.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [List.map_injective_iff.mpr hc h1, hc _ _ h2, List.map_injective_iff.mpr H.injR h3,
      List.map_injective_iff.mpr H.injR h4]
  refine List.map_injective_iff.mpr ?_
  intro x y h
  obtain ⟨i, b⟩ := x; obtain ⟨j, b'⟩ := y
  simp only [Cone.mk.injEq] at h
  rw [h.1, hb _ _ h.2]

/-- **The context operation one level up.** -/
theorem CtxOK.succ (H : CtxOK o φ ρ Q) (hf : FwdSound o) (hc : CodOK o) :
    CtxOK (succOps o) (phiZ φ ρ) (liftR ρ) (fun x => Q x.source) where
  fwd r x y h := by
    change (do let cs ← spliceFwd o 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [succOps, phiZ, spliceFwd_map o ρ r 0 _ _ hcs, bind, Except.bind, pure,
      Except.pure]
  bwd r x y h := by
    change (do let cs ← spliceBwd o 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [succOps, phiZ, spliceBwd_map o ρ r 0 _ _ hcs, bind, Except.bind, pure,
      Except.pure]
  checkR r x y hx hq h := by
    obtain ⟨sl, hsl, hcs, hcc, hy⟩ := checkR_parts h
    have hg := goodSl_of_check H hf hc hx hq hsl
    rw [hy]
    exact checkR_of_parts (d := phiZ φ ρ x) (slicesAux_mapC H _ _ _ hsl)
      (spliceFwd_map o ρ r 0 _ _ hcs) (checkCones_map H hg 0 r hcc)
  checkD x hx hq := checkD_map H.checkR H.qR H.bwd H.checkD hx hq
  qR r x y _ h := by
    obtain ⟨-, -, -, -, hy⟩ := checkR_parts h
    rw [hy]
  comp x f g h hx hq hc' := compS_map H hf hc hx hq hc'
  injR := liftR_inj H
  idR := rfl

end Map

/-! ## Merges in a wider context

A merge only reads the slices and cospans it reaches. So it is unchanged when the slices and
cospans are embedded at an offset `k` in longer lists (`mergeSegs_reindex`), and kept segments on
either side pass through (`mergeSegs_keeps`, `mergeSegs_append_keeps`). -/

section Reindex

variable {D R : Type} {o : LevelOps D R}

theorem nthE_reindex {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a) {e i : Nat} {a : D}
    (h : nthE e sl i = .ok a) : nthE e sl' (2 * k + i) = .ok a := by
  simp [nthE, hA _ _ (nthE_ok h)]

theorem segSing_go_reindex {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a) {q : Nat} {gs : R} :
    ∀ (ss : List R) (u : Nat) (out : List R), segSing.go o sl q gs u ss = .ok out →
      segSing.go o sl' (k + q) gs u ss = .ok out
  | [], u, out, h => h
  | s :: ss, u, out, h => by
    simp only [segSing.go] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hy' := nthE_reindex hA hy
    rw [show 2 * k + (2 * (q + u) + 1) = 2 * (k + q + u) + 1 by omega] at hy'
    simp only [segSing.go, hy', hx, segSing_go_reindex hA ss (u + 1) rest hrest, bind,
      Except.bind, pure, Except.pure]

theorem blockSing_reindex {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a) :
    ∀ (fs : List (Seg R)) (q : Nat) (gss out : List R), blockSing o sl q fs gss = .ok out →
      blockSing o sl' (k + q) fs gss = .ok out
  | [], q, gss, out, h => by
    match gss, h with
    | [], h => exact h
    | _ :: _, h => simp [blockSing, raise] at h
  | f :: fs, q, gss, out, h => by
    match gss, h with
    | [], h => simp [blockSing, raise] at h
    | g :: gss, h =>
      simp only [blockSing] at h
      obtain ⟨a, ha, h⟩ := bind_ok.mp h
      obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have ha' : segSing o sl' (k + q) g f = .ok a := by
        cases f with
        | keep => exact ha
        | cone b => exact segSing_go_reindex hA b.sing 0 a ha
      have := blockSing_reindex hA fs (q + f.width) gss rest hrest
      rw [← Nat.add_assoc] at this
      simp only [blockSing, ha', this, bind, Except.bind, pure, Except.pure]

theorem regsOf_reindex1 {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a) (p : Nat) :
    ∀ (j : Nat) (c : Cospan R) (s : R) (out : List R), regsOf o sl p j [c] [s] = .ok out →
      regsOf o sl' (k + p) j [c] [s] = .ok out
  | j, c, s, out, h => by
    simp only [regsOf] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨y', hy', h⟩ := bind_ok.mp h
    obtain ⟨b, hb, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have e1 := nthE_reindex hA hy
    have e2 := nthE_reindex hA hy'
    rw [show 2 * k + 2 * (p + j) = 2 * (k + p + j) by omega] at e1
    rw [show 2 * k + 2 * (p + j + 1) = 2 * (k + p + j + 1) by omega] at e2
    simp only [regsOf, e1, e2, ha, hb, bind, Except.bind, pure, Except.pure]

theorem regsOf_reindex {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a) (p : Nat) :
    ∀ (j : Nat) (cs : List (Cospan R)) (ss out : List R), regsOf o sl p j cs ss = .ok out →
      regsOf o sl' (k + p) j cs ss = .ok out
  | j, c :: cs, s :: ss, out, h => by
    by_cases hn : cs = [] ∧ ss = []
    · obtain ⟨rfl, rfl⟩ := hn
      exact regsOf_reindex1 hA p j c s out h
    have hn' : cs = [] → ss = [] → False := fun a b => hn ⟨a, b⟩
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn'] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have e1 := nthE_reindex hA hy
    rw [show 2 * k + 2 * (p + j) = 2 * (k + p + j) by omega] at e1
    rw [regsOf.eq_2 _ _ _ _ _ _ _ _ hn']
    simp only [e1, ha, regsOf_reindex hA p (j + 1) cs ss rest hrest, bind, Except.bind, pure,
      Except.pure]
  | j, [], _, out, h => by simp [regsOf, raise] at h
  | j, _ :: _, [], out, h => by simp [regsOf, raise] at h

theorem segsWidth_take_le (fs : List (Seg R)) (l : Nat) :
    segsWidth (fs.take l) ≤ segsWidth fs := by
  have := segsWidth_append (fs.take l) (fs.drop l)
  rw [List.take_append_drop] at this
  omega

theorem segsWidth_take_drop (fs : List (Seg R)) (l : Nat) :
    segsWidth (fs.take l) + segsWidth (fs.drop l) = segsWidth fs := by
  have := segsWidth_append (fs.take l) (fs.drop l)
  rw [List.take_append_drop] at this
  omega

/-- **Merges in a wider context.** -/
theorem mergeSegs_reindex {sl sl' : List D} {k : Nat}
    (hA : ∀ i a, nth? sl i = some a → nth? sl' (2 * k + i) = some a)
    {pre cs post : List (Cospan R)} (hpre : pre.length = k) :
    ∀ (p : Nat) (fs gs out : List (Seg R)), p + segsWidth fs ≤ cs.length →
      mergeSegs o sl cs p fs gs = .ok out →
      mergeSegs o sl' (pre ++ cs ++ post) (k + p) fs gs = .ok out
  | p, [], [], out, _, h => h
  | p, f :: fs, .keep :: gs, out, hw, h => by
    simp only [mergeSegs] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := mergeSegs_reindex hA (post := post) hpre (p + f.width) fs gs rest
      (by simp only [segsWidth] at hw; omega) hrest
    rw [← Nat.add_assoc] at this
    simp only [mergeSegs, this, bind, Except.bind, pure, Except.pure]
  | p, fs, .cone b :: gs, out, hw, h => by
    obtain ⟨hl, sing, reg, rest, hb, hreg, hr, rfl⟩ := mergeSegs_cone_iff.mp h
    have hw1 := segsWidth_take_le fs b.source.length
    have hsrc : ((pre ++ cs ++ post).drop (k + p)).take (segsWidth (fs.take b.source.length)) =
        (cs.drop p).take (segsWidth (fs.take b.source.length)) := by
      rw [List.append_assoc, ← hpre, List.drop_length_add_append,
        List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    refine mergeSegs_cone_iff.mpr ⟨hl, sing, reg, rest, blockSing_reindex hA _ _ _ _ hb, ?_, ?_, ?_⟩
    · rw [hsrc]
      split
      · rename_i h0; simpa [h0] using hreg
      · rename_i h0; simp only [h0, ↓reduceIte] at hreg; exact regsOf_reindex hA p 0 _ _ _ hreg
    · have := mergeSegs_reindex hA (post := post) hpre _ _ gs rest
        (by have := segsWidth_take_drop fs b.source.length; omega) hr
      rw [← Nat.add_assoc] at this
      exact this
    · rw [hsrc]
  | p, _ :: _, [], out, _, h => by simp [mergeSegs, raise] at h
  | p, [], .keep :: _, out, _, h => by simp [mergeSegs, raise] at h

theorem mergeSegs_keeps {sl : List D} {cs : List (Cospan R)} :
    ∀ (n p : Nat) (fs gs out : List (Seg R)), mergeSegs o sl cs (p + n) fs gs = .ok out →
      mergeSegs o sl cs p (List.replicate n .keep ++ fs) (List.replicate n .keep ++ gs) =
        .ok (List.replicate n .keep ++ out)
  | 0, p, fs, gs, out, h => by simpa using h
  | n + 1, p, fs, gs, out, h => by
    have := mergeSegs_keeps n (p + 1) fs gs out (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact h)
    simp only [List.replicate_succ, List.cons_append, mergeSegs, Seg.width, this, bind,
      Except.bind, pure, Except.pure]

theorem mergeSegs_append_keeps {sl : List D} {cs : List (Cospan R)} (n : Nat) :
    ∀ (p : Nat) (fs gs out : List (Seg R)), mergeSegs o sl cs p fs gs = .ok out →
      mergeSegs o sl cs p (fs ++ List.replicate n .keep) (gs ++ List.replicate n .keep) =
        .ok (out ++ List.replicate n .keep)
  | p, [], [], out, h => by
    simp only [mergeSegs, Except.ok.injEq] at h; subst h
    simpa using mergeSegs_keeps n p [] [] [] (by simp [mergeSegs])
  | p, f :: fs, .keep :: gs, out, h => by
    simp only [mergeSegs] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.cons_append, mergeSegs,
      mergeSegs_append_keeps n (p + f.width) fs gs rest hrest, bind, Except.bind, pure, Except.pure]
  | p, fs, .cone b :: gs, out, h => by
    obtain ⟨hl, sing, reg, rest, hb, hreg, hr, rfl⟩ := mergeSegs_cone_iff.mp h
    have ht : (fs ++ List.replicate n (Seg.keep : Seg R)).take b.source.length = fs.take b.source.length :=
      List.take_append_of_le_length hl
    have hd : (fs ++ List.replicate n (Seg.keep : Seg R)).drop b.source.length =
        fs.drop b.source.length ++ List.replicate n .keep := List.drop_append_of_le_length hl
    rw [List.cons_append]
    refine mergeSegs_cone_iff.mpr ⟨by simp; omega, sing, reg, rest ++ List.replicate n .keep,
      by rw [ht]; exact hb, by rw [ht]; exact hreg, ?_, by rw [ht]; rfl⟩
    rw [ht, hd]
    exact mergeSegs_append_keeps n _ _ gs rest hr
  | p, _ :: _, [], out, h => by simp [mergeSegs, raise] at h
  | p, [], .keep :: _, out, h => by simp [mergeSegs, raise] at h

theorem conesOf_add (k : Nat) : ∀ (p : Nat) (m : List (Seg R)),
    conesOf (p + k) m = shiftC k (conesOf p m)
  | _, [] => rfl
  | p, .keep :: m => by
    show conesOf (p + k + 1) m = shiftC k (conesOf (p + 1) m)
    rw [← conesOf_add k (p + 1) m, Nat.add_right_comm]
  | p, .cone b :: m => by
    show ⟨p + k, b⟩ :: conesOf (p + k + b.source.length) m =
      shiftC k (⟨p, b⟩ :: conesOf (p + b.source.length) m)
    rw [shiftC_cons, ← conesOf_add k (p + b.source.length) m, Nat.add_right_comm]

theorem conesOf_keeps : ∀ (n p : Nat) (m : List (Seg R)),
    conesOf p (List.replicate n (Seg.keep : Seg R) ++ m) = conesOf (p + n) m
  | 0, _, _ => rfl
  | n + 1, p, m => by
    rw [List.replicate_succ, List.cons_append]
    show conesOf (p + 1) _ = _
    rw [conesOf_keeps n (p + 1) m, Nat.add_assoc, Nat.add_comm 1 n]

theorem conesOf_append_keeps (n : Nat) : ∀ (p : Nat) (m : List (Seg R)),
    conesOf p (m ++ List.replicate n (Seg.keep : Seg R)) = conesOf p m
  | p, [] => by
    rw [List.nil_append, ← List.append_nil (List.replicate n _), conesOf_keeps]
    rfl
  | p, .keep :: m => conesOf_append_keeps n (p + 1) m
  | p, .cone b :: m => by
    show (⟨p, b⟩ :: conesOf (p + b.source.length) (m ++ _)) = _
    rw [conesOf_append_keeps n]
    rfl

theorem nth?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat), nth? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth?_eq_getElem? l i

variable [Inhabited D]

/-- **Composites with a context on the left**: the cones move up. -/
theorem compS_prepend {w x : DiagN D R} (hq : walkEnd o w.source w.cospans = .ok x.source)
    {f g out : List (Cone R)} (h : compS o x f g = .ok out) :
    compS o ⟨w.source, w.cospans ++ x.cospans⟩ (shiftC w.cospans.length f)
      (shiftC w.cospans.length g) = .ok (shiftC w.cospans.length out) := by
  unfold compS at h ⊢
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  dsimp only at h ⊢
  obtain ⟨slw, hslw, hlast⟩ := slicesAux_ok_of_walkEnd o hq
  have hsl' := slicesAux_append o hslw hlast hsl
  have hlw := (slicesAux_spec hslw).1
  have hhead := slicesAux_head hsl
  have hA : ∀ i a, nth? sl i = some a → nth? (slw ++ sl.tail) (2 * w.cospans.length + i) = some a := by
    intro i a hi
    rw [nth?_eq_getElem?] at hi ⊢
    cases i with
    | zero =>
      have hl0 := (slicesAux_spec hsl).1
      rw [List.getElem?_append_left (by omega), Nat.add_zero]
      rw [List.getLast?_eq_getElem?, hlw, show 2 * w.cospans.length + 1 - 1 = 2 * w.cospans.length
        by omega] at hlast
      rw [hlast]
      rw [List.getElem?_eq_some_iff] at hi
      obtain ⟨h0, rfl⟩ := hi
      rw [← hhead, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    | succ i =>
      rw [List.getElem?_append_right (by omega), show 2 * w.cospans.length + (i + 1) - slw.length = i
        by omega, List.getElem?_tail]
      exact hi
  rcases hfs : segsOf 0 x.cospans.length f with _ | fs
  · simp [hfs, raise, bind, Except.bind] at h
  simp only [hfs, pure, Except.pure, bind, Except.bind] at h
  rcases hgs : segsOf 0 fs.length g with _ | gs
  · simp [hgs, raise] at h
  simp only [hgs] at h
  rcases hm : mergeSegs o sl x.cospans 0 fs gs with e | m
  · simp [hm] at h
  simp only [hm, Except.ok.injEq] at h
  subst h
  have hw := segsOf_width hfs
  have hm' := mergeSegs_reindex hA (pre := w.cospans) (post := []) rfl 0 fs gs m (by omega) hm
  rw [List.append_nil] at hm'
  have hk := mergeSegs_keeps (sl := slw ++ sl.tail) (cs := w.cospans ++ x.cospans)
    w.cospans.length 0 fs gs m (by rw [Nat.zero_add]; exact hm')
  simp only [hsl', List.length_append, segsOf_prepend, hfs, Option.map_some, List.length_append,
    List.length_replicate, hgs, bind, Except.bind, pure, Except.pure]
  simp only [hk, conesOf_keeps, Nat.zero_add]
  rw [← conesOf_add, Nat.zero_add]

/-- **Composites with a context on the right** are unchanged. -/
theorem compS_append {x w : DiagN D R} (hq : walkEnd o x.source x.cospans = .ok w.source)
    {slw : List D} (hslw : slicesAux o w.source w.cospans = .ok slw)
    {f g out : List (Cone R)} (h : compS o x f g = .ok out) :
    compS o ⟨x.source, x.cospans ++ w.cospans⟩ f g = .ok out := by
  unfold compS at h ⊢
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  dsimp only at h ⊢
  have hlast : sl.getLast? = some w.source := by
    have := slicesAux_getLast o x.source x.cospans
    rw [hq, hsl] at this; simpa [Except.map] using this
  have hsl' := slicesAux_append o hsl hlast hslw
  have hA : ∀ i a, nth? sl i = some a → nth? (sl ++ slw.tail) (2 * 0 + i) = some a := by
    intro i a hi
    rw [nth?_eq_getElem?] at hi ⊢
    rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  rcases hfs : segsOf 0 x.cospans.length f with _ | fs
  · simp [hfs, raise, bind, Except.bind] at h
  simp only [hfs, pure, Except.pure, bind, Except.bind] at h
  rcases hgs : segsOf 0 fs.length g with _ | gs
  · simp [hgs, raise] at h
  simp only [hgs] at h
  rcases hm : mergeSegs o sl x.cospans 0 fs gs with e | m
  · simp [hm] at h
  simp only [hm, Except.ok.injEq] at h
  subst h
  have hw := segsOf_width hfs
  have hm' := mergeSegs_reindex hA (pre := []) (post := w.cospans) rfl 0 fs gs m (by omega) hm
  rw [List.nil_append] at hm'
  have hk := mergeSegs_append_keeps w.cospans.length 0 fs gs m hm'
  simp only [hsl', List.length_append, segsOf_append _ f 0 _ fs hfs, List.length_append,
    List.length_replicate, segsOf_append _ g 0 _ gs hgs, bind, Except.bind, pure, Except.pure]
  simp only [hk, conesOf_append_keeps]

end Reindex

/-! ## Whiskering one level up -/

section Base

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

theorem shiftC_inj (k : Nat) : ∀ r s : List (Cone R), shiftC k r = shiftC k s → r = s := by
  refine List.map_injective_iff.mpr ?_
  intro x y h
  obtain ⟨i, b⟩ := x; obtain ⟨j, b'⟩ := y
  simp only [Cone.mk.injEq] at h
  rw [Nat.add_right_cancel h.1, h.2]

/-- **Left whiskering by `w` is a context operation**: compose with `w` and move the cones up. -/
theorem ctxOK_left (hf : FwdSound o) {w : DiagN D R} (hw : (succOps o).checkD w = .ok ()) :
    CtxOK (succOps o) (fun x => ⟨w.source, w.cospans ++ x.cospans⟩) (shiftC w.cospans.length)
      (fun x => walkEnd o w.source w.cospans = .ok x.source) where
  fwd r x y h := by
    change (do let cs ← spliceFwd o 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [succOps, spliceFwd_prepend o hcs w.cospans, bind, Except.bind, pure, Except.pure]
  bwd r x y h := bwd_prepend h w.source w.cospans
  checkR r x y _ hq h := checkR_prepend h hq
  checkD x hx hq := checkD_append hf hw hq hx
  qR r x y _ h := by
    obtain ⟨-, -, -, -, hy⟩ := checkR_parts h
    rw [hy]
  comp x f g h _ hq hc := compS_prepend hq hc
  injR := shiftC_inj _
  idR := rfl

/-- **Right whiskering by `w` is a context operation**: compose with `w`, cones unchanged. -/
theorem ctxOK_right (hf : FwdSound o) (hb : BwdComplete o) {w : DiagN D R}
    (hw : (succOps o).checkD w = .ok ()) :
    CtxOK (succOps o) (fun x => ⟨x.source, x.cospans ++ w.cospans⟩) (fun r => r)
      (fun x => walkEnd o x.source x.cospans = .ok w.source) where
  fwd r x y h := by
    change (do let cs ← spliceFwd o 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [succOps, spliceFwd_append o r 0 _ w.cospans _ hcs, bind, Except.bind, pure,
      Except.pure]
  bwd r x y h := by
    have := bwd_append h w.cospans
    change (do let cs ← spliceBwd o 0 r x.cospans; pure { x with cospans := cs }) = _ at h
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact this
  checkR r x y _ hq h := by
    obtain ⟨slw, hslw, -⟩ := checkD_slices hf hw
    obtain ⟨-, -, -, -, hy⟩ := checkR_parts h
    have e : y.source = x.source := by rw [hy]
    rw [e]
    exact checkR_append h hq hslw
  checkD x hx hq := checkD_append hf hx hq hw
  qR r x y _ h := by
    rw [walkEnd_checkR hf hb h]
  comp x f g h _ hq hc := by
    obtain ⟨slw, hslw, -⟩ := checkD_slices hf hw
    exact compS_append hq hslw hc
  injR _ _ h := h
  idR := rfl

end Base

end Diagram.Typing
