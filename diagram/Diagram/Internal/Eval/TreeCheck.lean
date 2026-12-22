module

public import Diagram.Internal.Eval.Window
public import Diagram.Typing.CheckWhisker
public import Diagram.Typing.ConeSpec
public import Diagram.Typing.CheckExt
public import Diagram.Typing.Tensor
public import Diagram.Typing.WhiskChecks

/-!
# Diagram.Internal.Eval.TreeCheck — codes of typed event lists and trees pass the checker

The code of an event typed on a checked word is the atomic cone of its generator whiskered by
the words on its two sides. The atomic cone is checked when compiled (`atom2_check`); whiskering
keeps it checked (`check_whiskerRight0_one`, `check_whiskerLeft0_one`); so the one-cospan
diagram checks, and its target is the word after the event (`ev_check`, by `slices_heights`).
Composites of checked diagrams are checked (`Diag.comp_ok`), so the code of every typed event list
checks (`seq_check`), and so does the code of every typed formation tree (`FTree.OK.check`).

The points of the word are read through their generator ids only, so two decidable checks on the
presentation are needed: generators with the same id are equal (`GenIdsUnique`), and the declared
source of every 2-generator starts at a positive point (`SrcPos`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing

variable {P : CheckedPres}

/-! ## Presentation checks -/

/-- Generators of the signature with the same id are equal. -/
def GenIdsUnique (P : CheckedPres) : Prop :=
  ∀ e ∈ P.sig.gens, ∀ e' ∈ P.sig.gens, e.gen.id = e'.gen.id → e.gen = e'.gen

/-- Decide `GenIdsUnique`. -/
def genIdsUniqueB (P : CheckedPres) : Bool :=
  P.sig.gens.all fun e => P.sig.gens.all fun e' => !(e.gen.id == e'.gen.id) || e.gen == e'.gen

theorem genIdsUnique_of_genIdsUniqueB (h : genIdsUniqueB P = true) : GenIdsUnique P := by
  intro e he e' he' hid
  simp only [genIdsUniqueB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at h
  exact (h e he e' he').resolve_left (not_not.mpr hid)

/-- The declared source of every 2-generator starts at a positive point. -/
def SrcPos (P : CheckedPres) : Prop :=
  ∀ i s t, bd2 P .cell i = some (s, t) → s.src.ori = .pos

/-- Decide `SrcPos` (declarations beyond the list have no boundary). -/
def srcPosB (P : CheckedPres) : Bool :=
  (List.range P.pres.gens.length).all fun i =>
    match bd2 P .cell i with
    | some (s, _) => decide (s.src.ori = .pos)
    | none => true

theorem srcPos_of_srcPosB (h : srcPosB P = true) : SrcPos P := by
  intro i s t hst
  by_cases hi : i < P.pres.gens.length
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hst, decide_eq_true_eq] at this
    exact this
  · rw [bd2_none P (by omega)] at hst
    cases hst

/-! ## Points -/

theorem checkD0_find {p : Cell0} (h : (ops0 P.sig).checkD p = .ok ()) :
    ∃ e ∈ P.sig.gens, e.gen = p.gen := by
  rcases he : P.sig.find? p.gen with _ | e
  · simp [ops0, findGen, he, bind, Except.bind, raise] at h
  · simp only [Signature.find?] at he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩

/-- Checked positive points with the same generator id are equal. -/
theorem pt_eq (hU : GenIdsUnique P) {p q : Cell0} (hp : (ops0 P.sig).checkD p = .ok ())
    (hq : (ops0 P.sig).checkD q = .ok ()) (hid : p.gen.id = q.gen.id) (hpo : p.ori = q.ori) :
    p = q := by
  obtain ⟨e, he, hp'⟩ := checkD0_find hp
  obtain ⟨e', he', hq'⟩ := checkD0_find hq
  rcases p with ⟨pg, po⟩
  rcases q with ⟨qg, qo⟩
  simp only at hp' hq' hid hpo ⊢
  subst hp' hq' hpo
  rw [hU e he e' he' hid]

/-- The walk of a word of letters from a point with id `a` ends at the point with id the end of
the word, and positive points stay positive. -/
theorem walkEnd_letters : ∀ {w : Word} {r p : Cell0} {b : Nat},
    walkEnd (ops0 P.sig) r w = .ok p → wEnd P r.gen.id w = some b → r.ori = .pos →
    p.gen.id = b ∧ p.ori = .pos
  | [], r, p, b, h, hw, hr => by
    simp only [walkEnd, Except.ok.injEq] at h
    simp only [wEnd, Option.some.injEq] at hw
    subst h hw
    exact ⟨rfl, hr⟩
  | c :: w, r, p, b, h, hw, hr => by
    simp only [wEnd] at hw
    rcases hl : letter? P r.gen.id c with _ | L
    · rw [hl] at hw; cases hw
    rw [hl, Option.bind_some] at hw
    simp only [walkEnd] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    rcases letter?_inv P hl with ⟨hc, rfl⟩ | ⟨x, g, l, y, l', hc, hx, rfl⟩
    · rcases c with ⟨f, bb⟩
      simp only at hc
      obtain ⟨rfl, rfl⟩ := hc
      have e1 : s = r := (Except.ok.inj hs).symm
      have e2 : r' = s := (Except.ok.inj hr').symm
      subst e1 e2
      exact walkEnd_letters h hw hr
    · rcases c with ⟨f, bb⟩
      simp only at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hy : y.ori = .pos := by
        simp only [letter?] at hl
        split_ifs at hl with hh
        exact hh.2.2.1
      have e2 : y = r' := by
        simp only [ops0] at hr'
        split_ifs at hr' with h1
        · exact Except.ok.inj hr'
        · cases hr'
      subst e2
      exact walkEnd_letters h hw hy

/-! ## The atomic cone of a 2-generator -/

/-- **The atomic cone of a 2-generator is checked** on its declared source. -/
theorem atom2_check {i : Nat} {s t : Diag 1} {c : Cospan (Rew 1)}
    (hb : bd2 P .cell i = some (s, t)) (ha : atom2 P i = some c) :
    (Diag.mk s [c]).check P.sig = .ok () := by
  unfold atom2 at ha
  split at ha
  · rename_i d hgc
    split at ha
    · rename_i D hD
      split at ha
      · rename_i c' hc'
        obtain rfl := Option.some.inj ha
        obtain ⟨decl, s₀, s₁, hdecl, hd, hext⟩ := cones_spec P hgc
        rcases compileDecl_inv hd with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ |
            ⟨n, s', t', e, rows, d', hbd, -, hc, rfl, h0⟩
        · obtain rfl := Option.some.inj h0
          simp [asDim] at hD
        · cases h0
        · obtain rfl := Option.some.inj h0
          simp only [asDim] at hD
          split at hD
          · rename_i hn
            obtain rfl : n = 1 := by omega
            obtain rfl := Option.some.inj hD
            rcases decl with ⟨name, k, bd⟩
            simp only at hbd
            subst hbd
            simp only [bd2, hdecl] at hb
            split_ifs at hb
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
            obtain ⟨-, ⟨ls, lt, fwd, bwd, -, -, rfl⟩, hck, -⟩ := compileCell_inv hc
            have e1 : c' = ⟨fwd, bwd⟩ := by
              have : [(⟨fwd, bwd⟩ : Cospan (Rew 1))] = [c'] := hc'
              simpa using this.symm
            subst e1
            exact check_ext hext hck
          · cases hD
      · cases ha
    · cases ha
  · cases ha

/-! ## One event -/

theorem checkD1_pt {p : Cell0} {w : Word}
    (h : (succOps (ops0 P.sig)).checkD ⟨p, w⟩ = .ok ()) : (ops0 P.sig).checkD p = .ok () := by
  change (do (ops0 P.sig).checkD p; walkCheck (ops0 P.sig) 0 p w) = Except.ok () at h
  obtain ⟨⟨⟩, hu, -⟩ := bind_ok.mp h
  exact hu

/-- The target of a one-cospan code is its last slice. -/
theorem tgt_one {X : Diag 1} {c : Cospan (Rew 1)} {sl : List (Diag 1)}
    (h : slicesAux (ops P.sig 1) X [c] = .ok sl) :
    ∃ W, sl[2]? = some W ∧ (Diag.mk X [c]).tgt P.sig = .ok W := by
  have h0 := h
  simp only [slicesAux] at h
  obtain ⟨S, hS, h⟩ := bind_ok.mp h
  obtain ⟨X', hX', h⟩ := bind_ok.mp h
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨X', rfl, ?_⟩
  simp only [Diag.tgt, Diag.slices]
  erw [h0]
  rfl

/-- **The code of a typed event checks**, on a checked word whose source point is positive, and
its target is the word after the event. The code is the atomic cone of the generator whiskered
by the words on its two sides. -/
theorem ev_check (hU : GenIdsUnique P) (hS : SrcPos P) (hA : AtomBdry P) (hC : AtomCone P)
    {a b : Nat} {X : Diag 1} {e : Event} {c : Cospan (Rew 1)} (hX : X.check P.sig = .ok ())
    (ha : X.src.gen.id = a) (hpos : X.src.ori = .pos) (he : evOK P a b X.cospans e)
    (hc : evCode P e = some c) :
    (Diag.mk X [c]).check P.sig = .ok () ∧
      (Diag.mk X [c]).tgt P.sig = .ok (Diag.mk X.src (evApply P X.cospans e)) := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  let _ := Diagram.Internal.instInhabitedDiag 1
  rcases e with ⟨k, i⟩
  obtain ⟨s, t, x, y, hst, hx, hsx, -, -, hblk, -, hk⟩ := he
  simp only [evCode] at hc
  rcases hc₀ : atom2 P i with _ | c₀
  · rw [hc₀] at hc; cases hc
  rw [hc₀, Option.map_some] at hc
  obtain rfl := Option.some.inj hc
  simp only at hx hblk hk
  -- the three blocks of the word
  set u := X.cospans.take k with hu
  set v := X.cospans.drop (k + s.cospans.length) with hv
  have hsplit : X.cospans = u ++ (s.cospans ++ v) := by
    have h1 := List.take_append_drop s.cospans.length (X.cospans.drop k)
    rw [hblk, List.drop_drop] at h1
    rw [hu, hv, h1]
    exact (List.take_append_drop _ _).symm
  have hul : u.length = k := by rw [hu, List.length_take]; omega
  have hX1 : (succOps (ops0 P.sig)).checkD ⟨X.src, u ++ (s.cospans ++ v)⟩ = .ok () := by
    rw [← hsplit]; exact hX
  obtain ⟨hUc, p, hp, hrest⟩ := checkD_split (o := ops0 P.sig) (fwdSound_ops P.sig 0) hX1
  obtain ⟨hsc, q, hq, hVc⟩ := checkD_split (o := ops0 P.sig) (fwdSound_ops P.sig 0) hrest
  -- the point at the event is the start point of the declared source
  have hA0 := atom2_check hst hc₀
  have hs0 : s.check P.sig = .ok () := check_src hA0
  obtain ⟨hpid, hpo⟩ := walkEnd_letters (P := P) hp (by rw [ha]; exact hx) hpos
  have hps : p = s.src := pt_eq hU (checkD1_pt hrest) (checkD1_pt (w := s.cospans) hs0)
    (hpid.trans hsx.symm) (hpo.trans (hS i s t hst).symm)
  have hs_eq : s = Diag.mk (show Diag 0 from p) s.cospans := by rw [hps]; rfl
  -- whiskering the atomic cone
  have hV : (Diag.mk (show Diag 0 from q) v).check P.sig = .ok () := hVc
  have hUc' : (Diag.mk X.src u).check P.sig = .ok () := hUc
  have hR := check_whiskerRight0_one (w := Diag.mk (show Diag 0 from q) v) hV hA0 (by
    show s.tgt P.sig = _
    rw [Diag.tgt_eq_walkEnd, hs_eq]
    exact hq)
  have hL := check_whiskerLeft0_one (w := Diag.mk X.src u) hUc' hR (by
    rw [Diag.tgt_eq_walkEnd]
    show walkEnd (ops0 P.sig) X.src u = .ok s.src
    rw [← hps]; exact hp)
  have heq : Diag.whiskerLeft0 (Diag.mk X.src u) 1 (Diag.whiskerRight0 (Diag.mk (show Diag 0 from q) v) 1
      (Diag.mk s [c₀])) = Diag.mk X [Cospan.shift 1 [k] c₀] := by
    show Diag.mk (Diag.mk X.src (u ++ (s.cospans ++ v))) [Cospan.shift 1 (innerOffset u.length 0) c₀] = _
    rw [← hsplit, hul]
    rfl
  rw [heq] at hL
  refine ⟨hL, ?_⟩
  -- the target
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hL
  have hsl' : slicesAux (ops P.sig 1) X [Cospan.shift 1 [k] c₀] = .ok sl := hsl
  obtain ⟨W, hW, ht⟩ := tgt_one (P := P) hsl'
  have hcode : heightsCode P [[(k, i)]] = some [Cospan.shift 1 [k] c₀] := by
    simp [heightsCode, heightCode_single P (e := (k, i)) hst, evCode, hc₀]
  have hWc := slices_heights hA hC hsl' hcode 1 W hW
  have hlen : sl.length = 3 := by have := (slicesAux_spec hsl').1; simpa using this
  have hsrc := slices_source (o := ops P.sig 0) hsl' 2 (show 2 < sl.length by rw [hlen]; decide)
  have hW2 : sl.getD 2 default = W := by rw [List.getD_eq_getElem?_getD, hW]; rfl
  have hWs : W.src = X.src := by rw [← hW2]; exact hsrc
  rw [ht]
  congr 1
  show W = Diag.mk X.src (evApply P X.cospans (k, i))
  rw [← hWs]
  have : evApply P X.cospans (k, i) = W.cospans := by
    rw [hWc]; simp [seqApply, flat]
  rw [this]
  rfl

/-! ## Event lists and trees -/

/-- **The code of a typed event list checks** on a checked word whose source point is positive,
with the word after the events as its target. -/
theorem seq_check (hU : GenIdsUnique P) (hS : SrcPos P) (hA : AtomBdry P) (hC : AtomCone P)
    {a b : Nat} : ∀ {es : List Event} {X : Diag 1} {cs : List (Cospan (Rew 1))},
    X.check P.sig = .ok () → X.src.gen.id = a → X.src.ori = .pos → seqOK P a b X.cospans es →
    seqCode P es = some cs →
    (Diag.mk X cs).check P.sig = .ok () ∧
      (Diag.mk X cs).tgt P.sig = .ok (Diag.mk X.src (seqApply P X.cospans es))
  | [], X, cs, hX, _, _, _, hc => by
    simp only [seqCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at hc
    subst hc
    refine ⟨?_, ?_⟩
    · change (do (ops P.sig 1).checkD X; walkCheck (ops P.sig 1) 0 X []) = Except.ok ()
      rw [show (ops P.sig 1).checkD X = .ok () from hX]
      rfl
    · simp only [Diag.tgt, Diag.slices]
      change (do let sl ← slicesAux (ops P.sig 1) X []; _) = _
      simp only [slicesAux, seqApply]
      rfl
  | e :: es, X, cs, hX, ha, hpos, hok, hc => by
    simp only [seqCode, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hc
    rcases hce : evCode P e with _ | c
    · rw [hce] at hc; cases hc
    rw [hce, Option.bind_some] at hc
    rcases hcs : List.mapM (evCode P) es with _ | cs'
    · rw [hcs] at hc; cases hc
    rw [hcs, Option.bind_some, Option.some.injEq] at hc
    subst hc
    obtain ⟨h1, ht1⟩ := ev_check hU hS hA hC hX ha hpos hok.1 hce
    have hX' : (Diag.mk X.src (evApply P X.cospans e)).check P.sig = .ok () := check_tgt h1 ht1
    obtain ⟨h2, ht2⟩ := seq_check hU hS hA hC (X := Diag.mk X.src (evApply P X.cospans e))
      hX' ha hpos hok.2 hcs
    have := Diag.comp_ok (t := Diag.mk X.src (evApply P X.cospans e)) h1 h2 ht1
    refine ⟨this.1, this.2.trans ht2⟩

/-- **The code of a typed formation tree checks**, on a checked word whose source point is
positive, with its target word as target. -/
theorem FTree.OK.check (hU : GenIdsUnique P) (hS : SrcPos P) (hA : AtomBdry P) (hC : AtomCone P)
    {a b : Nat} {T : FTree} {w₁ w₂ : Word} (h : FTree.OK P a b T w₁ w₂)
    {cs : List (Cospan (Rew 1))} (hc : T.code P = some cs) {X : Diag 1}
    (hX : X.check P.sig = .ok ()) (hXw : X.cospans = w₁) (ha : X.src.gen.id = a)
    (hpos : X.src.ori = .pos) :
    (Diag.mk X cs).check P.sig = .ok () ∧ (Diag.mk X cs).tgt P.sig = .ok (Diag.mk X.src w₂) := by
  obtain ⟨hok, happ⟩ := h.seqOK
  rw [← hXw] at hok happ
  rw [← happ]
  exact seq_check hU hS hA hC hX ha hpos hok hc

/-! ## Whiskering along the 0-boundary, in every dimension -/

section Whisk

variable {sig : Signature} (w : Diag 1)

theorem whiskerRA_zero : ∀ (n : Nat) (d : Diag (n + 1)),
    whiskerRA 0 w (n + 1) d = Diag.whiskerRight0 w n d
  | 0, d => whiskerRA_base 0 w d
  | n + 1, d => by
    rw [whiskerRA_succ 0 w (by omega), whiskerRA_zero n d.src]
    rfl

theorem whiskerLA_zero : ∀ (n : Nat) (d : Diag (n + 1)),
    whiskerLA 0 w (n + 1) d = Diag.whiskerLeft0 w n d
  | 0, d => whiskerLA_base 0 w d
  | n + 1, d => by
    rw [whiskerLA_succ 0 w (by omega), whiskerLA_zero n d.src, show n + 1 - 0 - 1 = n by omega]
    rfl

theorem JRA_zero : ∀ (n : Nat) (d : Diag (n + 1)),
    JRA 0 sig w (n + 1) d ↔ (Diag.src1 n d).tgt sig = .ok w.src
  | 0, d => JRA_base 0 w d
  | n + 1, d => (JRA_succ 0 w (by omega) d).trans (JRA_zero n d.src)

theorem JLA_zero : ∀ (n : Nat) (d : Diag (n + 1)),
    JLA 0 sig w (n + 1) d ↔ w.tgt sig = .ok (Diag.src1 n d).src
  | 0, d => JLA_base 0 w d
  | n + 1, d => (JLA_succ 0 w (by omega) d).trans (JLA_zero n d.src)

end Whisk

/-- **Right whiskering along the 0-boundary keeps codes checked**, in every dimension, where the
1-dimensional source of the code ends where `w` starts. -/
theorem whiskerRight0_check {w : Diag 1} (hw : w.check P.sig = .ok ()) (n : Nat)
    {d : Diag (n + 1)} (hd : d.check P.sig = .ok ())
    (hj : (Diag.src1 n d).tgt P.sig = .ok w.src) :
    (Diag.whiskerRight0 w n d).check P.sig = .ok () := by
  rw [← whiskerRA_zero]
  exact (whiskChecks P 0 w hw n (Nat.zero_le _) d hd).2 ((JRA_zero w n d).mpr hj)

/-- **Left whiskering along the 0-boundary keeps codes checked**, in every dimension. -/
theorem whiskerLeft0_check {w : Diag 1} (hw : w.check P.sig = .ok ()) (n : Nat)
    {d : Diag (n + 1)} (hd : d.check P.sig = .ok ())
    (hj : w.tgt P.sig = .ok (Diag.src1 n d).src) :
    (Diag.whiskerLeft0 w n d).check P.sig = .ok () := by
  rw [← whiskerLA_zero]
  exact (whiskChecks P 0 w hw n (Nat.zero_le _) d hd).1 ((JLA_zero w n d).mpr hj)

/-- **Right whiskering preserves and reflects typing**, with no hypothesis on the check of the
whiskered code (K2's `localTyped_whiskerRight0`, with `whiskerRight0_check`). -/
theorem localTyped_whiskerRight0' (hL : LabelLawful P.sig) {w : Diag 1}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P 1 w) (n : Nat) {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hj : (Diag.src1 n d).tgt P.sig = .ok w.src) :
    LocalTyped P (n + 1) (Diag.whiskerRight0 w n d) ↔ LocalTyped P (n + 1) d :=
  localTyped_whiskerRight0 hL hw hwt n hd (whiskerRight0_check hw n hd hj) hj

/-- **Left whiskering preserves and reflects typing**, with no hypothesis on the check of the
whiskered code (K2's `localTyped_whiskerLeft0`, with `whiskerLeft0_check`). -/
theorem localTyped_whiskerLeft0' (hL : LabelLawful P.sig) {w : Diag 1}
    (hw : w.check P.sig = .ok ()) (hwt : LocalTyped P 1 w) (n : Nat) {d : Diag (n + 1)}
    (hd : d.check P.sig = .ok ()) (hj : w.tgt P.sig = .ok (Diag.src1 n d).src) :
    LocalTyped P (n + 1) (Diag.whiskerLeft0 w n d) ↔ LocalTyped P (n + 1) d :=
  localTyped_whiskerLeft0 hL hw hwt n hd (whiskerLeft0_check hw n hd hj) hj

end Diagram.Internal.Eval
