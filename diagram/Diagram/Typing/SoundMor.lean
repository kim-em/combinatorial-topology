module

public import Diagram.Typing.Sound
public import Diagram.Internal.CompCheck

/-!
# Diagram.Typing.SoundMor — decode soundness for rewrites, one level up

`morSound_succOps`: if the level below decodes checked objects and rewrites soundly
(`ObjSound`, `MorSound`), decodes identities to identities (`DecId`) and composites to
composites (`DecComp`), and the label level is `Lawful`, then the dense map `decZM` of every
checked sparse rewrite of the next level is a valid `ZMap` between the decoded endpoints.

The dense map has one body per target height. A `keep` segment gives an identity body: its
singular component is the decoded identity, and `Lawful` discharges its squares. A cone gives
its witnesses: the cone equations, decoded through `DecComp`, are HRV's `left`, `right`,
`inner` and `empty` conditions.

Positions: `segStart fs i` is the first source height of segment `i`. `seg_block` decomposes
a source height into a segment and an offset. `segMap_at` and `flatSing_at` look up the
singular map and the singular witnesses there. `segsOK_slices` describes the slices of the
codomain: at a segment boundary the regular slice is the domain's; at a `keep` segment the
singular slice is the domain's; at a cone it is the cone's target slice.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Theory.Normalize.Relative

variable {R : Type}

/-! ## Positions in a segment list -/

/-- First source height of segment `i`. -/
abbrev segStart (fs : List (Seg R)) (i : Nat) : Nat := segsWidth (fs.take i)

/-- The witnesses of one segment, with the identity on a `keep`. -/
def _root_.Diagram.Core.Seg.sings (idR : R) : Seg R → List R
  | .keep => [idR]
  | .cone b => b.sing

/-- The singular witnesses of a segment list, flattened. -/
def flatSing (idR : R) : List (Seg R) → List R
  | [] => []
  | s :: ss => s.sings idR ++ flatSing idR ss

theorem segStart_succ (fs : List (Seg R)) (i : Nat) (hi : i < fs.length) :
    segStart fs (i + 1) = segStart fs i + fs[i].width := by
  simp only [segStart]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, segsWidth_append]
  simp [segsWidth]

/-- Every source height lies in exactly one segment. -/
theorem seg_block : ∀ (fs : List (Seg R)) (j : Nat), j < segsWidth fs →
    ∃ i u, ∃ hi : i < fs.length, u < fs[i].width ∧ j = segStart fs i + u
  | [], j, h => by simp [segsWidth] at h
  | s :: ss, j, h => by
    simp only [segsWidth] at h
    by_cases hj : j < s.width
    · exact ⟨0, j, by simp, by simpa using hj, by simp [segStart, segsWidth]⟩
    · obtain ⟨i, u, hi, hu, e⟩ := seg_block ss (j - s.width) (by omega)
      refine ⟨i + 1, u, by simpa using hi, by simpa using hu, ?_⟩
      simp only [segStart, List.take_succ_cons, segsWidth] at e ⊢
      omega

theorem segMap_at (t : Nat) : ∀ (fs : List (Seg R)) (i u : Nat) (hi : i < fs.length),
    u < fs[i].width → (segMap t fs)[segStart fs i + u]? = some (t + i)
  | [], _, _, hi, _ => by simp at hi
  | s :: ss, 0, u, _, hu => by
    simp only [List.getElem_cons_zero] at hu
    simp only [segStart, List.take_zero, segsWidth, Nat.zero_add, segMap]
    rw [List.getElem?_append_left (by simpa using hu)]
    simp [hu]
  | s :: ss, i + 1, u, hi, hu => by
    have := segMap_at (t + 1) ss i u (by simpa using hi) (by simpa using hu)
    simp only [segStart, List.take_succ_cons, segsWidth, segMap] at this ⊢
    rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate,
      show s.width + segsWidth (ss.take i) + u - s.width = segsWidth (ss.take i) + u by omega, this]
    congr 1; omega

theorem flatSing_at (idR : R) : ∀ (fs : List (Seg R)),
    (∀ s ∈ fs, (s.sings idR).length = s.width) →
    ∀ (i u : Nat) (hi : i < fs.length), u < fs[i].width →
      (flatSing idR fs)[segStart fs i + u]? = (fs[i].sings idR)[u]?
  | [], _, _, _, hi, _ => by simp at hi
  | s :: ss, hw, 0, u, _, hu => by
    simp only [List.getElem_cons_zero] at hu ⊢
    rw [← hw s (by simp)] at hu
    simp [segStart, segsWidth, flatSing, List.getElem?_append_left hu]
  | s :: ss, hw, i + 1, u, hi, hu => by
    have := flatSing_at idR ss (fun s' h => hw s' (by simp [h])) i u (by simpa using hi)
      (by simpa using hu)
    simp only [segStart, List.take_succ_cons, segsWidth, flatSing, List.getElem_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by rw [hw s (by simp)]; omega), hw s (by simp),
      show s.width + segsWidth (ss.take i) + u - s.width = segsWidth (ss.take i) + u by omega, this]

/-- The dense bodies of a segment list, flattened: singular witnesses. -/
theorem flatMap_sing_expandSegs (idR : R) : ∀ (dom : List (Cospan R)) (s : List (Seg R)),
    segsWidth s ≤ dom.length →
    (expandSegs idR dom s).flatMap ConeBody.sing = flatSing idR s
  | _, [], _ => rfl
  | c :: dom, .keep :: s, hw => by
    have := flatMap_sing_expandSegs idR dom s (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, idBody, flatSing, Seg.sings, this]
  | [], .keep :: s, hw => by simp [segsWidth, Seg.width] at hw
  | dom, .cone b :: s, hw => by
    have := flatMap_sing_expandSegs idR (dom.drop b.source.length) s
      (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, flatSing, Seg.sings, this]

theorem take_expandSegs (idR : R) : ∀ (dom : List (Cospan R)) (s : List (Seg R)) (i : Nat),
    segsWidth s ≤ dom.length → (expandSegs idR dom s).take i = expandSegs idR dom (s.take i)
  | _, [], i, _ => by simp [expandSegs]
  | _, _ :: _, 0, _ => by simp [expandSegs]
  | c :: dom, .keep :: s, i + 1, hw => by
    have := take_expandSegs idR dom s i (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, this]
  | [], .keep :: s, _, hw => by simp [segsWidth, Seg.width] at hw
  | dom, .cone b :: s, i + 1, hw => by
    have := take_expandSegs idR (dom.drop b.source.length) s i
      (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, this]

theorem length_flatMap_source_expandSegs (idR : R) (dom : List (Cospan R)) (s : List (Seg R))
    (hw : segsWidth s ≤ dom.length) :
    ((expandSegs idR dom s).flatMap ConeBody.source).length = segsWidth s := by
  rw [← length_bodiesMap, (bodiesMap_expandSegs idR 0 dom s hw).1, length_segMap]

/-! ## Segments of a checked rewrite, by position -/

section Positions

variable {D : Type} {o : LevelOps D R}

theorem segsOK_at {sl : List D} {dcs : List (Cospan R)} {p : Nat} {fs : List (Seg R)}
    {E : List (Cospan R)} (h : SegsOK o sl dcs p fs E) : ∀ i (hi : i < fs.length),
    (fs[i] = .keep → dcs[p + segStart fs i]? = E[i]?) ∧
    (∀ b, fs[i] = .cone b → checkCone o sl ⟨p + segStart fs i, b⟩ = .ok () ∧
      E[i]? = some b.target ∧
      (dcs.drop (p + segStart fs i)).take b.source.length = b.source ∧
      p + segStart fs i + b.source.length ≤ dcs.length) := by
  induction h with
  | nil p => intro i hi; simp at hi
  | keep p c ss out hc _ ih =>
    intro i hi
    cases i with
    | zero => simpa [segStart, segsWidth] using hc
    | succ i =>
      have := ih i (by simpa using hi)
      simpa [segStart, segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using this
  | cone p b ss out e1 e2 e3 _ ih =>
    intro i hi
    cases i with
    | zero =>
      refine ⟨by simp, fun b' hb' => ?_⟩
      simp only [List.getElem_cons_zero, Seg.cone.injEq] at hb'
      subst hb'
      simpa [segStart, segsWidth] using ⟨e3, e2, e1⟩
    | succ i =>
      have := ih i (by simpa using hi)
      simpa [segStart, segsWidth, Seg.width, Nat.add_assoc] using this

variable [Inhabited D]

/-- **The slices of a codomain.**  For a checked rewrite with segments `fs` (from domain
position `p`, codomain position `j`): the regular slice of the codomain at each segment
boundary is the domain's; at a `keep` segment the singular slice is the domain's; at a cone
it is the cone's target slice. -/
theorem segsOK_slices (hf : FwdSound o) (hb : BwdComplete o) {sld sle : List D}
    {dcs ecs : List (Cospan R)} (hsd : SlSpec o sld dcs) (hse : SlSpec o sle ecs) {p : Nat}
    {fs : List (Seg R)} {E : List (Cospan R)} (h : SegsOK o sld dcs p fs E) :
    ∀ j, (ecs.drop j).take E.length = E →
      sle.getD (2 * j) default = sld.getD (2 * p) default →
      (∀ i, i ≤ fs.length →
        sle.getD (2 * (j + i)) default = sld.getD (2 * (p + segStart fs i)) default) ∧
      (∀ i (hi : i < fs.length),
        (fs[i] = .keep →
          sle.getD (2 * (j + i) + 1) default = sld.getD (2 * (p + segStart fs i) + 1) default) ∧
        (∀ b, fs[i] = .cone b → o.checkR b.target.fwd (sld.getD (2 * (p + segStart fs i)) default) =
          .ok (sle.getD (2 * (j + i) + 1) default))) := by
  induction h with
  | nil p =>
    intro j _ h0
    refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
    simp at hi; subst hi; simpa [segStart, segsWidth] using h0
  | keep p c ss out hc _ ih =>
    intro j hE h0
    obtain ⟨hcj, hE'⟩ := take_succ_eq_cons hE
    obtain ⟨e1, e2⟩ := slice_keep hsd hse hc hcj h0
    obtain ⟨ih1, ih2⟩ := ih (j + 1) hE' e2
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simpa [segStart, segsWidth] using h0
      | succ i =>
        have := ih1 i (by simpa using hi)
        simpa [segStart, segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using this
    · cases i with
      | zero => exact ⟨fun _ => by simpa [segStart, segsWidth] using e1, fun b hb => by simp at hb⟩
      | succ i =>
        have := ih2 i (by simpa using hi)
        simpa [segStart, segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using this
  | cone p b ss out e1 e2 e3 _ ih =>
    intro j hE h0
    obtain ⟨hcj, hE'⟩ := take_succ_eq_cons hE
    obtain ⟨_, ts, ht1, ht2, -, -, -⟩ := checkCone_iff.mp e3
    obtain ⟨s1, s2⟩ := slice_cone hf hb hse hcj h0 ht1 ht2
    obtain ⟨ih1, ih2⟩ := ih (j + 1) hE' s2
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simpa [segStart, segsWidth] using h0
      | succ i =>
        have := ih1 i (by simpa using hi)
        simpa [segStart, segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using this
    · cases i with
      | zero =>
        refine ⟨fun hk => by simp at hk, fun b' hb' => ?_⟩
        simp only [List.getElem_cons_zero, Seg.cone.injEq] at hb'
        subst hb'
        simp only [segStart, List.take_zero, segsWidth, Nat.add_zero]
        rw [s1]; exact ht1
      | succ i =>
        have := ih2 i (by simpa using hi)
        simpa [segStart, segsWidth, Seg.width, Nat.add_assoc, Nat.add_comm 1] using this

end Positions

/-! ## What a decoded zigzag records -/

section Lift

variable {D : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

theorem decZ_some {d : DiagN D R} {X : Zigzag L} (h : decZ o L dO dM d = some X) :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ ∃ hk : X.len = d.cospans.length,
      (∀ i : Fin (X.len + 1), dO (sl.getD (2 * i.val) default) = some (X.reg i)) ∧
      (∀ j : Fin X.len, dO (sl.getD (2 * j.val + 1) default) = some (X.sing j)) ∧
      (∀ j : Fin X.len, dM (sl.getD (2 * j.val) default)
        (d.cospans[j.val]'(hk ▸ j.isLt)).fwd = some (X.fwd j)) ∧
      (∀ j : Fin X.len, dM (sl.getD (2 * (j.val + 1)) default)
        (d.cospans[j.val]'(hk ▸ j.isLt)).bwd = some (X.bwd j)) := by
  unfold decZ at h
  split at h
  · cases h
  rename_i sl hsl
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  rename_i reg hreg
  dsimp only at h
  split at h
  · cases h
  rename_i sing hsing
  dsimp only at h
  split at h
  · cases h
  rename_i fwd hfwd
  dsimp only at h
  split at h
  · cases h
  rename_i bwd hbwd
  simp only [pure, Option.some.injEq] at h
  subst h
  rw [optFn_eq_some] at hreg hsing hfwd hbwd
  exact ⟨sl, hsl, rfl, hreg, hsing, hfwd, hbwd⟩

end Lift

/-! ## Identities and composites decode -/

section Main

variable {D : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

variable (o L dO dM) in
/-- The identity rewrite decodes to the identity. -/
def DecId : Prop :=
  ∀ a X, o.checkD a = .ok () → dO a = some X → dM a o.idR = some (L.id X)

variable (o L dO dM) in
/-- Composites of checked rewrites decode to the composites of the decodings. -/
def DecComp : Prop :=
  ∀ a f b g c h F G, o.checkD a = .ok () → o.checkR f a = .ok b → o.checkR g b = .ok c →
    o.comp a f g = .ok h → dM a f = some F → dM b g = some G → dM a h = some (L.comp F G)

theorem countP_segMap (t : Nat) : ∀ (fs : List (Seg R)) (i : Nat), i ≤ fs.length →
    (segMap t fs).countP (fun x => decide (x < t + i)) = segStart fs i
  | [], i, hi => by simp at hi; subst hi; simp [segMap, segStart, segsWidth]
  | s :: ss, 0, _ => by
    simp only [segMap, List.countP_append, Nat.add_zero, segStart, List.take_zero, segsWidth]
    rw [List.countP_eq_zero.mpr (by intro x hx; simp at hx ⊢; omega),
      List.countP_eq_zero.mpr (by intro x hx; have := mem_segMap hx; simp; omega)]
  | s :: ss, i + 1, hi => by
    simp only [segMap, List.countP_append, segStart, List.take_succ_cons, segsWidth]
    rw [List.countP_eq_length.mpr (by intro x hx; simp at hx ⊢; omega), List.length_replicate,
      show t + (i + 1) = t + 1 + i by omega, countP_segMap (t + 1) ss i (by simpa using hi)]

theorem checkCone_facts {sl : List D} {P : Nat} {b : ConeBody R} {ts : D}
    (h : checkCone o sl ⟨P, b⟩ = .ok ()) (hts : o.checkR b.target.fwd (sl.getD (2 * P) default) = .ok ts) :
    b.reg.head? = some b.target.fwd ∧ b.reg.getLast? = some b.target.bwd ∧
    b.sing.length = b.source.length ∧ b.reg.length = b.source.length + 1 ∧
    (∀ k s, b.sing[k]? = some s → o.checkR s (sl.getD (2 * (P + k) + 1) default) = .ok ts) ∧
    (∀ k c s r r', b.source[k]? = some c → b.sing[k]? = some s → b.reg[k]? = some r →
      b.reg[k + 1]? = some r' →
      o.comp (sl.getD (2 * (P + k)) default) c.fwd s = .ok r ∧
      o.comp (sl.getD (2 * (P + k + 1)) default) c.bwd s = .ok r') := by
  obtain ⟨ts₀, h1, -, h3, h4, h5⟩ := checkCone_ok h
  have e : ts₀ = ts := by
    have := h1.symm.trans hts
    exact Except.ok.inj this
  subst e
  obtain ⟨l1, l2, -, hs, hc, -⟩ := coneSteps_ok h5
  refine ⟨h3, h4, l1, l2, fun k s hk => by simpa using hs k s hk, fun k c s r r' a1 a2 a3 a4 => ?_⟩
  simpa using hc k c s r r' a1 a2 a3 a4

theorem segsOK_sings {sl : List D} {dcs : List (Cospan R)} {p : Nat} {fs : List (Seg R)}
    {E : List (Cospan R)} (h : SegsOK o sl dcs p fs E) :
    ∀ s ∈ fs, (s.sings o.idR).length = s.width := by
  induction h with
  | nil => simp
  | keep _ _ _ _ _ _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · exact ih s hs
  | cone p b _ _ _ _ e3 _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨-, ts, -, -, -, -, ch⟩ := checkCone_iff.mp e3
      exact ch.lengths.1
    · exact ih s hs

theorem some_inj_eq {α : Type} {x : Option α} {a b : α} (h1 : x = some a) (h2 : x = some b) :
    a = b := Option.some.inj (h1.symm.trans h2)

/-- **Decode soundness for rewrites, one level up.**  The dense map of a checked sparse rewrite
is a valid `ZMap` between the decoded endpoints. -/
theorem morSound_succOps (hf : FwdSound o) (hb : BwdComplete o) (hcod : CodOK o) (hL : Lawful L)
    (ho : ObjSound o L dO) (hm : MorSound o L dO dM) (hdi : DecId o L dO dM)
    (hdc : DecComp o L dM) :
    MorSound (succOps o) L.zz (decZ o L dO dM) (decZM o L dO dM) := by
  intro d cones d' hd hc
  have hd' : (succOps o).checkD d' = .ok () := codOK_succOps hf hb _ _ _ hd hc
  obtain ⟨sl, fs, hsl, hfs, hF, hd'e⟩ := checkR_segsOK hc
  have hsrc' : d'.source = d.source := by rw [hd'e]
  have hsplice : spliceFwd o 0 cones d.cospans = .ok d'.cospans := by
    change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 cones d.cospans
      checkCones o sl 0 cones
      pure { d with cospans := cs }) = Except.ok d' at hc
    obtain ⟨_, _, hc⟩ := bind_ok.mp hc
    obtain ⟨cs, hcs, hc⟩ := bind_ok.mp hc
    obtain ⟨_, _, hc⟩ := bind_ok.mp hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    rw [hcs, ← hc]
  obtain ⟨_, X, -, hX, hXok, -, -, -⟩ := decZ_sound hf hcod ho hm hd
  obtain ⟨sl', Y, hsl', hY, hYok, -, -, -⟩ := decZ_sound hf hcod ho hm hd'
  obtain ⟨sl₂, hsl₂, hk, hXreg, hXsing, hXfwd, hXbwd⟩ := decZ_some hX
  obtain ⟨sl₃, hsl₃, hk', hYreg, hYsing, hYfwd, hYbwd⟩ := decZ_some hY
  rw [hsl] at hsl₂; obtain rfl := (Except.ok.inj hsl₂)
  rw [hsl'] at hsl₃; obtain rfl := (Except.ok.inj hsl₃)
  -- the domain's slices
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  obtain ⟨sl₄, hsl₄, hok⟩ := (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩
  rw [hsl] at hsl₄; obtain rfl := (Except.ok.inj hsl₄)
  have hsd := slicesAux_spec hsl
  have hse := slicesAux_spec hsl'
  have hwf := segsOf_width hfs
  have hFlen : d'.cospans.length = fs.length := hF.length
  obtain ⟨hreg', hsing'⟩ := segsOK_slices hf hb hsd hse hF 0 (by simp)
    (by rw [Nat.mul_zero, slicesAux_head hsl, slicesAux_head hsl', hsrc'])
  have hat := segsOK_at hF
  simp only [Nat.zero_add] at hreg' hsing' hat
  have hsings := segsOK_sings hF
  -- the dense bodies
  set bs := expandSegs o.idR d.cospans fs with hbsdef
  have hbs : sparseToDense o.idR d.cospans cones = some bs := by
    simp only [sparseToDense, hfs, Option.map_some, bs]
  have hbm := bodiesMap_expandSegs o.idR 0 d.cospans fs (by omega)
  have hlen1 : (bs.flatMap ConeBody.source).length = X.len := by
    rw [length_flatMap_source_expandSegs _ _ _ (by omega)]; omega
  have hlen2 : bs.length = Y.len := by rw [hbm.2]; omega
  have hflat : bs.flatMap ConeBody.sing = flatSing o.idR fs :=
    flatMap_sing_expandSegs _ _ _ (by omega)
  have hY0 : decZ o L dO dM ⟨d.source, d'.cospans⟩ = some Y := by rw [← hsrc']; exact hY
  set sm : Fin X.len → Fin Y.len := fun j => Fin.cast hlen2 (denseMap bs (Fin.cast hlen1.symm j))
    with hsmdef
  have hsm : ∀ j : Fin X.len, (segMap 0 fs)[j.val]? = some (sm j).val := by
    intro j
    simp only [sm, Fin.val_cast, denseMap]
    rw [List.getElem?_eq_getElem (by rw [← hbm.1, length_bodiesMap, hlen1]; exact j.isLt)]
    have hbm1 : bodiesMap 0 bs = segMap 0 fs := hbm.1
    congr 1
    exact List.getElem_of_eq hbm1.symm _
  have hpos : ∀ j : Fin X.len, ∃ i u, ∃ hi : i < fs.length, u < fs[i].width ∧
      j.val = segStart fs i + u ∧ (sm j).val = i := by
    intro j
    obtain ⟨i, u, hi, hu, hj⟩ := seg_block fs j.val (by omega)
    refine ⟨i, u, hi, hu, hj, ?_⟩
    have := segMap_at 0 fs i u hi hu
    rw [← hj, hsm j, Nat.zero_add] at this
    exact Option.some.inj this
  have hofn : List.ofFn (fun j => (sm j).val) = segMap 0 fs := by
    apply List.ext_getElem (by simp [length_segMap]; omega)
    intro n h₁ h₂
    have := hsm ⟨n, by simpa using h₁⟩
    rw [List.getElem?_eq_getElem h₂] at this
    simpa using (Option.some.inj this).symm
  have hdual : ∀ i : Fin (Y.len + 1), (regDual sm i).val = segStart fs i.val := by
    intro i
    simp only [regDual]
    have e : (List.ofFn sm).countP (fun j => decide (j.val < i.val)) =
        (List.ofFn (fun j => (sm j).val)).countP (fun x => decide (x < 0 + i.val)) := by
      rw [show (List.ofFn fun j => (sm j).val) = (List.ofFn sm).map Fin.val by
        rw [List.map_ofFn]; rfl, List.countP_map]
      simp [Function.comp_def]
    rw [e, hofn, countP_segMap 0 fs i.val (by omega)]
  have hXY : ∀ i : Fin (Y.len + 1), X.reg (regDual sm i) = Y.reg i := by
    intro i
    have h1 := hXreg (regDual sm i)
    have h2 := hYreg i
    rw [hdual, ← hreg' i.val (by omega)] at h1
    simpa using some_inj_eq h1 (by simpa using h2)
  have hsing_ok : ∀ j : Fin X.len, o.checkD (sl.getD (2 * j.val + 1) default) = .ok () :=
    fun j => sliceOK_sing hcod hok (by omega)
  have hwitj : ∀ (j : Fin X.len) (i u : Nat) (hi : i < fs.length), u < fs[i].width →
      j.val = segStart fs i + u →
      (bs.flatMap ConeBody.sing).getD j.val o.idR = (fs[i].sings o.idR).getD u o.idR := by
    intro j i u hi hu hj
    rw [hflat, hj, List.getD_eq_getElem?_getD, flatSing_at o.idR fs hsings i u hi hu,
      ← List.getD_eq_getElem?_getD]
  have hcosp : ∀ (i : Nat) (hi : i < fs.length) (b : ConeBody R), fs[i] = .cone b →
      ∀ u (hu : u < b.source.length) (hj : segStart fs i + u < d.cospans.length),
      b.source[u] = d.cospans[segStart fs i + u] := by
    intro i hi b hb u hu hj
    have e := ((hat i hi).2 b hb).2.2.1
    have : (List.take b.source.length (List.drop (segStart fs i) d.cospans))[u]'(by simp; omega) =
        b.source[u] := by simp only [e]
    rw [← this]; simp
  have hsingC : ∀ j : Fin X.len, ∃ f, dM (sl.getD (2 * j.val + 1) default)
      ((bs.flatMap ConeBody.sing).getD j.val o.idR) = some f ∧ L.MorOK f ∧
      L.src f = X.sing j ∧ L.tgt f = Y.sing (sm j) := by
    intro j
    obtain ⟨i, u, hi, hu, hj, hsj⟩ := hpos j
    rw [hwitj j i u hi hu hj]
    have hYs := hYsing (sm j)
    rw [hsj] at hYs
    cases hs : fs[i] with
    | keep =>
      have hu0 : u = 0 := by simp [hs, Seg.width] at hu; omega
      subst hu0
      have e := (hsing' i hi).1 hs
      refine ⟨L.id (X.sing j), ?_, hL.id_ok _ (hXok.sing_ok j), hL.src_id _, ?_⟩
      · exact hdi _ _ (hsing_ok j) (hXsing j)
      · rw [hL.tgt_id]
        have h1 := hXsing j
        rw [hj] at h1
        simp only [Nat.add_zero] at h1
        rw [← e] at h1
        exact some_inj_eq h1 hYs
    | cone b =>
      obtain ⟨hcc, -, -, -⟩ := (hat i hi).2 b hs
      have htsl := (hsing' i hi).2 b hs
      obtain ⟨-, -, l1, -, hS, -⟩ := checkCone_facts hcc htsl
      rw [hs] at hu
      have hsu : b.sing[u]? = some (b.sing.getD u o.idR) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l1]; exact hu)]; rfl
      have hck := hS u _ hsu
      rw [← hj] at hck
      obtain ⟨f, h1, h2, h3, h4⟩ := hm _ _ _ (hsing_ok j) hck
      exact ⟨f, h1, h2, some_inj_eq h3 (hXsing j), some_inj_eq h4 hYs⟩
  choose singF hsingF hsingOK hsingS hsingT using hsingC
  have hdec : decZM o L dO dM d cones = some
      { dom := X, cod := Y, sing := sm, reg := regDual sm, singC := singF,
        regC := fun i => L.id (X.reg (regDual sm i)) } := by
    unfold decZM
    rw [hX, hsplice, hsl, hbs]
    dsimp only
    rw [hY0]
    dsimp only
    simp only [And.intro hlen1 hlen2]
    simp only [optFn_eq_some.mpr hsingF, bind, Option.bind, pure]
    rfl
  refine ⟨_, hdec, ?_, hX, hY⟩
  -- keep segments: identity components
  have hkeepC : ∀ (j : Fin X.len) (i : Nat) (hi : i < fs.length), fs[i] = .keep →
      j.val = segStart fs i → singF j = L.id (X.sing j) := by
    intro j i hi hs hj
    have h1 := hsingF j
    rw [hwitj j i 0 hi (by simp [hs, Seg.width]) (by omega), hs] at h1
    exact some_inj_eq h1 (hdi _ _ (hsing_ok j) (hXsing j))
  have hYc : ∀ (i : Nat) (hi : i < Y.len), d'.cospans[i]'(by omega) =
      (d'.cospans[i]'(by omega)) := fun _ _ => rfl
  -- keep segments: the legs agree
  have hkeepL : ∀ (j : Fin X.len) (i : Fin Y.len), fs[i.val]'(by omega) = .keep →
      j.val = segStart fs i.val → X.fwd j = Y.fwd i ∧ X.bwd j = Y.bwd i := by
    intro j i hs hj
    have hi : i.val < fs.length := by omega
    have hc := (hat i.val hi).1 hs
    rw [← hj] at hc
    have ec : d.cospans[j.val]'(by omega) = d'.cospans[i.val]'(by omega) := by
      have := hc.symm.trans (List.getElem?_eq_getElem (by omega))
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    have e0 := hreg' i.val (by omega)
    have e1 := hreg' (i.val + 1) (by omega)
    rw [segStart_succ fs i.val hi, hs, Seg.width, ← hj] at e1
    have hf := hYfwd i
    have hb' := hYbwd i
    rw [e0, ← hj, ← ec] at hf
    rw [e1, ← ec] at hb'
    exact ⟨some_inj_eq (hXfwd j) hf, some_inj_eq (hXbwd j) hb'⟩
  -- cone segments: the decoded cone equations
  have hconeAt : ∀ (i : Nat) (hi : i < fs.length) (b : ConeBody R), fs[i] = .cone b →
      ∀ u, u < b.source.length → ∀ j : Fin X.len, j.val = segStart fs i + u →
      ∃ r r', b.reg[u]? = some r ∧ b.reg[u + 1]? = some r' ∧
        dM (sl.getD (2 * j.val) default) r = some (L.comp (X.fwd j) (singF j)) ∧
        dM (sl.getD (2 * (j.val + 1)) default) r' = some (L.comp (X.bwd j) (singF j)) := by
    intro i hi b hs u hu j hj
    obtain ⟨hcc, -, -, -⟩ := (hat i hi).2 b hs
    have htsl := (hsing' i hi).2 b hs
    obtain ⟨-, -, l1, l2, hS, hC⟩ := checkCone_facts hcc htsl
    have hsu : b.sing[u]? = some (b.sing[u]'(by omega)) := List.getElem?_eq_getElem _
    have hsrc : b.source[u]? = some (d.cospans[j.val]'(by omega)) := by
      rw [List.getElem?_eq_getElem hu, hcosp i hi b hs u hu (by omega)]; simp [hj]
    have hr : b.reg[u]? = some (b.reg[u]'(by omega)) := List.getElem?_eq_getElem _
    have hr' : b.reg[u + 1]? = some (b.reg[u + 1]'(by omega)) := List.getElem?_eq_getElem _
    obtain ⟨c1, c2⟩ := hC u _ _ _ _ hsrc hsu hr hr'
    have hck := hS u _ hsu
    rw [← hj] at c1 c2 hck
    have hsF := hsingF j
    rw [hwitj j i u hi (by simpa [hs, Seg.width] using hu) hj, hs] at hsF
    simp only [Seg.sings, List.getD_eq_getElem?_getD, hsu, Option.getD_some] at hsF
    refine ⟨_, _, hr, hr', ?_, ?_⟩
    · exact hdc _ _ _ _ _ _ _ _ (hok.reg_ok j.val (by omega)) (hok.fwd_ok j.val (by omega)) hck c1
        (hXfwd j) hsF
    · exact hdc _ _ _ _ _ _ _ _ (hok.reg_ok (j.val + 1) (by omega)) (hok.bwd_ok j.val (by omega))
        hck c2 (hXbwd j) hsF
  have hYleg : ∀ (i : Fin Y.len) (b : ConeBody R), fs[i.val]'(by omega) = .cone b →
      dM (sl.getD (2 * segStart fs i.val) default) b.target.fwd = some (Y.fwd i) ∧
      dM (sl.getD (2 * segStart fs (i.val + 1)) default) b.target.bwd = some (Y.bwd i) := by
    intro i b hs
    have hi : i.val < fs.length := by omega
    have ht := ((hat i.val hi).2 b hs).2.1
    have et : d'.cospans[i.val]'(by omega) = b.target := by
      rw [List.getElem?_eq_getElem (by omega)] at ht; exact Option.some.inj ht
    have hf := hYfwd i
    have hb' := hYbwd i
    rw [hreg' i.val (by omega), et] at hf
    rw [hreg' (i.val + 1) (by omega), et] at hb'
    exact ⟨hf, hb'⟩
  refine ⟨hXok, hYok, ?_, rfl, hsingOK, fun i => hL.id_ok _ (hXok.reg_ok _), hsingS, hsingT,
    fun i => hL.src_id _, fun i => (hL.tgt_id _).trans (hXY i), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact denseMap_mono bs (show Fin.cast hlen1.symm a ≤ Fin.cast hlen1.symm b from hab)
  · -- left
    intro i j h1 h2
    change regDual sm i.castSucc = j.castSucc at h1
    change sm j = i at h2
    have hj0 : j.val = segStart fs i.val := by
      have := hdual i.castSucc; rw [h1] at this; simpa using this
    have hi : i.val < fs.length := by omega
    have hrhs : L.comp (L.id (X.reg (regDual sm i.castSucc))) (Y.fwd i) = Y.fwd i := by
      rw [hXY, ← hYok.fwd_src i]; exact hL.id_comp _ (hYok.fwd_ok i)
    show L.comp (X.fwd j) (singF j) = _
    rw [hrhs]
    cases hs : fs[i.val] with
    | keep =>
      rw [hkeepC j i.val hi hs hj0, ← (hkeepL j i hs hj0).1, ← hXok.fwd_tgt j]
      exact hL.comp_id _ (hXok.fwd_ok j)
    | cone b =>
      have hl : 0 < b.source.length := by
        obtain ⟨i', u, hi', hu, hj, hsj⟩ := hpos j
        have : i' = i.val := by rw [← hsj, h2]
        subst this
        rw [hs] at hu; simp only [Seg.width] at hu; omega
      obtain ⟨r, r', hr, -, hd1, -⟩ := hconeAt i.val hi b hs 0 hl j (by omega)
      obtain ⟨hh, -, -⟩ := checkCone_facts ((hat i.val hi).2 b hs).1 ((hsing' i.val hi).2 b hs)
      rw [List.head?_eq_getElem?, hr, Option.some.injEq] at hh
      rw [hh, hj0] at hd1
      exact some_inj_eq hd1 (hYleg i b hs).1
  · -- right
    intro i j h1 h2
    change regDual sm i.succ = j.succ at h1
    change sm j = i at h2
    have hi : i.val < fs.length := by omega
    have hj1 : j.val + 1 = segStart fs i.val + fs[i.val].width := by
      have := hdual i.succ
      rw [h1] at this
      simp only [Fin.val_succ] at this
      rw [segStart_succ fs i.val hi] at this
      omega
    have hrhs : L.comp (L.id (X.reg (regDual sm i.succ))) (Y.bwd i) = Y.bwd i := by
      rw [hXY, ← hYok.bwd_src i]; exact hL.id_comp _ (hYok.bwd_ok i)
    show L.comp (X.bwd j) (singF j) = _
    rw [hrhs]
    cases hs : fs[i.val] with
    | keep =>
      rw [hs, Seg.width] at hj1
      rw [hkeepC j i.val hi hs (by omega), ← (hkeepL j i hs (by omega)).2, ← hXok.bwd_tgt j]
      exact hL.comp_id _ (hXok.bwd_ok j)
    | cone b =>
      rw [hs, Seg.width] at hj1
      have hl : 0 < b.source.length := by
        obtain ⟨i', u, hi', hu, hj, hsj⟩ := hpos j
        have : i' = i.val := by rw [← hsj, h2]
        subst this
        rw [hs] at hu; simp only [Seg.width] at hu; omega
      obtain ⟨r, r', -, hr', -, hd2⟩ :=
        hconeAt i.val hi b hs (b.source.length - 1) (by omega) j (by omega)
      obtain ⟨-, hlst, -, l2, -⟩ :=
        checkCone_facts ((hat i.val hi).2 b hs).1 ((hsing' i.val hi).2 b hs)
      rw [List.getLast?_eq_getElem?, l2, show b.source.length + 1 - 1 = b.source.length - 1 + 1 by
        omega, hr', Option.some.injEq] at hlst
      rw [hlst, hj1] at hd2
      have y2 := (hYleg i b hs).2
      rw [segStart_succ fs i.val hi, hs, Seg.width] at y2
      exact some_inj_eq hd2 y2
  · -- inner
    intro j j' hjj h2
    change sm j = sm j' at h2
    obtain ⟨i, u, hi, hu, hj, hsj⟩ := hpos j
    obtain ⟨i', u', hi', hu', hj', hsj'⟩ := hpos j'
    have hii : i' = i := by rw [← hsj', ← h2, hsj]
    subst hii
    show L.comp (X.bwd j) (singF j) = L.comp (X.fwd j') (singF j')
    cases hs : fs[i'] with
    | keep => simp only [hs, Seg.width] at hu hu'; omega
    | cone b =>
      simp only [hs, Seg.width] at hu hu'
      have hu1 : u' = u + 1 := by omega
      subst hu1
      obtain ⟨r, r', -, hr', -, hd2⟩ := hconeAt i' hi b hs u hu j hj
      obtain ⟨q, q', hq, -, hd1, -⟩ := hconeAt i' hi b hs (u + 1) hu' j' hj'
      rw [hr', Option.some.injEq] at hq
      subst hq
      rw [show j'.val = j.val + 1 by omega] at hd1
      exact some_inj_eq hd2 hd1
  · -- empty
    intro i h1
    change regDual sm i.castSucc = regDual sm i.succ at h1
    have hi : i.val < fs.length := by have := i.isLt; change i.val < Y.len at this; omega
    have hw0 : fs[i.val].width = 0 := by
      have e1 := hdual i.castSucc
      have e2 := hdual i.succ
      rw [h1] at e1
      rw [e1, Fin.val_succ, segStart_succ fs i.val hi] at e2
      simp only [Fin.val_castSucc] at e2; omega
    show L.comp (L.id (X.reg (regDual sm i.castSucc))) (Y.fwd i) =
      L.comp (L.id (X.reg (regDual sm i.succ))) (Y.bwd i)
    rw [h1]
    congr 1
    cases hs : fs[i.val] with
    | keep => rw [hs, Seg.width] at hw0; omega
    | cone b =>
      rw [hs, Seg.width] at hw0
      obtain ⟨hh, hlst, -, l2, -⟩ :=
        checkCone_facts ((hat i.val hi).2 b hs).1 ((hsing' i.val hi).2 b hs)
      have ef : b.target.fwd = b.target.bwd := by
        rw [hw0] at l2
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp l2
        rw [hx] at hh hlst
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hlst
        rw [← hh, hlst]
      obtain ⟨y1, y2⟩ := hYleg i b hs
      rw [segStart_succ fs i.val hi, hs, Seg.width, hw0, Nat.add_zero, ← ef] at y2
      exact some_inj_eq y1 y2

theorem segMap_replicate_keep (t n : Nat) :
    segMap t (List.replicate n (Seg.keep : Seg R)) = List.range' t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, segMap, Seg.width, ih, List.range'_succ]

theorem flatSing_replicate_keep (idR : R) (n : Nat) :
    flatSing idR (List.replicate n (Seg.keep : Seg R)) = List.replicate n idR := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, flatSing, Seg.sings, ih]

/-- **Identities decode to identities, one level up.** -/
theorem decId_succOps (hf : FwdSound o) (hcod : CodOK o) (hdi : DecId o L dO dM) :
    DecId (succOps o) L.zz (decZ o L dO dM) (decZM o L dO dM) := by
  intro d X hd hX
  obtain ⟨sl, hsl, hk, -, hXsing, -, -⟩ := decZ_some hX
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  obtain ⟨sl₄, hsl₄, hok⟩ := (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩
  rw [hsl] at hsl₄; obtain rfl := (Except.ok.inj hsl₄)
  have hseg : segsOf 0 d.cospans.length ([] : List (Cone R)) =
      some (List.replicate d.cospans.length .keep) := by simp [segsOf]
  set bs := expandSegs o.idR d.cospans (List.replicate d.cospans.length .keep) with hbsdef
  have hbs : sparseToDense o.idR d.cospans [] = some bs := by
    simp only [sparseToDense, hseg, Option.map_some, bs]
  have hwk : segsWidth (List.replicate d.cospans.length (Seg.keep : Seg R)) ≤ d.cospans.length := by
    rw [segsWidth_keep]
  have hbm := bodiesMap_expandSegs o.idR 0 d.cospans _ hwk
  have hlen1 : (bs.flatMap ConeBody.source).length = X.len := by
    rw [length_flatMap_source_expandSegs _ _ _ hwk, segsWidth_keep]; omega
  have hlen2 : bs.length = X.len := by rw [hbm.2, List.length_replicate]; omega
  have hsingF : ∀ j : Fin X.len, dM (sl.getD (2 * j.val + 1) default)
      ((bs.flatMap ConeBody.sing).getD j.val o.idR) = some (L.id (X.sing j)) := by
    intro j
    rw [flatMap_sing_expandSegs _ _ _ hwk, flatSing_replicate_keep,
      show (List.replicate d.cospans.length o.idR).getD j.val o.idR = o.idR by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl]
    exact hdi _ _ (sliceOK_sing hcod hok (by omega)) (hXsing j)
  have hsm : (fun j => Fin.cast hlen2 (denseMap bs (Fin.cast hlen1.symm j))) = fun j => j := by
    funext j
    have hbm1 : bodiesMap 0 bs = List.range' 0 d.cospans.length := by
      rw [hbm.1, segMap_replicate_keep]
    ext
    simp only [Fin.val_cast, denseMap]
    rw [List.getElem_of_eq hbm1]
    simp
  have hX' : decZ o L dO dM ⟨d.source, d.cospans⟩ = some X := hX
  unfold decZM
  rw [show (succOps o).idR = ([] : List (Cone R)) from rfl, hX]
  simp only [spliceFwd]
  rw [hsl, hbs]
  dsimp only
  rw [hX']
  dsimp only
  simp only [And.intro hlen1 hlen2]
  simp only [optFn_eq_some.mpr hsingF, bind, Option.bind, pure]
  show some _ = some (ZMap.id X)
  congr 1
  simp only [ZMap.id, hsm, regDual_id]

/-- Checked diagrams decode soundly one level up (`decZ_sound`, as `ObjSound`). -/
theorem objSound_succOps (hf : FwdSound o) (hcod : CodOK o) (ho : ObjSound o L dO)
    (hm : MorSound o L dO dM) : ObjSound (succOps o) L.zz (decZ o L dO dM) := by
  intro d hd
  obtain ⟨_, X, _, hX, hok, _⟩ := decZ_sound hf hcod ho hm hd
  exact ⟨X, hX, hok⟩

/-- What a decoded rewrite records: its endpoints are decoded diagrams, its singular map is
the dense singular map of its bodies, its singular components decode the bodies' singular
witnesses, and its regular components are identities. -/
theorem decZM_some {d : DiagN D R} {cones : List (Cone R)} {F : ZMap L}
    (h : decZM o L dO dM d cones = some F) :
    ∃ sl cs' bs, slicesAux o d.source d.cospans = .ok sl ∧ spliceFwd o 0 cones d.cospans = .ok cs' ∧
      sparseToDense o.idR d.cospans cones = some bs ∧
      decZ o L dO dM d = some F.dom ∧ decZ o L dO dM ⟨d.source, cs'⟩ = some F.cod ∧
      (∀ j : Fin F.dom.len, (bodiesMap 0 bs)[j.val]? = some (F.sing j).val) ∧
      F.reg = regDual F.sing ∧
      (∀ j : Fin F.dom.len, dM (sl.getD (2 * j.val + 1) default)
        ((bs.flatMap ConeBody.sing).getD j.val o.idR) = some (F.singC j)) ∧
      (∀ i, F.regC i = L.id (F.dom.reg (F.reg i))) := by
  unfold decZM at h
  split at h
  · rename_i X cs' sl bs hX hcs hsl hbs
    split at h
    · rename_i Y hY
      split at h
      · rename_i hlen
        simp only [bind, Option.bind] at h
        split at h
        · cases h
        rename_i singC hsc
        simp only [pure, Option.some.injEq] at h
        subst h
        rw [optFn_eq_some] at hsc
        refine ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, fun j => ?_, rfl, hsc, fun _ => rfl⟩
        simp only [Fin.val_cast, denseMap]
        exact List.getElem?_eq_getElem _
      · cases h
    · cases h
  · cases h

/-! ## Witnesses of a merged composite, by position -/

theorem segSing_go_at {sl : List D} {q : Nat} {gs : R} :
    ∀ (ss : List R) (u : Nat) (out : List R), segSing.go o sl q gs u ss = .ok out →
      out.length = ss.length ∧ ∀ k s, ss[k]? = some s → ∃ x, out[k]? = some x ∧
        o.comp (sl.getD (2 * (q + u + k) + 1) default) s gs = .ok x
  | [], u, out, h => by simp only [segSing.go, Except.ok.injEq] at h; subst h; simp
  | s :: ss, u, out, h => by
    simp only [segSing.go] at h
    obtain ⟨y, hy, h⟩ := bind_ok.mp h
    obtain ⟨x, hx, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨l, ih⟩ := segSing_go_at ss (u + 1) rest hrest
    refine ⟨by simp [l], fun k s' hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨x, rfl, by simp only [Nat.add_zero]; rw [nthE_getD hy]; exact hx⟩
    | succ k =>
      obtain ⟨x', h1, h2⟩ := ih k s' (by simpa using hk)
      exact ⟨x', by simpa using h1, by rw [show q + u + (k + 1) = q + (u + 1) + k by omega]; exact h2⟩

theorem blockSing_at {sl : List D} :
    ∀ (block : List (Seg R)) (q : Nat) (gsing sing : List R),
      (∀ s ∈ block, (s.sings o.idR).length = s.width) →
      blockSing o sl q block gsing = .ok sing →
      ∀ i (hi : i < block.length) u, u < block[i].width → ∃ g0, gsing[i]? = some g0 ∧
        (block[i] = .keep → sing[segStart block i + u]? = some g0) ∧
        (∀ fb, block[i] = .cone fb → ∃ s x, fb.sing[u]? = some s ∧
          sing[segStart block i + u]? = some x ∧
          o.comp (sl.getD (2 * (q + segStart block i + u) + 1) default) s g0 = .ok x)
  | [], _, _, _, _, _, i, hi, _, _ => by simp at hi
  | f :: fs, q, gsing, sing, hw, h, i, hi, u, hu => by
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
      cases i with
      | zero =>
        refine ⟨g, rfl, fun hk => ?_, fun fb hfb => ?_⟩
        · simp only [List.getElem_cons_zero] at hk hu
          subst hk
          simp only [segSing, Except.ok.injEq] at ha
          subst ha
          simp only [Seg.width] at hu
          have : u = 0 := by omega
          subst this
          simp [segStart, segsWidth]
        · simp only [List.getElem_cons_zero] at hfb hu
          subst hfb
          have hl : u < fb.sing.length := by
            have := hw (.cone fb) (by simp); simp only [Seg.sings, Seg.width] at this hu; omega
          obtain ⟨-, hgo⟩ := segSing_go_at _ 0 a ha
          obtain ⟨x, hx1, hx2⟩ := hgo u _ (List.getElem?_eq_getElem hl)
          refine ⟨_, x, List.getElem?_eq_getElem hl, ?_, by simpa [segStart, segsWidth] using hx2⟩
          simp only [segStart, List.take_zero, segsWidth, Nat.zero_add]
          rw [List.getElem?_append_left (by rw [hla]; simpa using hu)]; exact hx1
      | succ i =>
        obtain ⟨g0, h1, h2, h3⟩ := blockSing_at fs (q + f.width) gss rest
          (fun s hs => hw s (by simp [hs])) hrest i (by simpa using hi) u (by simpa using hu)
        have hpos : segStart (f :: fs) (i + 1) + u = a.length + (segStart fs i + u) := by
          simp only [segStart, List.take_succ_cons, segsWidth, hla]; omega
        refine ⟨g0, by simpa using h1, fun hk => ?_, fun fb hfb => ?_⟩
        · rw [hpos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h2 (by simpa using hk)
        · obtain ⟨s, x, e1, e2, e3⟩ := h3 fb (by simpa using hfb)
          refine ⟨s, x, e1, ?_, ?_⟩
          · rw [hpos, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact e2
          · rw [show q + segStart (f :: fs) (i + 1) + u = q + f.width + segStart fs i + u by
              simp only [segStart, List.take_succ_cons, segsWidth]; omega]
            exact e3
    | [], h => simp [blockSing, raise] at h

end Main

/-! ## Level zero -/

section Zero

variable (sig : Signature)

theorem decId0 : DecId (ops0 sig) (labLevel sig) (fun c => some c) dec0M := by
  intro a X _ h
  simp only [Option.some.injEq] at h
  subst h; rfl

theorem step_cod {x y a b : Cell0} {l : Option FrameLabel}
    (h : (ops0 sig).checkR (.step x y l) a = .ok b) : y = b := by
  have := fwdSound_ops0 sig _ _ _ h
  simp only [ops0] at this
  split at this
  · exact Except.ok.inj this
  · simp [raise] at this

theorem decComp0 : DecComp (ops0 sig) (labLevel sig) dec0M := by
  intro a f b g c h F G _ hf hg hc hF hG
  cases f with
  | id =>
    simp only [ops0, Except.ok.injEq] at hf hc
    subst hf hc
    simp only [dec0M, Option.some.injEq] at hF
    subst hF
    rw [hG]; simp [lcomp]
  | step x y l =>
    obtain rfl := step_cod sig hf
    obtain rfl := (checkR0_step_ok sig hf).1
    have hxy : x ≠ y := checkR_step_ne hf
    simp only [dec0M, Option.some.injEq] at hF
    subst hF
    cases g with
    | id =>
      simp only [ops0, Except.ok.injEq] at hc hg
      subst hc
      simp only [dec0M, Option.some.injEq] at hG
      subst hG
      simp [lcomp, hxy, dec0M]
    | step y' z l' =>
      obtain rfl := step_cod sig hg
      obtain rfl := (checkR0_step_ok sig hg).1
      have hyz : y' ≠ z := checkR_step_ne hg
      simp only [ops0, ne_eq, not_true_eq_false, ↓reduceIte] at hc
      simp only [dec0M, Option.some.injEq] at hG
      subst hG
      by_cases hxz : x = z
      · simp only [hxz, ↓reduceIte, Except.ok.injEq] at hc
        subst hc hxz
        simp [dec0M, lcomp, hxy, hyz]
      simp only [hxz, ↓reduceIte] at hc
      cases hcp : sig.compose? l y'.gen l' z.gen with
      | none => simp [hcp, raise] at hc
      | some l'' =>
        simp only [hcp, Except.ok.injEq] at hc
        subst hc
        simp [dec0M, lcomp, hxy, hyz, hxz, labComp, hcp]

/-- **Decode soundness for rewrites of 1-diagrams**, when the label table is lawful. -/
theorem morSound_one (hL : LabelLawful sig) :
    letI := instInhabitedDiag 0
    MorSound (ops sig 1) (LL sig 1) (dec sig 1).1 (dec sig 1).2 :=
  letI := instInhabitedDiag 0
  morSound_succOps (o := ops0 sig) (L := labLevel sig) (fwdSound_ops sig 0)
    (bwd_cod_ops sig 0).1 (codOK_ops sig 0) (lawful_labLevel hL) (objSound0 sig)
    (morSound0 sig) (decId0 sig) (decComp0 sig)

/-- **Decode soundness for 2-diagrams**, when the label table is lawful. -/
theorem decD_sound_two (hL : LabelLawful sig) {d : Diag 2}
    (hd : (ops sig 2).checkD d = .ok ()) :
    ∃ X, decD sig 2 d = some X ∧ (LL sig 2).ObjOK X := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  have ho1 : ObjSound (ops sig 1) (LL sig 1) (dec sig 1).1 :=
    objSound_succOps (o := ops0 sig) (L := labLevel sig) (fwdSound_ops sig 0) (codOK_ops sig 0)
      (objSound0 sig) (morSound0 sig)
  exact objSound_succOps (o := ops sig 1) (L := LL sig 1) (fwdSound_ops sig 1) (codOK_ops sig 1)
    ho1 (morSound_one sig hL) d hd

end Zero

end Diagram.Typing
