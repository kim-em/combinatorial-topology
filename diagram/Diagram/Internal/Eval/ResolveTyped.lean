module

public import Diagram.Internal.Eval.Chain
public import Diagram.Typing.ConeAtomic
public import Diagram.Typing.Words

/-!
# Diagram.Internal.Eval.ResolveTyped — checked, typed, unit-free 2-diagrams resolve (PLAN §7.1 K1)

**The resolution theorem.** Over a presentation that passes the checks below, every checked,
locally typed 2-diagram with no weak unit in any slice has its cospans in an `HChain`
(`hchain_of_typed`), so `resolveH` succeeds on it (`Cell.resolveH?_isSome_of_typed`).

The typing content comes from K2: every cone of a forward leg is the atomic cone of its
generator, with its partner at the same position of the backward leg (`cone_atomic`); both legs
have the same number of cones (`cone_count`); and every cospan of a regular slice is the atomic
1-cone of its generator (`slice_word`). The rest is geometry:

* `wEnd_slice`: consecutive letters of a checked 1-diagram meet, so a slice whose cospans are
  letters is a typed word, and the prefix of length `n` ends at the point of height `2 n`.
* `Placed` (`Eval.Place`): the checker puts the cones of the two legs on common gaps, since cone
  targets raise a 2-generator and the letters of the slices do not.
* `height_of_placed` (`Eval.Chain`): placed atomic cones form a height.

**Checks on the presentation.** `BdTyped`, `AtomBdry`, `Atom1Letter` (`Eval.Resolve`), and
`AtomCone`, decided by `atomConeB`: the forward and backward cone of the atomic cone of a
2-generator have the same target, which starts at the start point of the declared source.
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing

variable (P : CheckedPres)

/-! ## The last check on the presentation -/

/-- The cones of the atomic cone of every 2-generator have a common target, starting at the
start point of the declared source. -/
def AtomCone : Prop :=
  ∀ i c s t, atom2 P i = some c → bd2 P .cell i = some (s, t) →
    ∀ k ∈ (show List (Cone Rew0) from c.fwd), ∀ kb ∈ (show List (Cone Rew0) from c.bwd),
      kb.body.target = k.body.target ∧ ∃ g l, k.body.target.fwd = .step s.src g l

/-- The Boolean form of `AtomCone` on one atomic cone. -/
def atomCone1 (i : Nat) (c : Cospan (Rew 1)) : Bool :=
  match bd2 P .cell i with
  | some (s, _) =>
    (show List (Cone Rew0) from c.fwd).all fun k =>
      (show List (Cone Rew0) from c.bwd).all (fun kb => decide (kb.body.target = k.body.target)) &&
        match k.body.target.fwd with
        | .step x _ _ => decide (x = (show Cell0 from s.src))
        | .id => false
  | none => true

/-- Decide `AtomCone` (atomic cones beyond the list are absent). -/
def atomConeB : Bool :=
  (List.range P.cones.length).all fun i =>
    match atom2 P i with
    | some c => atomCone1 P i c
    | none => true

theorem atomCone_of_atomConeB (h : atomConeB P = true) : AtomCone P := by
  intro i c s t hc hst k hk kb hkb
  by_cases hi : i < P.cones.length
  · have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [hc, atomCone1, hst] at h1
    have h2 := List.all_eq_true.mp h1 k hk
    simp only [Bool.and_eq_true] at h2
    refine ⟨by simpa using List.all_eq_true.mp h2.1 kb hkb, ?_⟩
    have h3 := h2.2
    split at h3
    · rename_i x g l hx
      simp only [decide_eq_true_eq] at h3
      exact ⟨g, l, by rw [hx, h3]⟩
    · cases h3
  · rw [atom2_none P (Nat.le_of_not_lt hi)] at hc
    cases hc

/-! ## Atomic cones from `coneOf` -/

theorem atom2_of_coneOf {g : Gen} {a : Diag 2} {x : Cospan (Rew 1)}
    (h : coneOf P g = some ⟨2, a⟩) (hx : a.cospans = [x]) : atom2 P g.id = some x := by
  unfold coneOf at h
  split at h
  · rename_i c hc
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp only [atom2, hc, asDim, dite_true]
    exact hx ▸ rfl
  · cases h

theorem atom1_of_coneOf {g : Gen} {e : Diag 1} {x : Cospan (Rew 0)}
    (h : coneOf P g = some ⟨1, e⟩) (hx : (show DiagN Cell0 Rew0 from e).cospans = [x]) :
    atom1 P g.id = some x := by
  unfold coneOf at h
  split at h
  · rename_i c hc
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp only [atom1, hc, asDim, dite_true]
    exact hx ▸ rfl
  · cases h

/-! ## Words -/

theorem letter?_inv {a : Nat} {c : Cospan (Rew 0)} {L : Letter} (h : letter? P a c = some L) :
    ((show Cospan Rew0 from c) = ⟨.id, .id⟩ ∧ L = .unit) ∨ ∃ x g l y l',
      (show Cospan Rew0 from c) = ⟨.step x g l, .step y g l'⟩ ∧
      x.gen.id = a ∧ L = .gen g.gen.id y.gen.id := by
  rcases c with ⟨f, b⟩
  change Rew0 at f b
  cases f <;> cases b <;> simp only [letter?] at h
  · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · cases h
  · cases h
  · rename_i x g l y g' l'
    split_ifs at h with hc
    obtain ⟨h1, -, -, rfl, -⟩ := hc
    exact Or.inr ⟨x, g, l, y, l', rfl, h1, (Option.some.inj h).symm⟩

/-- **Consecutive letters meet.** In a checked 1-diagram whose cospans are letters, the
prefix of length `n` is a typed word ending at the point of height `2 n`. -/
theorem wEnd_slice : ∀ {p : Cell0} {cs : Word} {pts : List Cell0},
    slicesAux (ops0 P.sig) p (show List (Cospan Rew0) from cs) = .ok pts → (∀ c ∈ cs, ∃ a L, letter? P a c = some L) →
    ∀ n, n ≤ cs.length → wEnd P p.gen.id (cs.take n) = some (pts.getD (2 * n) default).gen.id
  | p, [], pts, h, _, n, hn => by
    simp only [slicesAux, Except.ok.injEq] at h
    subst h
    obtain rfl : n = 0 := by simpa using hn
    rfl
  | p, c :: cs, pts, h, hL, n, hn => by
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨p', hp', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases n with
    | zero => rfl
    | succ n =>
      have ih := wEnd_slice htl (fun c hc => hL c (List.mem_cons_of_mem _ hc)) n
        (by simpa using hn)
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.take_succ_cons]
      obtain ⟨a, L, hl⟩ := hL c List.mem_cons_self
      rcases letter?_inv P hl with ⟨rfl, rfl⟩ | ⟨x, g, l, y, l', rfl, hx, rfl⟩
      · have e1 : s = p := (Except.ok.inj hs).symm
        have e2 : p' = s := (Except.ok.inj hp').symm
        subst e1 e2
        exact (wEnd_cons P (L := .unit) rfl).trans ih
      · have e1 : x = p := by
          simp only [ops0] at hs
          split_ifs at hs with h1
          · exact h1
          · cases hs
        have e2 : y = p' := by
          simp only [ops0] at hp'
          split_ifs at hp' with h1
          · exact (Except.ok.inj hp')
          · cases hp'
        subst e1 e2
        rw [← hx] at hl
        exact (wEnd_cons P hl).trans ih

/-! ## Walks preserve the source -/

section Walk

variable {D R : Type} {o : LevelOps D R}

theorem succ_fwd_source {cones : List (Cone R)} {d d' : DiagN D R}
    (h : (succOps o).fwd cones d = .ok d') :
    spliceFwd o 0 cones d.cospans = .ok d'.cospans ∧ d'.source = d.source := by
  change (do let cs ← spliceFwd o 0 cones d.cospans; pure { d with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨hcs, rfl⟩

theorem succ_bwd_source {cones : List (Cone R)} {d d' : DiagN D R}
    (h : (succOps o).bwd cones d = .ok d') :
    spliceBwd o 0 cones d.cospans = .ok d'.cospans ∧ d'.source = d.source := by
  change (do let cs ← spliceBwd o 0 cones d.cospans; pure { d with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨hcs, rfl⟩

theorem slices_source [Inhabited (DiagN D R)] : ∀ {r : DiagN D R} {cs : List (Cospan (List (Cone R)))}
    {sl : List (DiagN D R)}, slicesAux (succOps o) r cs = .ok sl →
    ∀ i, i < sl.length → (sl.getD i default).source = r.source
  | r, [], sl, h, i, hi => by
    simp only [slicesAux, Except.ok.injEq] at h
    subst h
    obtain rfl : i = 0 := by simpa using hi
    rfl
  | r, c :: cs, sl, h, i, hi => by
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have e1 := (succ_fwd_source hs).2
    have e2 := (succ_bwd_source hr').2
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact e1
    | i + 2, hi =>
      rw [List.getD_cons_succ, List.getD_cons_succ, slices_source htl i (by simpa using hi), e2, e1]

theorem checkR_cones {cones : List (Cone R)} {d d' : DiagN D R}
    (h : (succOps o).checkR cones d = .ok d') :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ ∀ k ∈ cones, checkCone o sl k = .ok () := by
  change (do
    let sl ← slicesAux o d.source d.cospans
    let cs ← spliceFwd o 0 cones d.cospans
    checkCones o sl 0 cones
    pure { d with cospans := cs }) = Except.ok d' at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, hcc, -⟩ := bind_ok.mp h
  exact ⟨sl, hsl, checkCones_mem hcc⟩

end Walk

/-! ## The resolution theorem -/

/-- The checks on a presentation under which checked, typed, unit-free 2-diagrams resolve. -/
structure Resolvable : Prop where
  lawful : LabelLawful P.sig
  nondeg : ConesNondeg P
  normal : ConesNormal P
  bdTyped : BdTyped P
  atomBdry : AtomBdry P
  atom1Letter : Atom1Letter P
  atomCone : AtomCone P

variable {P}

/-- Cone targets raise a 2-generator. -/
def RaisesTwo (x : Cospan (Rew 0)) : Prop :=
  ∃ y g l, (show Rew0 from x.fwd) = .step y g l ∧ g.gen.dim = 2

/-- The letters of a regular slice are typed and raise no 2-generator. -/
theorem slice_letters (hR : Resolvable P) {d : Diag 2} (hd : d.check P.sig = .ok ())
    (ht : LocalTyped P 2 d) {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl) {i : Nat}
    {r : Diag 1} (hr : sl[2 * i]? = some r) {c : Cospan (Rew 0)}
    (hc : c ∈ (show DiagN Cell0 Rew0 from r).cospans) :
    (∃ a L, letter? P a c = some L) ∧ ¬ RaisesTwo c := by
  rcases slice_word hR.lawful hR.nondeg hR.normal hd ht hsl hr hc with
    rfl | ⟨x, y, g, sp, tp, rfl, -, -, -, e, he, hce⟩
  · refine ⟨⟨0, .unit, rfl⟩, ?_⟩
    rintro ⟨_, _, _, h, -⟩
    cases h
  · obtain ⟨a, b, -, hl⟩ := hR.atom1Letter _ _ (atom1_of_coneOf P he hce)
    refine ⟨⟨a, _, hl⟩, ?_⟩
    rintro ⟨y', g', l', h, hdim⟩
    obtain ⟨-, rfl, -⟩ := Rew0.step.inj h
    have := coneOf_dim he
    omega

/-- **One cospan is a height.** A cospan of a checked, typed, unit-free 2-diagram, out of the
regular slice `W` (a typed word from `a` to `b`), reads as a height whose code is the cospan,
which splits `W`, and which produces the next regular slice. -/
theorem height_of_typed (hR : Resolvable P) {d : Diag 2} (hd : d.check P.sig = .ok ())
    (ht : LocalTyped P 2 d) {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩)
    {j : Nat} {c : Cospan (Rew 1)} (hc : d.cospans[j]? = some c) {W W' : Diag 1}
    (hW : sl[2 * j]? = some W) (hW' : sl[2 * (j + 1)]? = some W') {b : Nat}
    (hwb : wEnd P W.src.gen.id W.cospans = some b) :
    ∃ es, readHeight c = some es ∧ heightCode P es = some c ∧
      Split P W.src.gen.id b W.cospans es ∧ seqApply P W.cospans es.reverse = W'.cospans := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  have hsl' : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from d).source
      (show DiagN (Diag 1) (Rew 1) from d).cospans = .ok sl := hsl
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  rw [hsl'] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen := (slicesAux_spec hsl').1
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have getD_of : ∀ i (r : Diag 1), sl[i]? = some r → sl.getD i default = r := fun i r h => by
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
  have eW := getD_of _ _ hW
  have eW' := getD_of _ _ hW'
  -- the two legs
  have hfA := hok.fwd_ok j hjl
  rw [hcj, eW] at hfA
  have hsp := (slicesAux_spec hsl').2 j hjl
  rw [hcj, eW, eW'] at hsp
  obtain ⟨hF, -⟩ := succ_fwd_source hsp.1
  obtain ⟨hBw, -⟩ := succ_bwd_source hsp.2
  obtain ⟨pts, hpts, hcones⟩ := checkR_cones hfA
  have hcount := cone_count hR.lawful hR.nondeg hR.normal hd ht hsl hU hc
  -- the cones
  have hat : ∀ (q : Nat) (k : Cone Rew0), (show List (Cone Rew0) from c.fwd)[q]? = some k →
      ∃ (x : Cell0) (g : Cell0) (l : Option FrameLabel) (a : Diag 2) (kb : Cone Rew0),
        k.body.target.fwd = .step x g l ∧ coneOf P g.gen = some ⟨2, a⟩ ∧
        (show List (Cone Rew0) from c.bwd)[q]? = some kb ∧
        atom2 P g.gen.id = some ⟨Rew.mk [{ k with index := 0 }], Rew.mk [{ kb with index := 0 }]⟩ := by
    intro q k hk
    obtain ⟨x, g, l, a, kb, hst, hco, hkb, -, hcs⟩ :=
      cone_atomic hR.lawful hR.nondeg hR.normal hd ht hsl hU hc hk
    exact ⟨x, g, l, a, kb, hst, hco, hkb, atom2_of_coneOf P hco hcs⟩
  have hpair : ∀ (q : Nat) (k kb : Cone Rew0), (show List (Cone Rew0) from c.fwd)[q]? = some k →
      (show List (Cone Rew0) from c.bwd)[q]? = some kb → ∃ i, AtomPair P k kb i := by
    intro q k kb hk hkb
    obtain ⟨x, g, l, a, kb', hst, -, hkb', hatom⟩ := hat q k hk
    rw [hkb] at hkb'
    obtain rfl := Option.some.inj hkb'
    exact ⟨g.gen.id, by simp [readCone, hst], hatom⟩
  -- facts about the atomic cone of the generator of a forward cone
  have hatomc : ∀ (q : Nat) (k kb : Cone Rew0), (show List (Cone Rew0) from c.fwd)[q]? = some k →
      (show List (Cone Rew0) from c.bwd)[q]? = some kb →
      kb.body.target = k.body.target ∧ RaisesTwo k.body.target ∧
      ∀ i s t, readCone k = some (k.index, i) → bd2 P .cell i = some (s, t) →
        ∃ g l, k.body.target.fwd = .step s.src g l := by
    intro q k kb hk hkb
    obtain ⟨x, g, l, a, kb', hst, hco, hkb', hatom⟩ := hat q k hk
    rw [hkb] at hkb'
    obtain rfl := Option.some.inj hkb'
    have hrd : readCone k = some (k.index, g.gen.id) := by simp [readCone, hst]
    obtain ⟨s, t, hbd, -, -⟩ := AtomPair.bdry P hR.atomBdry ⟨hrd, hatom⟩
    obtain ⟨hK1, hK2⟩ := hR.atomCone _ _ s t hatom hbd { k with index := 0 }
      (List.mem_singleton_self _) { kb with index := 0 } (List.mem_singleton_self _)
    refine ⟨hK1, ⟨x, g, l, hst, coneOf_dim hco⟩, fun i s' t' hi hst' => ?_⟩
    rw [hrd] at hi
    obtain rfl : g.gen.id = i := (Prod.mk.inj (Option.some.inj hi)).2
    rw [hbd] at hst'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
    exact hK2
  have hw : ∀ x ∈ W.cospans, ¬ RaisesTwo x := fun x hx =>
    (slice_letters hR hd ht hsl hW hx).2
  have hw' : ∀ x ∈ W'.cospans, ¬ RaisesTwo x := fun x hx =>
    (slice_letters hR hd ht hsl hW' hx).2
  have hpl := placed_of_splice (ops P.sig 0) RaisesTwo _ _ 0 0 _ _ _ hF hBw hcount.symm
    (fun q k kb hk hkb => ⟨(hatomc q k kb hk hkb).1, (hatomc q k kb hk hkb).2.1⟩) hw hw'
  -- the points of the slice
  have hptsl := (slicesAux_spec hpts).1
  have hwe := wEnd_slice P hpts (fun x hx => (slice_letters hR hd ht hsl hW hx).1)
  have hpt : ∀ k ∈ (show List (Cone Rew0) from c.fwd), ∀ i s t, readCone k = some (k.index, i) →
      bd2 P .cell i = some (s, t) →
      wEnd P W.src.gen.id (W.cospans.take k.index) = some s.src.gen.id := by
    intro k hk i s t hi hst
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hk
    have hqb : q < (show List (Cone Rew0) from c.bwd).length := by
      rw [hcount]; exact (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨-, -, hpos⟩ := hatomc q k _ hq (List.getElem?_eq_getElem hqb)
    obtain ⟨g, l, hstep⟩ := hpos i s t hi hst
    obtain ⟨r₀, -, ts, h0, -, hts, -⟩ := checkCone_target (hcones k hk)
    have hlt := lt_of_nthE h0
    rw [nthE_of_lt hlt] at h0
    obtain rfl := Except.ok.inj h0
    rw [hstep] at hts
    rcases checkR0_cases hts with ⟨h1, -⟩ | ⟨l', h1, -⟩
    · cases h1
    · obtain ⟨e1, -, -⟩ := Rew0.step.inj h1
      exact (hwe k.index (by omega)).trans
        (congrArg (fun z : Cell0 => some z.gen.id) e1.symm)
  obtain ⟨es, hr, hh, hS, happ⟩ := height_of_placed P hR.bdTyped hR.atomBdry
    (fun n => wEnd P W.src.gen.id (W.cospans.take n)) hpl (S := 0) (T := 0) hpair hpt
    (fun n => by simp) hwb rfl
  rw [shiftEvs_zero] at hr hh
  refine ⟨es, hr, ?_, hS, happ⟩
  simp only [heightCode, hh, Option.map_some]
  rfl

/-- **The resolution theorem.** The cospans of a checked, locally typed 2-diagram with no
weak unit in any slice form an `HChain`, from its source word to its last slice. -/
theorem hchain_of_typed (hR : Resolvable P) {d : Diag 2} (hd : d.check P.sig = .ok ())
    (ht : LocalTyped P 2 d) {sl : List (Diag 1)} (hsl : d.slices P.sig = .ok sl)
    (hU : ∀ s ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from s).cospans, x ≠ ⟨.id, .id⟩) :
    ∃ b, HChain P d.src.src.gen.id b d.src.cospans d.cospans
      (sl.getD (2 * d.cospans.length) default).cospans := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  have hsl' : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from d).source
      (show DiagN (Diag 1) (Rew 1) from d).cospans = .ok sl := hsl
  obtain ⟨sl'', hsl'', hok⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  rw [hsl'] at hsl''
  obtain rfl := Except.ok.inj hsl''
  have hlen : sl.length = 2 * d.cospans.length + 1 := (slicesAux_spec hsl').1
  have hget : ∀ i, i < sl.length → sl[i]? = some (sl.getD i default) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hsrc : ∀ i, i < sl.length → (sl.getD i default).src = d.src.src := fun i hi =>
    slices_source hsl' i hi
  -- the end point
  have h0 : sl.getD 0 default = d.src := slicesAux_head hsl'
  have hc0 := hok.reg_ok 0 (Nat.zero_le _)
  rw [Nat.mul_zero, h0] at hc0
  obtain ⟨pts, hpts, -⟩ := checkD_slices (o := ops0 P.sig) (fwdSound_ops0 P.sig) hc0
  have hW0 : sl[2 * 0]? = some d.src := (hget 0 (by omega)).trans (by rw [h0])
  have hwe := wEnd_slice P hpts (fun x hx => (slice_letters hR hd ht hsl
    (i := 0) (r := d.src) hW0 hx).1) d.src.cospans.length le_rfl
  rw [List.take_length] at hwe
  refine ⟨(pts.getD (2 * d.src.cospans.length) default).gen.id, ?_⟩
  -- the chain, from the top
  have key : ∀ m j, j + m = d.cospans.length →
      wEnd P d.src.src.gen.id (sl.getD (2 * j) default).cospans = some
        (pts.getD (2 * d.src.cospans.length) default).gen.id →
      HChain P d.src.src.gen.id (pts.getD (2 * d.src.cospans.length) default).gen.id
        (sl.getD (2 * j) default).cospans (d.cospans.drop j)
        (sl.getD (2 * d.cospans.length) default).cospans := by
    intro m
    induction m with
    | zero =>
      intro j hj hw
      obtain rfl : j = d.cospans.length := by omega
      rw [List.drop_length]
      exact HChain.nil hw
    | succ m ih =>
      intro j hj hw
      have hjl : j < d.cospans.length := by omega
      rw [List.drop_eq_getElem_cons hjl]
      have hs := hsrc (2 * j) (by omega)
      rw [← hs] at hw
      obtain ⟨es, hr, hcode, hS, happ⟩ := height_of_typed hR hd ht hsl hU
        (List.getElem?_eq_getElem hjl) (hget (2 * j) (by omega)) (hget (2 * (j + 1)) (by omega)) hw
      rw [hs] at hS
      refine HChain.cons hr hcode hS ?_
      rw [happ]
      refine ih (j + 1) (by omega) ?_
      have := (Split.seqOK P hS).2
      rwa [happ] at this
  have := key d.cospans.length 0 (by omega) (by rw [Nat.mul_zero, h0]; exact hwe)
  rwa [Nat.mul_zero, h0, List.drop_zero] at this

/-- Decide that no slice of a 2-diagram has a weak unit. -/
def unitFree (sig : Signature) (d : Diag 2) : Bool :=
  match d.slices sig with
  | .ok sl => sl.all fun r =>
    (show DiagN Cell0 Rew0 from r).cospans.all fun x => decide (x ≠ ⟨.id, .id⟩)
  | .error _ => true

theorem unitFree_sound {sig : Signature} {d : Diag 2} (h : unitFree sig d = true)
    {sl : List (Diag 1)} (hsl : d.slices sig = .ok sl) :
    ∀ r ∈ sl, ∀ x ∈ (show DiagN Cell0 Rew0 from r).cospans, x ≠ ⟨.id, .id⟩ := by
  intro r hr x hx
  simp only [unitFree, hsl, List.all_eq_true, decide_eq_true_eq] at h
  exact h r hr x hx

/-- **Checked, typed, unit-free 2-cells resolve.** -/
theorem Cell.resolveH?_isSome_of_typed (hR : Resolvable P) {s t : Diag 1} (c : Cell P 2 s t)
    (ht : LocalTyped P 2 c.code)
    (hU : unitFree P.sig c.code = true) :
    (Cell.resolveH? c).isSome := by
  let _ := Diagram.Internal.instInhabitedDiag 1
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hb := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hs, htg⟩ := hb
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hd
  have hsl' : c.code.slices P.sig = .ok sl := hsl
  obtain ⟨b, hch⟩ := hchain_of_typed hR hd ht hsl' (unitFree_sound hU hsl')
  have hlen : sl.length = 2 * c.code.cospans.length + 1 := (slicesAux_spec hsl).1
  have hlast : sl.getD (2 * c.code.cospans.length) default = t := by
    simp only [Diag.tgt, hsl', bind, Except.bind] at htg
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel] at htg
    rw [List.getD_eq_getElem?_getD]
    split at htg
    · rename_i x hx
      simp only [pure, Except.pure, Except.ok.injEq] at htg
      rw [hx, Option.getD_some, htg]
    · cases htg
  rw [hlast, hs] at hch
  exact Cell.resolveH?_isSome P c hch

end Diagram.Internal.Eval
