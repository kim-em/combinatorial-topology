module

public import Diagram.Typing.Tensor
public import Diagram.Typing.RewMap

/-!
# Diagram.Typing.CheckLift — checking in a context

The checks one level up only read the slices a cone reaches. So a checked rewrite stays checked
when the diagram is extended on the right (`checkR_append`) or on the left, with the cones
moved up (`checkR_prepend`), and diagrams glue along a common slice (`checkD_append`).
Checked rewrites keep the end of the walk (`walkEnd_checkR`).

`walkCheck_map` lifts a context operation that commutes with checking one level up, on the
walks of a diagram, under a side condition preserved by checked rewrites.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Internal

section Transport

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- Chains only read the slices they reach, so they move with the slices. -/
theorem chain_transport {sl sl' : List D} {ts : D} {k : Nat}
    (hag : ∀ i, i < sl.length → sl'.getD (i + 2 * k) default = sl.getD i default)
    (hlen : sl.length + 2 * k ≤ sl'.length) {q : Nat} {cs : List (Cospan R)} {ss rs : List R}
    (h : Chain o sl ts q cs ss rs) : Chain o sl' ts (q + k) cs ss rs := by
  induction h with
  | nil q ρ h1 h2 =>
    refine .nil _ _ (by omega) ?_
    rw [show 2 * (q + k) = 2 * q + 2 * k by omega, hag _ h1]; exact h2
  | cons q c cs s ss ρ ρ' rest h1 h2 h3 h4 h5 _ ih =>
    have e0 : sl'.getD (2 * (q + k)) default = sl.getD (2 * q) default := by
      rw [show 2 * (q + k) = 2 * q + 2 * k by omega, hag _ (by omega)]
    have e1 : sl'.getD (2 * (q + k) + 1) default = sl.getD (2 * q + 1) default := by
      rw [show 2 * (q + k) + 1 = 2 * q + 1 + 2 * k by omega, hag _ (by omega)]
    have e2 : sl'.getD (2 * (q + k + 1)) default = sl.getD (2 * (q + 1)) default := by
      rw [show 2 * (q + k + 1) = 2 * (q + 1) + 2 * k by omega, hag _ h1]
    refine .cons _ c cs s ss ρ ρ' rest (by omega) (by rw [e0]; exact h2) (by rw [e1]; exact h3)
      (by rw [e0]; exact h4) (by rw [e2]; exact h5) ?_
    rw [show q + k + 1 = q + 1 + k by omega]; exact ih

/-- A checked cone stays checked against slices that contain its slices, moved up by `k`. -/
theorem checkCone_transport {sl sl' : List D} {k : Nat}
    (hag : ∀ i, i < sl.length → sl'.getD (i + 2 * k) default = sl.getD i default)
    (hlen : sl.length + 2 * k ≤ sl'.length) {c : Cone R} (h : checkCone o sl c = .ok ()) :
    checkCone o sl' ⟨c.index + k, c.body⟩ = .ok () := by
  obtain ⟨hid, ts, h1, h2, h3, h4, h5⟩ := checkCone_iff.mp h
  obtain ⟨-, -, l3, l4⟩ := h5.lengths
  refine checkCone_iff.mpr ⟨hid, ts, ?_, ?_, h3, h4, chain_transport hag hlen h5⟩
  · show o.checkR _ (sl'.getD (2 * (c.index + k)) default) = _
    rw [show 2 * (c.index + k) = 2 * c.index + 2 * k by omega, hag _ l4]; exact h1
  · show o.checkR _ (sl'.getD (2 * (c.index + k + c.body.source.length)) default) = _
    rw [show 2 * (c.index + k + c.body.source.length) =
      2 * (c.index + c.body.source.length) + 2 * k by omega, hag _ l3]
    exact h2

theorem checkCones_transport {sl sl' : List D} {k : Nat}
    (hag : ∀ i, i < sl.length → sl'.getD (i + 2 * k) default = sl.getD i default)
    (hlen : sl.length + 2 * k ≤ sl'.length) {i j : Nat} {cones : List (Cone R)}
    (h : checkCones o sl i cones = .ok ()) : checkCones o sl' j (shiftC k cones) = .ok () := by
  refine checkCones_of_mem fun c hc => ?_
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact checkCone_transport hag hlen (checkCones_mem h c' hc')

end Transport

theorem shiftC_zero {R : Type} (cones : List (Cone R)) : shiftC 0 cones = cones := by
  simp [shiftC]

section Context

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

omit [Inhabited D] in
theorem checkR_parts {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') : ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧
      spliceFwd o 0 cones d.cospans = .ok d'.cospans ∧ checkCones o sl 0 cones = .ok () ∧
      d' = ⟨d.source, d'.cospans⟩ := by
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 cones d.cospans
      checkCones o sl 0 cones
      pure { d with cospans := cs }) = Except.ok d' at h
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨u, hcc, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  cases u
  exact ⟨sl, hsl, hcs, hcc, rfl⟩

omit [Inhabited D] in
theorem checkR_of_parts {d : DiagN D R} {cones : List (Cone R)} {sl : List D}
    {cs : List (Cospan R)} (hsl : slicesAux o d.source d.cospans = .ok sl)
    (hcs : spliceFwd o 0 cones d.cospans = .ok cs) (hcc : checkCones o sl 0 cones = .ok ()) :
    (succOps o).checkR cones d = .ok ⟨d.source, cs⟩ := by
  change (do
      let sl ← slicesAux o d.source d.cospans
      let cs ← spliceFwd o 0 cones d.cospans
      checkCones o sl 0 cones
      pure { d with cospans := cs }) = _
  simp only [hsl, hcs, hcc, bind, Except.bind, pure, Except.pure]

/-- **A checked rewrite stays checked in a right context.** -/
theorem checkR_append {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') {r' : D} {bs : List (Cospan R)} {slb : List D}
    (hl : walkEnd o d.source d.cospans = .ok r') (hb : slicesAux o r' bs = .ok slb) :
    (succOps o).checkR cones ⟨d.source, d.cospans ++ bs⟩ = .ok ⟨d.source, d'.cospans ++ bs⟩ := by
  obtain ⟨sl, hsl, hcs, hcc, -⟩ := checkR_parts h
  have hl' : sl.getLast? = some r' := by
    have := slicesAux_getLast o d.source d.cospans
    rw [hl, hsl] at this; simpa [Except.map] using this
  have hsl' := slicesAux_append o hsl hl' hb
  have hcc' := checkCones_transport (k := 0) (sl' := sl ++ slb.tail)
    (fun i hi => by simp only [Nat.mul_zero, Nat.add_zero, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]) (by simp) (j := 0) hcc
  rw [shiftC_zero] at hcc'
  exact checkR_of_parts hsl' (spliceFwd_append o cones 0 _ bs _ hcs) hcc'

/-- **A checked rewrite stays checked in a left context**, moved up past it. -/
theorem checkR_prepend {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).checkR cones d = .ok d') {r : D} {as : List (Cospan R)}
    (ha : walkEnd o r as = .ok d.source) :
    (succOps o).checkR (shiftC as.length cones) ⟨r, as ++ d.cospans⟩ =
      .ok ⟨r, as ++ d'.cospans⟩ := by
  obtain ⟨sl, hsl, hcs, hcc, -⟩ := checkR_parts h
  obtain ⟨sla, hsla, hla⟩ := slicesAux_ok_of_walkEnd o ha
  have hsl' := slicesAux_append o hsla hla hsl
  have hlen := (slicesAux_spec hsla).1
  have hlen' := (slicesAux_spec hsl).1
  have hh := slicesAux_head hsl
  have hcc' := checkCones_transport (k := as.length) (sl' := sla ++ sl.tail)
    (fun i hi => by
      rw [getD_append_tail]
      split
      · have : i = 0 := by omega
        subst this
        rw [Nat.zero_add, hh]
        exact getD_last_of_getLast? (by omega) hla
      · congr 1; omega)
    (by simp; omega) (j := 0) hcc
  exact checkR_of_parts hsl' (spliceFwd_prepend o hcs as) hcc'

omit [Inhabited D] in
theorem bwd_append {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).bwd cones d = .ok d') (bs : List (Cospan R)) :
    (succOps o).bwd cones ⟨d.source, d.cospans ++ bs⟩ = .ok ⟨d'.source, d'.cospans ++ bs⟩ := by
  change (do let cs ← spliceBwd o 0 cones d.cospans; pure { d with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [succOps, spliceBwd_append o cones 0 _ bs _ hcs, bind, Except.bind, pure, Except.pure]

omit [Inhabited D] in
theorem bwd_prepend {d d' : DiagN D R} {cones : List (Cone R)}
    (h : (succOps o).bwd cones d = .ok d') (r : D) (as : List (Cospan R)) :
    (succOps o).bwd (shiftC as.length cones) ⟨r, as ++ d.cospans⟩ = .ok ⟨r, as ++ d'.cospans⟩ := by
  change (do let cs ← spliceBwd o 0 cones d.cospans; pure { d with cospans := cs }) = _ at h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [succOps, spliceBwd_prepend o hcs as, bind, Except.bind, pure, Except.pure]

omit [Inhabited D] in
/-- **Checked diagrams glue** along a common slice. -/
theorem checkD_append (hf : FwdSound o) {r r' : D} {a b : List (Cospan R)}
    (ha : (succOps o).checkD ⟨r, a⟩ = .ok ()) (he : walkEnd o r a = .ok r')
    (hb : (succOps o).checkD ⟨r', b⟩ = .ok ()) : (succOps o).checkD ⟨r, a ++ b⟩ = .ok () := by
  change (do o.checkD r; walkCheck o 0 r a) = Except.ok () at ha
  change (do o.checkD r'; walkCheck o 0 r' b) = Except.ok () at hb
  obtain ⟨u, hu, ha⟩ := bind_ok.mp ha
  obtain ⟨v, -, hb⟩ := bind_ok.mp hb
  change (do o.checkD r; walkCheck o 0 r (a ++ b)) = _
  rw [hu]
  cases u
  change walkCheck o 0 r (a ++ b) = _
  rw [walkCheck_append o hf ha he]
  exact walkCheck_index o hb

omit [Inhabited D] in
/-- **Checked diagrams split** at any position. -/
theorem checkD_split (hf : FwdSound o) {r : D} {a b : List (Cospan R)}
    (h : (succOps o).checkD ⟨r, a ++ b⟩ = .ok ()) : (succOps o).checkD ⟨r, a⟩ = .ok () ∧
      ∃ r', walkEnd o r a = .ok r' ∧ (succOps o).checkD ⟨r', b⟩ = .ok () := by
  change (do o.checkD r; walkCheck o 0 r (a ++ b)) = Except.ok () at h
  obtain ⟨⟨⟩, hu, h⟩ := bind_ok.mp h
  obtain ⟨h1, r', h2, h3⟩ := walkCheck_split o hf h
  refine ⟨?_, r', h2, ?_⟩
  · change (do o.checkD r; walkCheck o 0 r a) = _
    rw [hu]; exact h1
  · change (do o.checkD r'; walkCheck o 0 r' b) = _
    rw [checkD_walkEnd hf hu h1 h2]; exact walkCheck_index o h3

end Context

section Ends

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

/-- Splicing checked cones keeps the end of the walk. -/
theorem walkEnd_spliceFwd (hf : FwdSound o) (hb : BwdComplete o) (sl : List D) :
    ∀ (cones : List (Cone R)) (pos : Nat) (r : D) (cs cs' : List (Cospan R)),
      spliceFwd o pos cones cs = .ok cs' → (∀ c ∈ cones, checkCone o sl c = .ok ()) →
      (∀ j, j ≤ cs.length → walkEnd o r (cs.take j) = .ok (sl.getD (2 * (pos + j)) default)) →
      walkEnd o r cs' = walkEnd o r cs := by
  intro cones
  induction cones with
  | nil => intro pos r cs cs' h _ _; simp [spliceFwd] at h; subst h; rfl
  | cons c cones ih =>
    intro pos r cs cs' h hcones hE
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ite_false] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ite_false] at h
    obtain ⟨tail, htail, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨r₀, rₘ, ts, h0, hm, hts, hts'⟩ := checkCone_target (hcones c (by simp))
    have hA : walkEnd o r (cs.take (c.index - pos)) = .ok r₀ := by
      have := hE (c.index - pos) (by omega)
      rwa [show pos + (c.index - pos) = c.index by omega, nthE_getD h0] at this
    have hAB : walkEnd o r (cs.take (c.index - pos + c.body.source.length)) = .ok rₘ := by
      have := hE (c.index - pos + c.body.source.length) (by omega)
      rwa [show pos + (c.index - pos + c.body.source.length) = c.index + c.body.source.length by
        omega, nthE_getD hm] at this
    have hcs : cs = cs.take (c.index - pos + c.body.source.length) ++
        cs.drop (c.index - pos + c.body.source.length) := (List.take_append_drop _ _).symm
    have ht : walkEnd o r₀ [c.body.target] = .ok rₘ := by
      simp [walkEnd, hf _ _ _ hts, hb _ _ _ hts', bind, Except.bind]
    have hdrop : (cs.drop (c.index - pos)).drop c.body.source.length =
        cs.drop (c.index - pos + c.body.source.length) := by rw [List.drop_drop]
    rw [hdrop] at htail
    have hrest := ih (c.index + c.body.source.length) rₘ _ tail htail
      (fun c' hc' => hcones c' (by simp [hc'])) (fun j hj => by
        have := hE (c.index - pos + c.body.source.length + j) (by simp at hj; omega)
        rw [show cs.take (c.index - pos + c.body.source.length + j) =
            cs.take (c.index - pos + c.body.source.length) ++
              (cs.drop (c.index - pos + c.body.source.length)).take j by
            rw [List.take_add], walkEnd_append, hAB] at this
        simpa [bind, Except.bind, show pos + (c.index - pos + c.body.source.length + j) =
          c.index + c.body.source.length + j by omega] using this)
    conv_rhs => rw [hcs, walkEnd_append, hAB]
    rw [walkEnd_append, hA, show c.body.target :: tail = [c.body.target] ++ tail from rfl]
    simp only [bind, Except.bind]
    rw [walkEnd_append, ht]
    exact hrest

/-- **Checked rewrites keep the end of the walk**, one level up. -/
theorem walkEnd_checkR (hf : FwdSound o) (hb : BwdComplete o) {d d' : DiagN D R}
    {cones : List (Cone R)} (h : (succOps o).checkR cones d = .ok d') :
    walkEnd o d'.source d'.cospans = walkEnd o d.source d.cospans := by
  obtain ⟨sl, hsl, hcs, hcc, hd'⟩ := checkR_parts h
  rw [hd']
  exact walkEnd_spliceFwd hf hb sl cones 0 d.source _ _ hcs (checkCones_mem hcc)
    (fun j hj => by simpa using walkEnd_take hsl j hj)

/-- **Globularity along a checked walk**: every slice of a checked diagram one level up has the
same source and the same walk end. -/
theorem walk_glob (hf : FwdSound o) (hb : BwdComplete o) :
    ∀ (cs : List (Cospan (List (Cone R)))) (i : Nat) (r t : DiagN D R),
      walkCheck (succOps o) i r cs = .ok () → walkEnd (succOps o) r cs = .ok t →
      t.source = r.source ∧ walkEnd o t.source t.cospans = walkEnd o r.source r.cospans
  | [], _, r, t, _, he => by simp only [walkEnd, Except.ok.injEq] at he; subst he; simp
  | c :: cs, i, r, t, h, he => by
    simp only [walkCheck] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, -, h⟩ := bind_ok.mp h
    obtain ⟨s', hs', hw⟩ := bind_ok.mp h
    rw [withCtx_ok] at hs hr' hs'
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at hw
    · simp only [hne, ite_false] at hw
      have e := not_not.mp hne
      subst e
      simp only [walkEnd, fwdSound_succOps o _ _ _ hs, hr', bind, Except.bind] at he
      obtain ⟨h1, h2⟩ := walk_glob hf hb cs (i + 1) r' t hw he
      obtain ⟨-, -, -, -, hsd⟩ := checkR_parts hs
      obtain ⟨-, -, -, -, hsd'⟩ := checkR_parts hs'
      have e1 : s'.source = r.source := by rw [hsd]
      have e2 : s'.source = r'.source := by rw [hsd']
      refine ⟨by rw [h1, ← e2, e1], ?_⟩
      rw [h2, ← walkEnd_checkR hf hb hs', walkEnd_checkR hf hb hs]

end Ends

section Map

variable {D R : Type} {o : LevelOps D R}

/-- **Walks in a context.** An operation `φ` on objects and `ρ` on rewrites that commutes with
checking, under a side condition `Q` that checked rewrites keep, maps checked walks to checked
walks. -/
theorem walkCheck_map {φ : D → D} {ρ : R → R} {Q : D → Prop}
    (hR : ∀ r x y, o.checkD x = .ok () → Q x → o.checkR r x = .ok y →
      o.checkR (ρ r) (φ x) = .ok (φ y))
    (hQ : ∀ r x y, o.checkD x = .ok () → o.checkR r x = .ok y → (Q x ↔ Q y))
    (hB : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y))
    (hD : ∀ x, o.checkD x = .ok () → Q x → o.checkD (φ x) = .ok ()) :
    ∀ (cs : List (Cospan R)) (i : Nat) (r : D), o.checkD r = .ok () → Q r →
      walkCheck o i r cs = .ok () → walkCheck o i (φ r) (cs.map (cmap ρ)) = .ok ()
  | [], _, _, _, _, _ => rfl
  | c :: cs, i, r, hr, hq, h => by
    let _ := o.decD
    simp only [walkCheck] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨⟨⟩, hu, h⟩ := bind_ok.mp h
    obtain ⟨s', hs', hw⟩ := bind_ok.mp h
    rw [withCtx_ok] at hs hr' hu hs'
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at hw
    · simp only [hne, ite_false] at hw
      have e := not_not.mp hne
      rw [e] at hs'
      have hq' : Q r' := (hQ _ _ _ hu hs').mpr ((hQ _ _ _ hr hs).mp hq)
      simp only [List.map_cons, walkCheck, withCtx, cmap, hR _ _ _ hr hq hs, hB _ _ _ hr',
        hD _ hu hq', hR _ _ _ hu hq' hs', bind, Except.bind, ne_eq, not_true_eq_false, ite_false]
      exact walkCheck_map hR hQ hB hD cs (i + 1) r' hu hq' hw

/-- The checked objects one level up, in a context. -/
theorem checkD_map {φ : D → D} {ρ : R → R} {Q : D → Prop}
    (hR : ∀ r x y, o.checkD x = .ok () → Q x → o.checkR r x = .ok y →
      o.checkR (ρ r) (φ x) = .ok (φ y))
    (hQ : ∀ r x y, o.checkD x = .ok () → o.checkR r x = .ok y → (Q x ↔ Q y))
    (hB : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y))
    (hD : ∀ x, o.checkD x = .ok () → Q x → o.checkD (φ x) = .ok ()) {d : DiagN D R}
    (hd : (succOps o).checkD d = .ok ()) (hq : Q d.source) :
    (succOps o).checkD ⟨φ d.source, d.cospans.map (cmap ρ)⟩ = .ok () := by
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  change (do o.checkD (φ d.source); walkCheck o 0 (φ d.source) (d.cospans.map (cmap ρ))) = _
  rw [hD _ hu hq]
  exact walkCheck_map hR hQ hB hD _ 0 _ hu hq hw

end Map

end Diagram.Typing
