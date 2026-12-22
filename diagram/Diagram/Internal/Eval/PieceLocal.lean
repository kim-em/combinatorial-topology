module

public import Diagram.Internal.Eval.ColItem
public import Diagram.Typing.ConeSpec
public import Diagram.Typing.AttachUp
public import Diagram.Typing.ConeApex

/-!
# Diagram.Internal.Eval.PieceLocal — the local slices of the pieces of a merge cone (K2, MergeCover)

The atomic cones of positive-dimensional generators come from their declarations
(`coneOf_decl`, `coneOf_slices`), so their outer regular slices are the declared boundary
(`coneOf_bd3`, `coneOf_bd2`), and their single cospan is `atom3` (`atom3_of_coneOf`). The slices
of the code of an event list over a word have the lengths of the words it passes through
(`slices_seq`, via `ev_splice` and `atom2_splice`). So the local regular and singular slices of a
3-cell piece (`cell_local`) and of a passive piece (`ev_local`) have the piece's local lengths,
and its local events code its local source cospans. Declared 3-dimensional boundaries are
globular (`bd3_glob`), so the target of a 3-cell has the source word of its source.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- The declaration behind the atomic cone of a positive-dimensional generator. -/
theorem coneOf_decl {g : Gen} {n : Nat} {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩) :
    ∃ s t : Diag n, ∃ name inv e rows sig₀,
      P.pres.gens[g.id]? = some ⟨name, .cell, some ⟨n, s, t⟩, inv⟩ ∧
      compileCell sig₀ g n s t inv = .ok (e, rows, cg) ∧
      SigExt { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows } P.sig := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · rename_i hdim
      obtain rfl := Option.some.inj h
      obtain ⟨decl, s₀, s₁, hdecl, hd, hext⟩ := cones_spec P hgc
      rcases compileDecl_inv hd with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ |
          ⟨n', s, t, e, rows, d, hb, hk, hc, rfl, h0⟩
      · simp at h0
      · cases h0
      · obtain ⟨hn, h1⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h0)
        obtain rfl : n = n' := by omega
        obtain rfl := eq_of_heq h1
        have hg : (⟨g.id, n + 1⟩ : Gen) = g := by cases g; simp_all
        rw [hg] at hc
        refine ⟨s, t, decl.name, decl.invertible, e, rows, s₀, ?_, hc, hext⟩
        rw [hdecl]
        obtain ⟨nm, k, bd, iv⟩ := decl
        simp only at hb hk
        subst hb hk
        rfl
    · cases h
  · cases h

/-- The slices of the atomic cone of a positive-dimensional generator: its declared source, a
singular slice, and its declared target. -/
theorem coneOf_slices {g : Gen} {n : Nat} {cg : Diag (n + 1)} (h : coneOf P g = some ⟨n + 1, cg⟩) :
    ∃ s t : Diag n, ∃ name inv, P.pres.gens[g.id]? = some ⟨name, .cell, some ⟨n, s, t⟩, inv⟩ ∧
      ∀ sla, cg.slices P.sig = .ok sla → ∃ m, sla = [s, m, t] := by
  obtain ⟨s, t, name, inv, e, rows, sig₀, hdecl, hc, -⟩ := coneOf_decl h
  obtain ⟨-, ⟨ls, lt, fwd, bwd, -, -, rfl⟩, -, htgt, -⟩ := compileCell_inv hc
  refine ⟨s, t, name, inv, hdecl, fun sla hsla => ?_⟩
  rw [slices_sig P.sig { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }] at hsla
  unfold Diag.tgt at htgt
  rw [hsla] at htgt
  simp only [Diag.slices, Diag.mk] at hsla
  simp only [slicesAux, bind, Except.bind] at hsla
  split at hsla
  · cases hsla
  rename_i m hm
  split at hsla
  · cases hsla
  rename_i r hr
  obtain rfl := (Except.ok.inj hsla).symm
  have ht : r = t := by
    simpa [bind, Except.bind, pure, Except.pure] using htgt
  subst ht
  exact ⟨m, rfl⟩

/-! ## Compilation facts -/

/-- Every declaration of a checked presentation compiles, against some earlier signature. -/
theorem gens_spec (P : CheckedPres) {i : Nat} {decl : GenDecl} (h : P.pres.gens[i]? = some decl) :
    ∃ sig₀ r, compileDecl sig₀ i decl = .ok r := by
  have hv := P.valid
  unfold Presentation.compile at hv
  rcases hc : compileAux { gens := [] } [] 0 P.pres.gens with e | c
  · rw [hc] at hv; cases hv
  obtain ⟨-, rest, -, hlen, hj⟩ := compileAux_spec _ _ _ _ c hc
  have hi : i < rest.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨decl', s₀, s₁, h1, h2, -⟩ := hj i rest[i] (List.getElem?_eq_getElem hi)
  rw [h] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨s₀, _, by simpa using h2⟩

theorem globular_ok {sig : Signature} {n : Nat} {s t : Diag (n + 1)} {u : Unit}
    (h : globular sig (n + 1) s t = .ok u) : s.src = t.src := by
  by_contra hne
  simp only [globular, bind, Except.bind, ne_eq, hne, not_false_eq_true, ite_true] at h
  cases h

/-- A compiled declaration is globular: its source and target have the same source. -/
theorem compileDecl_glob {sig : Signature} {i : Nat} {nm : String} {k : GenKind} {n : Nat}
    {s t : Diag (n + 1)} {r : Signature × Option (Σ n, Diag n)} {iv : Bool}
    (h : compileDecl sig i ⟨nm, k, some ⟨n + 1, s, t⟩, iv⟩ = .ok r) : s.src = t.src := by
  by_contra hne
  unfold compileDecl at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | exact hne (globular_ok (by assumption))


/-- The cone over a positive-dimensional diagram is one cone consuming all of it. -/
theorem coneOver_succ_shape {g : Gen} {lab : List Height → Except CoreError FrameLabel}
    {sig : Signature} {n : Nat} {x : Diag (n + 1)} {pre : List Height} {r : Rew (n + 1)}
    (h : coneOver g lab sig (n + 1) x pre = .ok r) :
    ∃ body : ConeBody (Rew n), (show List (Cone (Rew n)) from r) = [⟨0, body⟩] ∧
      body.source = (show DiagN (Diag n) (Rew n) from x).cospans := by
  simp only [coneOver, bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨_, rfl, rfl⟩)


/-- The atomic cone of a 2-generator through its slices: its forward leg splices its declared
source to one cospan, and its backward leg splices that back to its declared target. -/
theorem atom2_splice {i : Nat} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t))
    {c : Cospan (Rew 1)} (hc : atom2 P i = some c) :
    ∃ x, spliceFwd (ops P.sig 0) 0 (show List (Cone (Rew 0)) from c.fwd) s.cospans = .ok [x] ∧
      spliceBwd (ops P.sig 0) 0 (show List (Cone (Rew 0)) from c.bwd) [x] = .ok t.cospans := by
  obtain ⟨a2, ha2, hx⟩ : ∃ a2 : Diag 2, coneOf P ⟨i, 2⟩ = some ⟨2, a2⟩ ∧
      (show DiagN (Diag 1) (Rew 1) from a2).cospans = [c] := by
    unfold atom2 at hc
    rcases hd0 : P.cones[i]? with _ | _ | ⟨k, dd⟩ <;> rw [hd0] at hc <;> try cases hc
    by_cases hk : k = 2
    · subst hk
      simp only [asDim, dite_true] at hc
      split at hc
      · rename_i c' hc'
        obtain rfl := Option.some.inj hc
        refine ⟨dd, ?_, hc'⟩
        unfold coneOf
        rw [show (⟨i, 2⟩ : Gen).id = i from rfl, hd0]
        simp
      · cases hc
    · simp [asDim, hk] at hc
  obtain ⟨s', t', name, inv, e, rows, sig₀, hdecl, hcc, -⟩ := coneOf_decl (n := 1) ha2
  have e2 : bd2 P .cell i = some (s', t') := by simp [bd2, hdecl]
  rw [hst] at e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  obtain ⟨-, ⟨ls, lt, fwd, bwd, hf, -, rfl⟩, -, htgt, -⟩ := compileCell_inv hcc
  have hcx : c = ⟨fwd, bwd⟩ := by
    have := hx; simp only [Diag.mk] at this
    exact (List.cons.inj this).1.symm
  subst hcx
  obtain ⟨body, hfwd, hsrc⟩ := coneOver_succ_shape hf
  have hF : spliceFwd (ops P.sig 0) 0 (show List (Cone (Rew 0)) from fwd) s.cospans =
      .ok [body.target] := by
    rw [show (show List (Cone Rew0) from fwd) = [⟨0, body⟩] from hfwd]
    exact spliceFwd_whole _ _ _ hsrc
  refine ⟨body.target, hF, ?_⟩
  have hF' := hF
  rw [spliceFwd_congr (o := ops P.sig 0) (o' := ops { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows } 0)
    rfl] at hF'
  have hF0 : spliceFwd (ops0 { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }) 0 fwd
      s.cospans = .ok [body.target] := hF'
  simp only [Diag.tgt, Diag.slices, Diag.mk, slicesAux, ops, succOps, bind, Except.bind,
    pure, Except.pure] at htgt
  erw [hF0] at htgt
  dsimp only at htgt
  rw [spliceBwd_congr (o := ops P.sig 0) (o' := ops { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows } 0) rfl]
  rcases hB : spliceBwd (ops0 { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }) 0 bwd
    [body.target] with _ | cs <;> erw [hB] at htgt
  · cases htgt
  · have ht' : (⟨s.source, cs⟩ : DiagN Cell0 Rew0) = t := by
      exact Except.ok.inj htgt
    subst ht'
    exact hB


/-- One event on a word, through the slices of its code: the forward leg of its cospan splices
the word to the word with the event's block contracted to one cospan, and the backward leg
splices that to the word after the event. -/
theorem ev_splice {a b : Nat} {w : Word} {e : Event} (hok : evOK P a b w e) {c : Cospan (Rew 1)}
    (hc : evCode P e = some c) :
    ∃ x, spliceFwd (ops P.sig 0) 0 (show List (Cone (Rew 0)) from c.fwd) w =
        .ok (w.take e.1 ++ x :: w.drop (e.1 + srcLen P e.2)) ∧
      spliceBwd (ops P.sig 0) 0 (show List (Cone (Rew 0)) from c.bwd)
        (w.take e.1 ++ x :: w.drop (e.1 + srcLen P e.2)) = .ok (evApply P w e) ∧
      e.1 + srcLen P e.2 ≤ w.length := by
  obtain ⟨s, t, -, -, hst, -, -, -, -, htake, -, hle⟩ := hok
  simp only [evCode] at hc
  obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨x, hF, hB⟩ := atom2_splice hst hc0
  have hs : srcLen P e.2 = s.cospans.length := by simp [srcLen, hst]
  have hlen : (w.take e.1).length = e.1 := List.length_take_of_le hle
  have hsl : e.1 + s.cospans.length ≤ w.length := by
    have := congrArg List.length htake
    simp only [List.length_take, List.length_drop] at this
    omega
  have hw : w = w.take e.1 ++ (s.cospans ++
      w.drop (e.1 + s.cospans.length)) := by
    conv_lhs => rw [← List.take_append_drop e.1 w]
    congr 1
    conv_lhs => rw [← List.take_append_drop s.cospans.length (w.drop e.1)]
    rw [htake, List.drop_drop]
  have e1 : Rew.shift 1 [e.1] c0.fwd = shiftC (w.take e.1).length
      (show List (Cone (Rew 0)) from c0.fwd) := by rw [hlen]; exact shift1_eq e.1 c0.fwd
  have e2 : Rew.shift 1 [e.1] c0.bwd = shiftC (w.take e.1).length
      (show List (Cone (Rew 0)) from c0.bwd) := by rw [hlen]; exact shift1_eq e.1 c0.bwd
  refine ⟨x, ?_, ?_, by omega⟩
  · show spliceFwd (ops P.sig 0) 0 (Rew.shift 1 [e.1] c0.fwd) w = _
    rw [e1, hs]
    have := spliceFwd_prepend (ops P.sig 0)
      (spliceFwd_append (ops P.sig 0) _ 0 _ (w.drop (e.1 + s.cospans.length)) _ hF) (w.take e.1)
    rw [← hw] at this
    simpa using this
  · show spliceBwd (ops P.sig 0) 0 (Rew.shift 1 [e.1] c0.bwd) _ = _
    rw [e2, hs]
    have := spliceBwd_prepend (ops P.sig 0)
      (spliceBwd_append (ops P.sig 0) _ 0 _ (w.drop (e.1 + s.cospans.length)) _ hB) (w.take e.1)
    simp only [evApply, hst, List.append_assoc]
    simpa using this


/-- **The slices of the code of an event list** have the lengths of the words it passes
through. -/
theorem slices_seq {a b : Nat} : ∀ (es : List Event) (r : Diag 1) (cs : List (Cospan (Rew 1)))
    (sl : List (Diag 1)), seqOK P a b r.cospans es → seqCode P es = some cs →
    slicesAux (ops P.sig 1) r cs = .ok sl →
    (∀ m, m ≤ es.length → lenAt sl (2 * m) = (seqApply P r.cospans (es.take m)).length) ∧
    ∀ m, m < es.length → lenAt sl (2 * m + 1) =
      (seqApply P r.cospans (es.take m)).length + 1 - srcLen P ((es[m]?.getD (0, 0)).2)
  | [], r, cs, sl, _, hc, hsl => by
    obtain rfl : cs = [] := by simpa [seqCode] using hc.symm
    simp only [slicesAux, Except.ok.injEq] at hsl
    subst hsl
    refine ⟨fun m hm => ?_, fun m hm => by simp at hm⟩
    obtain rfl : m = 0 := by simpa using hm
    rfl
  | e :: es, r, cs, sl, hok, hc, hsl => by
    obtain ⟨c, cs', hce, hcs', rfl⟩ := seqCode_cons hc
    obtain ⟨x, hF, hB, hle⟩ := ev_splice hok.1 hce
    have hF' : (ops P.sig 1).fwd c.fwd r =
        .ok ⟨(show DiagN Cell0 Rew0 from r).source,
          r.cospans.take e.1 ++ x :: r.cospans.drop (e.1 + srcLen P e.2)⟩ := by
      rw [show ops P.sig 1 = succOps (ops P.sig 0) from rfl]
      simp only [succOps, bind, Except.bind]
      erw [hF]; rfl
    have hB' : (ops P.sig 1).bwd c.bwd ⟨(show DiagN Cell0 Rew0 from r).source,
          r.cospans.take e.1 ++ x :: r.cospans.drop (e.1 + srcLen P e.2)⟩ =
        .ok ⟨(show DiagN Cell0 Rew0 from r).source, evApply P r.cospans e⟩ := by
      rw [show ops P.sig 1 = succOps (ops P.sig 0) from rfl]
      simp only [succOps, bind, Except.bind]
      erw [hB]; rfl
    simp only [slicesAux, bind, Except.bind] at hsl
    erw [hF'] at hsl
    dsimp only at hsl
    erw [hB'] at hsl
    dsimp only at hsl
    split at hsl
    · cases hsl
    rename_i tail htail
    obtain rfl := (Except.ok.inj hsl).symm
    obtain ⟨ih1, ih2⟩ := slices_seq es ⟨(show DiagN Cell0 Rew0 from r).source,
      evApply P r.cospans e⟩ cs' tail hok.2 hcs' htail
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rcases m with _ | m
      · rfl
      · have := ih1 m (by simpa using hm)
        simp only [lenAt, Nat.mul_succ] at this ⊢
        exact this
    · rcases m with _ | m
      · simp only [lenAt, List.take_zero, seqApply, List.getElem?_cons_zero, Option.getD_some]
        show (r.cospans.take e.1 ++ x :: r.cospans.drop (e.1 + srcLen P e.2)).length = _
        simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
        omega
      · have := ih2 m (by simpa using hm)
        simp only [lenAt, Nat.mul_succ] at this ⊢
        exact this


/-- The codes of an event list, entry by entry. -/
theorem seqCode_get : ∀ {es : List Event} {cs : List (Cospan (Rew 1))}, seqCode P es = some cs →
    es.length = cs.length ∧ ∀ m (hm : m < es.length), evCode P es[m] = cs[m]?
  | [], cs, h => by
    obtain rfl : cs = [] := by simpa [seqCode] using h.symm
    exact ⟨rfl, fun m hm => by simp at hm⟩
  | e :: es, cs, h => by
    obtain ⟨c, cs', hce, hcs', rfl⟩ := seqCode_cons h
    obtain ⟨hl, hg⟩ := seqCode_get hcs'
    refine ⟨by simp [hl], fun m hm => ?_⟩
    rcases m with _ | m
    · simpa using hce
    · simpa using hg m (by simpa using hm)

/-- The declaration behind a declared 3-dimensional boundary. -/
theorem bd3_decl {k : GenKind} {i : Nat} {s t : Diag 2} (h : bd3 P k i = some (s, t)) :
    ∃ nm iv, P.pres.gens[i]? = some ⟨nm, k, some ⟨2, s, t⟩, iv⟩ := by
  unfold bd3 at h
  split at h
  · rename_i _ nm k' s' t' iv hg
    split_ifs at h with hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst hk
    exact ⟨nm, iv, hg⟩
  · cases h

/-- A declared 3-dimensional boundary is globular. -/
theorem bd3_glob {k : GenKind} {i : Nat} {s t : Diag 2} (h : bd3 P k i = some (s, t)) :
    s.src = t.src := by
  obtain ⟨nm, _, hg⟩ := bd3_decl h
  obtain ⟨sig₀, r, hc⟩ := gens_spec P hg
  exact compileDecl_glob (n := 1) hc


/-- The atomic cone of a 3-generator has the declared boundary as its outer regular slices. -/
theorem coneOf_bd3 {g : Gen} {a : Diag 3} (ha : coneOf P g = some ⟨3, a⟩) :
    ∃ s t : Diag 2, bd3 P .cell g.id = some (s, t) ∧ ∀ sla, a.slices P.sig = .ok sla →
      sla.getD 0 (instInhabitedDiag 2).default = s ∧ sla.getD 2 (instInhabitedDiag 2).default = t := by
  obtain ⟨s, t, name, _, hdecl, hsl⟩ := coneOf_slices ha
  refine ⟨s, t, by simp [bd3, hdecl], fun sla hsla => ?_⟩
  obtain ⟨m, rfl⟩ := hsl sla hsla
  exact ⟨rfl, rfl⟩

/-- The atomic cone of a 2-generator has the declared boundary as its outer regular slices. -/
theorem coneOf_bd2 {g : Gen} {a : Diag 2} (ha : coneOf P g = some ⟨2, a⟩) :
    ∃ s t : Diag 1, bd2 P .cell g.id = some (s, t) ∧ ∀ sla, a.slices P.sig = .ok sla →
      sla.getD 0 (instInhabitedDiag 1).default = s ∧ sla.getD 2 (instInhabitedDiag 1).default = t := by
  obtain ⟨s, t, name, _, hdecl, hsl⟩ := coneOf_slices ha
  refine ⟨s, t, by simp [bd2, hdecl], fun sla hsla => ?_⟩
  obtain ⟨m, rfl⟩ := hsl sla hsla
  exact ⟨rfl, rfl⟩

/-- The single cospan of the atomic cone of a 3-generator is `atom3`. -/
theorem atom3_of_coneOf {g : Gen} {a : Diag 3} {x : Cospan (Rew 2)}
    (h : coneOf P g = some ⟨3, a⟩) (hx : (show DiagN (Diag 2) (Rew 2) from a).cospans = [x]) :
    atom3 P g.id = some x := by
  unfold coneOf at h
  split at h
  · rename_i c hc
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp only [atom3, hc, asDim, dite_true]
    exact hx ▸ rfl
  · cases h

/-- Local heights of one event each: the local regular slice `m` is after `m` events. -/
theorem regLen_single {p : MPiece} {es : List Event} (h : p.lh = es.map ([·])) (m : Nat) :
    p.regLen P m = (seqApply P p.w (es.take m)).length := by
  have hf : p.evs = es := by simp [MPiece.evs, h, flat_singletons]
  have hc : p.evc m = (es.take m).length := by
    simp [MPiece.evc, h, ← List.map_take, flat_singletons]
  simp only [MPiece.regLen, MPiece.eLen, hc, hf, List.length_take]
  rcases Nat.le_total m es.length with hm | hm
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right hm, List.take_of_length_le hm, List.take_of_length_le le_rfl]

/-- Local heights of one event each: the local singular slice `m` has the event's block as one
letter. -/
theorem singLen_single {p : MPiece} {es : List Event} (h : p.lh = es.map ([·])) {m : Nat}
    (hm : m < es.length) :
    p.singLen P m = (seqApply P p.w (es.take m)).length + 1 - srcLen P es[m].2 := by
  have hl : p.lhAt m = [es[m]] := by simp [MPiece.lhAt, h, hm]
  simp [MPiece.singLen, regLen_single h, hl]

/-- **The local slices of a 3-cell piece.** The source (or, if `back`, target) 2-diagram `X` of
a 3-generator `i` has the local heights of the piece as its cospans, and its regular and
singular slices have the piece's local lengths. Here every local height has one event
(`Bd3.Single`). -/
theorem cell_local {i : Nat} {s t : Diag 2} (hst : bd3 P .cell i = some (s, t)) {dEv : Bd3 P}
    (hd : bd3Ev? P i = some dEv) (hS : dEv.Single) (back : Bool) {X : Diag 2}
    (hXe : X = if back then t else s)
    (hX : (ops P.sig 2).checkD X = .ok ()) {sX : List (Diag 1)}
    (hsX : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from X).source
      (show DiagN (Diag 1) (Rew 1) from X).cospans = .ok sX)
    (p : MPiece) (hw : p.w = dEv.w) (he : p.lh = if back then dEv.hs' else dEv.hs) :
    p.lh.length = (show DiagN (Diag 1) (Rew 1) from X).cospans.length ∧
      (∀ m, m ≤ p.lh.length → lenAt sX (2 * m) = p.regLen P m) ∧
      ∀ m (hm : m < p.lh.length),
        lenAt sX (2 * m + 1) = p.singLen P m ∧
        heightCode P p.lh[m] = (show DiagN (Diag 1) (Rew 1) from X).cospans[m]? := by
  have _ := hX
  obtain ⟨s', t', hst', -, hw', hes, hes'⟩ := bd3Ev?_spec1 P hd hS
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst')
  have hglob := bd3_glob hst
  have hsrc : (show DiagN (Diag 1) (Rew 1) from X).source.cospans = dEv.w := by
    rw [hw', hXe]
    cases back
    · rfl
    · exact congrArg (fun y : Diag 1 => y.cospans) hglob.symm
  generalize hE : (if back then dEv.es' else dEv.es) = es
  have hlh : p.lh = es.map ([·]) := by
    rw [he, ← hE]; cases back
    · simp only [Bool.false_eq_true, ↓reduceIte, dEv.hes, flat_map_single hS.1]
    · simp only [↓reduceIte, dEv.hes', flat_map_single hS.2]
  have hcode : seqCode P es = some (show DiagN (Diag 1) (Rew 1) from X).cospans := by
    rw [← hE, hXe]; cases back
    · exact hes
    · exact hes'
  have hok : seqOK P dEv.a dEv.b (show DiagN (Diag 1) (Rew 1) from X).source.cospans es := by
    rw [hsrc, ← hE]; cases back
    · exact dEv.ok
    · exact dEv.ok'
  obtain ⟨h1, h2⟩ := slices_seq es _ _ sX hok hcode hsX
  obtain ⟨hl, hg⟩ := seqCode_get hcode
  have hlen : p.lh.length = es.length := by simp [hlh]
  refine ⟨hlen.trans hl, fun m hm => ?_, fun m hm => ⟨?_, ?_⟩⟩
  · rw [h1 m (hlen ▸ hm), hsrc, regLen_single hlh, hw]
  · have hm' : m < es.length := hlen ▸ hm
    rw [h2 m hm', hsrc, singLen_single hlh hm', hw, List.getElem?_eq_getElem hm']
    rfl
  · have hm' : m < es.length := hlen ▸ hm
    obtain ⟨s₂, t₂, hst₂⟩ := seqOK.bd2 P hok es[m] (List.getElem_mem hm')
    simp only [hlh, List.getElem_map]
    rw [heightCode_single P hst₂]
    exact hg m hm'

/-- **The local slices of a passive piece.** -/
theorem ev_local {i : Nat} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t))
    {c : Cospan (Rew 1)} (hc : atom2 P i = some c) (p : MPiece) (hw : p.w = s.cospans)
    (he : p.lh = [[(0, i)]]) :
    p.regLen P 0 = s.cospans.length ∧ p.regLen P 1 = t.cospans.length ∧ p.singLen P 0 = 1 ∧
      evCode P (0, i) = some c := by
  have hs : srcLen P i = s.cospans.length := by simp [srcLen, hst]
  have hc0 : evCode P (0, i) = some c := by
    simp only [evCode, hc, Option.map_some]
    exact congrArg some (cospan_shift_zeros 1 1 c)
  have hlh : p.lh = [(0, i)].map ([·]) := he
  refine ⟨by simp [regLen_single hlh, hw, seqApply], ?_, ?_, hc0⟩
  · simp only [regLen_single hlh, hw, List.take_succ_cons, List.take_zero, seqApply]
    exact evApply_zero_len hst
  · rw [singLen_single hlh (by simp)]
    simp [hw, seqApply, hs]

end Diagram.Typing
