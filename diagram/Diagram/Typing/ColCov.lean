module

public import Diagram.Typing.CompKeep

/-!
# Diagram.Typing.ColCov — coverage of a cone by one column, from dimensions of labels

Let `b` be a cone of a checked 2-rewrite out of a 2-code with slices `sl`, at source index `p`.
Its target `T` is a 1-code, and each source height `i` gives a regular witness
`regᵢ = srcᵢ.fwd ≫ singᵢ` and `regᵢ₊₁ = srcᵢ.bwd ≫ singᵢ`. Suppose:

* **wires**: outside the column `u`, the singular heights of `T` are labelled in dimension at
  most 1;
* **legs raise 2-cells**: every cone of a leg of a source cospan has a target labelled in
  dimension at least 2;
* the target legs of `b` keep every height outside `u`.

Then `b` is covered by `u` (`colCov : Cov3 u b`). The proof runs along the source heights
(`col_step`). If `regᵢ` keeps outside `u`, the witness `singᵢ` has, at each column `v ≠ u`, source
cells of dimension at most 1 (its singular components are incidences, which raise dimension),
so the source legs keep them (their cones make 2-cells). By `comp_keep_seg`, `singᵢ` keeps `v`.
Then `regᵢ₊₁ = srcᵢ.bwd ≫ singᵢ` keeps outside `u` too (`comp_keep_keep`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

variable {sig : Signature}

/-- The dimension of the generator of the cell at position `i` of a list of 0-slices. -/
abbrev dimAt (sl : List (Diag 0)) (i : Nat) : Nat :=
  (show Cell0 from sl.getD i (instInhabitedDiag 0).default).gen.dim

/-! ## Level zero: incidences raise dimension -/

theorem checkR0_dim {r : Rew0} {a b : Cell0} (h : (ops sig 0).checkR r a = .ok b) :
    a.gen.dim ≤ b.gen.dim := by
  change (ops0 sig).checkR r a = .ok b at h
  cases r with
  | id =>
    simp only [ops0, Except.ok.injEq] at h
    subst h; exact le_rfl
  | step x y l =>
    simp only [ops0] at h
    split at h
    · simp [raise, bind, Except.bind] at h
    rename_i hxa
    have hxa : x = a := not_not.mp hxa
    subst hxa
    obtain ⟨-, -, h⟩ := bind_ok.mp h
    obtain ⟨-, -, h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨-, -, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; omega
    · simp [raise, bind, Except.bind] at h

theorem checkR0_step {x y : Cell0} {l : Option FrameLabel} {a b : Cell0}
    (h : (ops sig 0).checkR (.step x y l) a = .ok b) : b = y := by
  change (ops0 sig).checkR (.step x y l) a = .ok b at h
  simp only [ops0] at h
  split at h
  · simp [raise, bind, Except.bind] at h
  obtain ⟨-, -, h⟩ := bind_ok.mp h
  obtain ⟨-, -, h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨-, -, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact h.symm
  · simp [raise, bind, Except.bind] at h

/-! ## Cells of the codomain of a checked 1-rewrite -/

/-- **The singular cells of the codomain of a checked 1-rewrite, by segment**: at a `keep` the
source cell, at a cone the target of its target cospan's forward leg. -/
theorem checkR_cells {X Y : DiagN Cell0 Rew0} {r : List (Cone Rew0)}
    (hX : Diag.check (n := 1) sig X = .ok ()) (hr : (ops sig 1).checkR r X = .ok Y) :
    ∃ slX slY fs, slicesAux (ops sig 0) X.source X.cospans = .ok slX ∧
      slicesAux (ops sig 0) Y.source Y.cospans = .ok slY ∧
      segsOf 0 X.cospans.length r = some fs ∧ SegsOK (ops sig 0) slX X.cospans 0 fs Y.cospans ∧
      ∀ n (hn : n < fs.length),
        (fs[n] = .keep → slY.getD (2 * n + 1) (instInhabitedDiag 0).default =
          slX.getD (2 * segStart fs n + 1) (instInhabitedDiag 0).default) ∧
        (∀ κ, fs[n] = .cone κ → (ops sig 0).checkR κ.target.fwd
          (slX.getD (2 * segStart fs n) (instInhabitedDiag 0).default) =
            .ok (slY.getD (2 * n + 1) (instInhabitedDiag 0).default)) := by
  let _ := instInhabitedDiag 0
  obtain ⟨slX, fs, hslX, hfs, hseg, hY⟩ := checkR_segsOK hr
  have hYc : Diag.check (n := 1) sig Y = .ok () := codOK_ops sig 1 _ _ _ hX hr
  obtain ⟨slY, hslY, -⟩ := checkD_slices (o := ops sig 0) (fwdSound_ops sig 0) hYc
  have hsd := slicesAux_spec hslX
  have hse := slicesAux_spec hslY
  have h0 : slY.getD (2 * 0) default = slX.getD (2 * 0) default := by
    rw [Nat.mul_zero, slicesAux_head hslX, slicesAux_head hslY, hY]
  obtain ⟨-, h2⟩ := segsOK_slices (fwdSound_ops sig 0) (bwd_cod_ops sig 0).1 hsd hse hseg 0
    (by simp) h0
  refine ⟨slX, slY, fs, hslX, hslY, hfs, hseg, fun n hn => ?_⟩
  obtain ⟨k1, k2⟩ := h2 n hn
  simp only [Nat.zero_add] at k1 k2
  exact ⟨k1, k2⟩

/-- A segment cone is the body of one of the cones. -/
theorem mem_of_seg_cone {R : Type} {r : List (Cone R)} {n : Nat} {fs : List (Seg R)}
    (hfs : segsOf 0 n r = some fs) {y : Nat} (hy : y < fs.length) {κ : ConeBody R}
    (hc : fs[y] = .cone κ) : ∃ k ∈ r, k.body = κ := by
  have h := (conesOf_getElem? 0 fs (nCones (fs.take y)) ⟨0 + segStart fs y, κ⟩).mpr
    ⟨y, hy, hc, rfl, rfl⟩
  rw [conesOf_segsOf hfs] at h
  exact ⟨_, List.mem_of_getElem? h, rfl⟩

theorem segs_agree {R : Type} {r : List (Cone R)} {n n' : Nat} {fs fs' : List (Seg R)}
    (h : segsOf 0 n r = some fs) (h' : segsOf 0 n' r = some fs') {u : Nat}
    (hu : u < fs.length) (hu' : u < fs'.length) : fs[u] = fs'[u] := by
  obtain ⟨pre, a, a', rfl, rfl⟩ := segsOf_pre r 0 n n' fs fs' h h'
  by_cases hp : u < pre.length
  · rw [List.getElem_append_left hp, List.getElem_append_left hp]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp

theorem width_take_one {R : Type} {fs : List (Seg R)} {u : Nat} (hu : u < fs.length) :
    segsWidth ((fs.drop u).take 1) = fs[u].width := by
  rw [List.drop_eq_getElem_cons hu, List.take_succ_cons, List.take_zero]
  simp only [segsWidth, Nat.add_zero]

/-- `compS_parts` at level one, with the types written at `Rew0`. -/
theorem compS_parts0 {X : DiagN Cell0 Rew0} {f g h : List (Cone Rew0)}
    (hc : (ops sig 1).comp X f g = .ok h) :
    ∃ (sl : List (Diag 0)) (fs gs ms : List (Seg Rew0)),
      slicesAux (ops sig 0) X.source X.cospans = .ok sl ∧
      segsOf 0 X.cospans.length f = some fs ∧ segsOf 0 fs.length g = some gs ∧
      mergeSegs (ops sig 0) sl X.cospans 0 fs gs = .ok ms ∧ h = conesOf 0 ms :=
  compS_parts (o := ops sig 0) hc

/-! ## One source height -/

/-- **One step of the column argument.** `f : X → Y` and `f' : X' → Y` are the legs of a source
cospan, `s : Y → T` its singular witness, and `r = f ≫ s`, `r' = f' ≫ s`. If the cones of the
legs make 2-cells, `T` is a wire outside `u`, and `r` keeps outside `u`, then `s` keeps outside
`u`, the legs keep outside the source window of `u`, and `r'` keeps outside `u`. -/
theorem col_step {X X' Y T : DiagN Cell0 Rew0} {f f' s r r' : List (Cone Rew0)} {u : Nat}
    (hX : Diag.check (n := 1) sig X = .ok ()) (hX' : Diag.check (n := 1) sig X' = .ok ())
    (hf : (ops sig 1).checkR f X = .ok Y) (hf' : (ops sig 1).checkR f' X' = .ok Y)
    (hs : (ops sig 1).checkR s Y = .ok T)
    (hr : (ops sig 1).comp X f s = .ok r) (hr' : (ops sig 1).comp X' f' s = .ok r')
    (hG : ∀ κ, κ ∈ f ∨ κ ∈ f' → ∃ x g l, κ.body.target.fwd = .step x g l ∧ 2 ≤ g.gen.dim)
    (hW : ∀ slT, slicesAux (ops sig 0) T.source T.cospans = .ok slT → ∀ v, v ≠ u →
      v < T.cospans.length → dimAt slT (2 * v + 1) ≤ 1)
    (hk : KeepOutR u 1 r) :
    KeepOutR u 1 s ∧
      (∀ n gs, segsOf 0 n s = some gs → u < gs.length →
        KeepOutR u (segsWidth ((gs.drop u).take 1)) f ∧
        KeepOutR u (segsWidth ((gs.drop u).take 1)) f') ∧
      KeepOutR u 1 r' := by
  let _ := instInhabitedDiag 0
  obtain ⟨slX, slY, fs, hslX, hslY, hfs, hsegf, cellf⟩ := checkR_cells hX hf
  obtain ⟨slX', slY₂, fs', hslX', hslY₂, hfs', hsegf', cellf'⟩ := checkR_cells hX' hf'
  rw [hslY] at hslY₂
  obtain rfl := Except.ok.inj hslY₂
  have hYc : Diag.check (n := 1) sig Y = .ok () := codOK_ops sig 1 _ _ _ hX hf
  obtain ⟨slY₃, slT, gs, hslY₃, hslT, hgs, hsegg, cellg⟩ := checkR_cells hYc hs
  rw [hslY] at hslY₃
  obtain rfl := Except.ok.inj hslY₃
  have lf : fs.length = Y.cospans.length := hsegf.length.symm
  have lf' : fs'.length = Y.cospans.length := hsegf'.length.symm
  have lg : gs.length = T.cospans.length := hsegg.length.symm
  have wg : segsWidth gs = Y.cospans.length := by have := segsOf_width hgs; omega
  -- cones of the legs land on 2-cells
  have hi2 : ∀ (F : List (Cone Rew0)) (Xs : DiagN Cell0 Rew0) (slXs : List Cell0)
      (fsF : List (Seg Rew0)), (∀ κ ∈ F, ∃ x g l, κ.body.target.fwd = .step x g l ∧
        2 ≤ g.gen.dim) → segsOf 0 Xs.cospans.length F = some fsF →
      (∀ n (hn : n < fsF.length), ∀ κ, fsF[n] = .cone κ → (ops sig 0).checkR κ.target.fwd
          (slXs.getD (2 * segStart fsF n) default) = .ok (slY.getD (2 * n + 1) default)) →
      ∀ y (hy : y < fsF.length) κ, fsF[y] = .cone κ → 2 ≤ dimAt slY (2 * y + 1) := by
    intro F Xs slXs fsF hGF hfsF cF y hy κ hκ
    obtain ⟨k, hk, rfl⟩ := mem_of_seg_cone hfsF hy hκ
    obtain ⟨x, g, l, he, h2⟩ := hGF k hk
    have := cF y hy _ hκ
    rw [he] at this
    show 2 ≤ (show Cell0 from slY.getD (2 * y + 1) default).gen.dim
    rw [checkR0_step this]; exact h2
  have i2 := hi2 f X slX fs (fun κ h => hG κ (Or.inl h)) hfs (fun n hn κ h => (cellf n hn).2 κ h)
  have i2' := hi2 f' X' slX' fs' (fun κ h => hG κ (Or.inr h)) hfs'
    (fun n hn κ h => (cellf' n hn).2 κ h)
  -- the source cells of the witness outside `u` are wires
  have low : ∀ v (hv : v < gs.length), v ≠ u → ∀ k, k < gs[v].width →
      dimAt slY (2 * (segStart gs v + k) + 1) ≤ 1 := by
    intro v hv hvu k hk
    have hwv := hW slT hslT v hvu (by omega)
    rcases hgv : gs[v] with _ | β
    · rw [hgv] at hk
      obtain rfl : k = 0 := by simp [Seg.width] at hk; omega
      simp only [Nat.add_zero, dimAt]
      rw [← (cellg v hv).1 hgv]; exact hwv
    · rw [hgv] at hk
      simp only [Seg.width] at hk
      obtain ⟨hck, -⟩ := (segsOK_at hsegg v hv).2 β hgv
      have hts := (cellg v hv).2 β hgv
      rw [show segStart gs v = 0 + segStart gs v by omega] at hts
      obtain ⟨-, -, l1, -, h5, -⟩ := checkCone_facts hck hts
      have hk' : k < β.sing.length := Nat.lt_of_lt_of_eq hk l1.symm
      have hsk : β.sing[k]? = some (β.sing[k]'hk') := List.getElem?_eq_getElem _
      have := checkR0_dim (h5 k _ hsk)
      rw [Nat.zero_add] at this
      exact Nat.le_trans this hwv
  -- so the legs keep the source heights of the witness outside `u`
  have keepF : ∀ (fsF : List (Seg Rew0)), fsF.length = Y.cospans.length →
      (∀ y (hy : y < fsF.length) κ, fsF[y] = .cone κ →
        2 ≤ dimAt slY (2 * y + 1)) →
      ∀ v (hv : v < gs.length), v ≠ u → ∀ k, k < gs[v].width →
        fsF[segStart gs v + k]? = some .keep := by
    intro fsF hl hc v hv hvu k hk
    have hy : segStart gs v + k < fsF.length := by
      have := segStart_lt gs hv hk; omega
    rw [List.getElem?_eq_getElem hy]
    rcases hfy : fsF[segStart gs v + k] with _ | κ
    · rfl
    · have := hc _ hy κ hfy
      have := low v hv hvu k hk
      omega
  -- the witness keeps outside `u`
  obtain ⟨sl0, fs0, gs0, ms, hsl0, hfs0, hgs0, hms, hre⟩ := compS_parts0 hr
  rw [hslX] at hsl0
  obtain rfl := Except.ok.inj hsl0
  rw [hfs] at hfs0
  obtain rfl := Option.some.inj hfs0
  rw [lf, hgs] at hgs0
  obtain rfl := Option.some.inj hgs0
  have hkm : KeepOut u 1 ms := hk (0 + segsWidth ms) ms (by rw [hre]; exact segsOf_conesOf 0 ms)
  have lm : ms.length = gs.length := (mergeSegs_at gs fs 0 ms hms).1
  have kg : KeepOut u 1 gs := by
    intro v hv hvu
    have hvu' : v ≠ u := by omega
    have hkv : ms[v]? = some .keep := by
      rw [List.getElem?_eq_getElem (by omega), hkm v (by omega) hvu]
    have r0 : gs[v] = .keep := comp_keep_seg hms hsegf hsegg hv hkv (keepF fs lf i2 v hv hvu')
    exact r0
  have kgv : ∀ v (hv : v < gs.length), v ≠ u → gs[v] = .keep := fun v hv hvu =>
    kg v hv (by omega)
  refine ⟨keepOutR_of hgs kg, fun n gs' hgs' hu' => ?_, ?_⟩
  · -- the legs keep outside the window of `u`
    have win : ∀ (F : List (Cone Rew0)) (Xs : DiagN Cell0 Rew0) (fsF : List (Seg Rew0)),
        segsOf 0 Xs.cospans.length F = some fsF → fsF.length = Y.cospans.length →
        (∀ y (hy : y < fsF.length) κ, fsF[y] = .cone κ →
          2 ≤ dimAt slY (2 * y + 1)) →
        KeepOutR u (segsWidth ((gs'.drop u).take 1)) F := by
      intro F Xs fsF hfsF hl hc
      refine keepOutR_of hfsF (fun y hy hyo => ?_)
      obtain ⟨v, k, hv, hk, rfl⟩ := seg_block gs y (by omega)
      by_cases hvu : v = u
      · subst hvu
        exfalso
        have e0 : segStart gs v = v := segStart_keepOut (by omega) kg
        have ew : segsWidth ((gs'.drop v).take 1) = gs[v].width := by
          rw [width_take_one hu', segs_agree hgs hgs' hv hu']
        omega
      · have := keepF fsF hl hc v hv hvu k hk
        exact Option.some.inj ((List.getElem?_eq_getElem hy).symm.trans this)
    exact ⟨win f X fs hfs lf i2, win f' X' fs' hfs' lf' i2'⟩
  · -- the next regular witness keeps outside `u`
    obtain ⟨sl1, fs1, gs1, ms', hsl1, hfs1, hgs1, hms', hre'⟩ := compS_parts0 hr'
    rw [hslX'] at hsl1
    obtain rfl := Except.ok.inj hsl1
    rw [hfs'] at hfs1
    obtain rfl := Option.some.inj hfs1
    rw [lf', hgs] at hgs1
    obtain rfl := Option.some.inj hgs1
    have lm' : ms'.length = gs.length := (mergeSegs_at gs fs' 0 ms' hms').1
    refine keepOutR_of (n := 0 + segsWidth ms') (by rw [hre']; exact segsOf_conesOf 0 ms')
      (fun v hv hvu => ?_)
    have hv' : v < gs.length := by omega
    have hvu' : v ≠ u := by omega
    have e : ms'[v]? = fs'[segStart gs v]? := comp_keep_keep hms' hv' (kgv v hv' hvu')
    have e2 := keepF fs' lf' i2' v hv' hvu' 0 (by rw [kgv v hv' hvu']; exact Nat.one_pos)
    rw [Nat.add_zero] at e2
    rw [e2, List.getElem?_eq_getElem hv] at e
    exact Option.some.inj e

/-! ## The whole cone -/

/-- **A cone is covered by a column**, given wires outside the column in its target, legs of its
source cospans whose cones make 2-cells, and target legs kept outside the column. -/
theorem colCov {sl : List (Diag 1)} {p : Nat} {b : ConeBody (Rew 1)} {u : Nat}
    (hcone : checkCone (ops sig 1) sl ⟨p, b⟩ = .ok ())
    (hsrc : ∀ i c, b.source[i]? = some c →
      Diag.check (n := 1) sig (sl.getD (2 * (p + i)) (instInhabitedDiag 1).default) = .ok () ∧
      Diag.check (n := 1) sig (sl.getD (2 * (p + i + 1)) (instInhabitedDiag 1).default) = .ok () ∧
      (ops sig 1).checkR c.fwd (sl.getD (2 * (p + i)) (instInhabitedDiag 1).default) =
        .ok (sl.getD (2 * (p + i) + 1) (instInhabitedDiag 1).default) ∧
      (ops sig 1).checkR c.bwd (sl.getD (2 * (p + i + 1)) (instInhabitedDiag 1).default) =
        .ok (sl.getD (2 * (p + i) + 1) (instInhabitedDiag 1).default) ∧
      ∀ κ, κ ∈ (show List (Cone Rew0) from c.fwd) ∨ κ ∈ (show List (Cone Rew0) from c.bwd) →
        ∃ x g l, κ.body.target.fwd = .step x g l ∧ 2 ≤ g.gen.dim)
    (hW : ∀ (T : DiagN Cell0 Rew0) slT,
      (ops sig 1).checkR b.target.fwd (sl.getD (2 * p) (instInhabitedDiag 1).default) = .ok T →
      slicesAux (ops sig 0) T.source T.cospans = .ok slT → ∀ v, v ≠ u → v < T.cospans.length →
        dimAt slT (2 * v + 1) ≤ 1)
    (hkf : KeepOutR u 1 (show List (Cone Rew0) from b.target.fwd))
    (hkb : KeepOutR u 1 (show List (Cone Rew0) from b.target.bwd)) : Cov3 u b := by
  let _ := instInhabitedDiag 1
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
  obtain ⟨hh, -, l1, l2, h5, h6⟩ := checkCone_facts hcone hts
  have step : ∀ i (hi : i < b.source.length),
      KeepOutR u 1 (show List (Cone Rew0) from b.reg[i]'(by omega)) →
      KeepOutR u 1 (show List (Cone Rew0) from b.sing[i]'(by omega)) ∧
      (∀ n gs, segsOf 0 n (show List (Cone Rew0) from b.sing[i]'(by omega)) = some gs →
        u < gs.length →
        KeepOutR u (segsWidth ((gs.drop u).take 1))
          (show List (Cone Rew0) from (b.source[i]).fwd) ∧
        KeepOutR u (segsWidth ((gs.drop u).take 1))
          (show List (Cone Rew0) from (b.source[i]).bwd)) ∧
      KeepOutR u 1 (show List (Cone Rew0) from b.reg[i + 1]'(by omega)) := by
    intro i hi hk
    have hc : b.source[i]? = some b.source[i] := List.getElem?_eq_getElem hi
    obtain ⟨cX, cX', cf, cb, hG⟩ := hsrc i _ hc
    have hs : b.sing[i]? = some (b.sing[i]'(by omega)) := List.getElem?_eq_getElem _
    obtain ⟨e1, e2⟩ := h6 i _ _ _ _ hc hs (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))
    have cs := h5 i _ hs
    exact col_step cX cX' cf cb cs e1 e2 hG (fun slT => hW ts slT hts) hk
  have claim : ∀ i (hi : i ≤ b.source.length),
      KeepOutR u 1 (show List (Cone Rew0) from b.reg[i]'(by omega)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : b.reg[0]? = some b.target.fwd := by
        rw [← hh, List.head?_eq_getElem?]
      rw [List.getElem?_eq_getElem (by omega)] at this
      rw [Option.some.inj this]; exact hkf
    | succ i ih => intro hi; exact (step i (by omega) (ih (by omega))).2.2
  refine ⟨hkf, hkb, fun j s c hs hc => ?_⟩
  have hj : j < b.source.length := (List.getElem?_eq_some_iff.mp hc).1
  have es : s = b.sing[j]'(by omega) := ((List.getElem?_eq_some_iff.mp hs).2).symm
  have ec : c = b.source[j] := ((List.getElem?_eq_some_iff.mp hc).2).symm
  subst es ec
  obtain ⟨k1, k2, -⟩ := step j hj (claim j (by omega))
  exact ⟨k1, k2⟩

end Diagram.Typing
