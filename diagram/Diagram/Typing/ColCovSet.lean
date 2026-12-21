module

public import Diagram.Typing.ColCov

/-!
# Diagram.Typing.ColCovSet — coverage of a cone by a set of columns

`colCov` with the single column `u` replaced by a set `act` of active columns: if the target of a
cone is a wire outside `act`, the cones of the source legs make 2-cells, and the target legs keep
outside `act`, then the witnesses keep outside `act` and the source legs keep the blocks of the
passive columns (`colCovSet : CovSet act b`). This is the column decomposition of a merge cone:
every passive column is carried unchanged through the cone, and only the active columns, one
per item, remain (`MergeCover`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

section Keep

variable {R : Type}

/-- Every segment list of `r` keeps the target heights outside `act`. -/
def KeepOff (act : Nat → Prop) (r : List (Cone R)) : Prop :=
  ∀ n fs, segsOf 0 n r = some fs → ∀ v (h : v < fs.length), ¬ act v → fs[v] = .keep

/-- Every segment list of `F` keeps the source heights of `gs`'s segments outside `act`. -/
def KeepBlocks (act : Nat → Prop) (gs : List (Seg R)) (F : List (Cone R)) : Prop :=
  ∀ n fsF, segsOf 0 n F = some fsF → ∀ v (hv : v < gs.length), ¬ act v → ∀ k, k < gs[v].width →
    ∀ (hy : segStart gs v + k < fsF.length), fsF[segStart gs v + k] = .keep

theorem getElem_transfer {r : List (Cone R)} {n n' : Nat} {fs fs' : List (Seg R)}
    (h : segsOf 0 n r = some fs) (h' : segsOf 0 n' r = some fs') {y : Nat}
    (hy' : y < fs'.length) : (∃ hy : y < fs.length, fs'[y] = fs[y]) ∨ fs'[y] = .keep := by
  obtain ⟨pre, a, a', rfl, rfl⟩ := segsOf_pre r 0 n n' fs fs' h h'
  by_cases hp : y < pre.length
  · left
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_left hp, List.getElem_append_left hp]
  · right
    rw [List.getElem_append_right (by omega)]
    simp

theorem keepOff_of {r : List (Cone R)} {n : Nat} {fs : List (Seg R)} (h : segsOf 0 n r = some fs)
    {act : Nat → Prop} (hk : ∀ v (h : v < fs.length), ¬ act v → fs[v] = .keep) :
    KeepOff act r := by
  intro n' fs' h' v hv hva
  rcases getElem_transfer h h' hv with ⟨hv0, e⟩ | e
  · rw [e]; exact hk v hv0 hva
  · exact e

theorem keepBlocks_of {act : Nat → Prop} {gs : List (Seg R)} {F : List (Cone R)} {n : Nat}
    {fs : List (Seg R)} (h : segsOf 0 n F = some fs)
    (hk : ∀ v (hv : v < gs.length), ¬ act v → ∀ k, k < gs[v].width →
      fs[segStart gs v + k]? = some .keep) : KeepBlocks act gs F := by
  intro n' fs' h' v hv hva k hk' hy
  rcases getElem_transfer h h' hy with ⟨hy0, e⟩ | e
  · rw [e]
    have := hk v hv hva k hk'
    rw [List.getElem?_eq_getElem hy0] at this
    exact Option.some.inj this
  · exact e

theorem take_agree {r : List (Cone R)} {n n' : Nat} {fs fs' : List (Seg R)}
    (h : segsOf 0 n r = some fs) (h' : segsOf 0 n' r = some fs') {m : Nat}
    (hm : m ≤ fs.length) (hm' : m ≤ fs'.length) : fs.take m = fs'.take m := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_take]
  simp only [List.length_take] at h1 h2
  exact segs_agree h h' (by omega) (by omega)

theorem segStart_mono (fs : List (Seg R)) {a b : Nat} (h : a ≤ b) :
    segStart fs a ≤ segStart fs b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [segStart_add]; omega

end Keep

variable {sig : Signature}

/-- **One step of the column decomposition.** `col_step` for a set `act` of active columns. -/
theorem col_stepS {X X' Y T : DiagN Cell0 Rew0} {f f' s r r' : List (Cone Rew0)}
    {act : Nat → Prop}
    (hX : Diag.check (n := 1) sig X = .ok ()) (hX' : Diag.check (n := 1) sig X' = .ok ())
    (hf : (ops sig 1).checkR f X = .ok Y) (hf' : (ops sig 1).checkR f' X' = .ok Y)
    (hs : (ops sig 1).checkR s Y = .ok T)
    (hr : (ops sig 1).comp X f s = .ok r) (hr' : (ops sig 1).comp X' f' s = .ok r')
    (hG : ∀ κ, κ ∈ f ∨ κ ∈ f' → ∃ x g l, κ.body.target.fwd = .step x g l ∧ 2 ≤ g.gen.dim)
    (hW : ∀ slT, slicesAux (ops sig 0) T.source T.cospans = .ok slT → ∀ v, ¬ act v →
      v < T.cospans.length → dimAt slT (2 * v + 1) ≤ 1)
    (hk : KeepOff act r) :
    KeepOff act s ∧
      (∀ n gs, segsOf 0 n s = some gs → KeepBlocks act gs f ∧ KeepBlocks act gs f') ∧
      KeepOff act r' := by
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
  have low : ∀ v (hv : v < gs.length), ¬ act v → ∀ k, k < gs[v].width →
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
      ∀ v (hv : v < gs.length), ¬ act v → ∀ k, k < gs[v].width →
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
  -- the witness keeps outside `act`
  obtain ⟨sl0, fs0, gs0, ms, hsl0, hfs0, hgs0, hms, hre⟩ := compS_parts0 hr
  rw [hslX] at hsl0
  obtain rfl := Except.ok.inj hsl0
  rw [hfs] at hfs0
  obtain rfl := Option.some.inj hfs0
  rw [lf, hgs] at hgs0
  obtain rfl := Option.some.inj hgs0
  have hkm := hk (0 + segsWidth ms) ms (by rw [hre]; exact segsOf_conesOf 0 ms)
  have lm : ms.length = gs.length := (mergeSegs_at gs fs 0 ms hms).1
  have kgv : ∀ v (hv : v < gs.length), ¬ act v → gs[v] = .keep := by
    intro v hv hva
    have hkv : ms[v]? = some .keep := by
      rw [List.getElem?_eq_getElem (by omega), hkm v (by omega) hva]
    have r0 : gs[v] = .keep := comp_keep_seg hms hsegf hsegg hv hkv (keepF fs lf i2 v hv hva)
    exact r0
  refine ⟨keepOff_of hgs kgv, fun n gs' hgs' => ?_, ?_⟩
  · -- the legs keep the blocks of the passive columns, read off any segment list
    have blk : ∀ (F : List (Cone Rew0)) (Xs : DiagN Cell0 Rew0) (fsF : List (Seg Rew0)),
        segsOf 0 Xs.cospans.length F = some fsF → fsF.length = Y.cospans.length →
        (∀ y (hy : y < fsF.length) κ, fsF[y] = .cone κ → 2 ≤ dimAt slY (2 * y + 1)) →
        KeepBlocks act gs' F := by
      intro F Xs fsF hfsF hl hc n'' fs'' hfs'' v hv hva k hk' hy
      rcases getElem_transfer hfsF hfs'' hy with ⟨hy0, e⟩ | e
      · rw [e]
        have hvg : v < gs.length := by
          by_contra hn
          have t1 := take_agree hgs hgs' (m := gs.length) le_rfl (by omega)
          have t2 : segStart gs' gs.length ≤ segStart gs' v := segStart_mono gs' (by omega)
          have t3 : segStart gs' gs.length = segsWidth gs := by
            simp only [segStart]; rw [← t1, List.take_length]
          omega
        have t1 := take_agree hgs hgs' (m := v) (by omega) (by omega)
        have e1 : segStart gs' v = segStart gs v := by simp only [segStart]; rw [t1]
        have e2 : gs'[v] = gs[v] := (segs_agree hgs hgs' hvg hv).symm
        rw [e2] at hk'
        have := keepF fsF hl hc v hvg hva k hk'
        rw [← e1, List.getElem?_eq_getElem hy0] at this
        exact Option.some.inj this
      · exact e
    exact ⟨blk f X fs hfs lf i2, blk f' X' fs' hfs' lf' i2'⟩
  · -- the next regular witness keeps outside `act`
    obtain ⟨sl1, fs1, gs1, ms', hsl1, hfs1, hgs1, hms', hre'⟩ := compS_parts0 hr'
    rw [hslX'] at hsl1
    obtain rfl := Except.ok.inj hsl1
    rw [hfs'] at hfs1
    obtain rfl := Option.some.inj hfs1
    rw [lf', hgs] at hgs1
    obtain rfl := Option.some.inj hgs1
    have lm' : ms'.length = gs.length := (mergeSegs_at gs fs' 0 ms' hms').1
    refine keepOff_of (n := 0 + segsWidth ms') (by rw [hre']; exact segsOf_conesOf 0 ms')
      (fun v hv hva => ?_)
    have hv' : v < gs.length := by omega
    have e : ms'[v]? = fs'[segStart gs v]? := comp_keep_keep hms' hv' (kgv v hv' hva)
    have e2 := keepF fs' lf' i2' v hv' hva 0 (by rw [kgv v hv' hva]; exact Nat.one_pos)
    rw [Nat.add_zero] at e2
    rw [e2, List.getElem?_eq_getElem hv] at e
    exact Option.some.inj e

/-- **Coverage of a 2-level cone body by a set of columns**: outside `act`, the target legs and
the singular witnesses keep, and the legs of each source cospan keep the blocks of the witness at
that height. -/
def CovSet (act : Nat → Prop) (b : ConeBody (Rew 1)) : Prop :=
  KeepOff act (show List (Cone Rew0) from b.target.fwd) ∧
  KeepOff act (show List (Cone Rew0) from b.target.bwd) ∧
  ∀ (j : Nat) (s : Rew 1) (c : Cospan (Rew 1)), b.sing[j]? = some s → b.source[j]? = some c →
    KeepOff act (show List (Cone Rew0) from s) ∧
    ∀ n (gs : List (Seg Rew0)), segsOf 0 n (show List (Cone Rew0) from s) = some gs →
      KeepBlocks act gs (show List (Cone Rew0) from c.fwd) ∧
      KeepBlocks act gs (show List (Cone Rew0) from c.bwd)

/-- **The column decomposition of a cone**: `colCov` for a set of active columns. -/
theorem colCovSet {sl : List (Diag 1)} {p : Nat} {b : ConeBody (Rew 1)} {act : Nat → Prop}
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
      slicesAux (ops sig 0) T.source T.cospans = .ok slT → ∀ v, ¬ act v → v < T.cospans.length →
        dimAt slT (2 * v + 1) ≤ 1)
    (hkf : KeepOff act (show List (Cone Rew0) from b.target.fwd))
    (hkb : KeepOff act (show List (Cone Rew0) from b.target.bwd)) : CovSet act b := by
  let _ := instInhabitedDiag 1
  obtain ⟨ts, hts, -⟩ := checkCone_ok hcone
  obtain ⟨hh, -, l1, l2, h5, h6⟩ := checkCone_facts hcone hts
  have step : ∀ i (hi : i < b.source.length),
      KeepOff act (show List (Cone Rew0) from b.reg[i]'(by omega)) →
      KeepOff act (show List (Cone Rew0) from b.sing[i]'(by omega)) ∧
      (∀ n gs, segsOf 0 n (show List (Cone Rew0) from b.sing[i]'(by omega)) = some gs →
        KeepBlocks act gs (show List (Cone Rew0) from (b.source[i]).fwd) ∧
        KeepBlocks act gs (show List (Cone Rew0) from (b.source[i]).bwd)) ∧
      KeepOff act (show List (Cone Rew0) from b.reg[i + 1]'(by omega)) := by
    intro i hi hk
    have hc : b.source[i]? = some b.source[i] := List.getElem?_eq_getElem hi
    obtain ⟨cX, cX', cf, cb, hG⟩ := hsrc i _ hc
    have hs : b.sing[i]? = some (b.sing[i]'(by omega)) := List.getElem?_eq_getElem _
    obtain ⟨e1, e2⟩ := h6 i _ _ _ _ hc hs (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))
    have cs := h5 i _ hs
    exact col_stepS cX cX' cf cb cs e1 e2 hG (fun slT => hW ts slT hts) hk
  have claim : ∀ i (hi : i ≤ b.source.length),
      KeepOff act (show List (Cone Rew0) from b.reg[i]'(by omega)) := by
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
