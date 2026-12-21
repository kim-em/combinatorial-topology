module

public import Diagram.Internal.Eval.MergeSplice2

/-!
# Diagram.Internal.Eval.MergeSplice3 — the segments of a cone, column by column (K2)

The segment lists of the components of a cone `body` of a checked 2-rewrite, out of the
1-dimensional slices `sA` of its source, all have one entry per column (a height of the cone's
singular height), and a passive column is a `keep` in each (`cone_segs`). The witnesses of a
cone covered by its active columns keep the passive ones; for the regular witnesses this comes
from the composites that define them (`comp_cols`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal Diagram.Internal.Eval

variable {P : CheckedPres}

/-- The segment lists of a cone, one entry per column, with `keep`s at the passive columns. -/
structure ConeSegs (act : Nat → Prop) (sA : List (Diag 1)) (idx : Nat) (body : ConeBody (Rew 1))
    (NC : Nat) (fsT fsTB : List (Seg Rew0)) (fsR fsW fsF fsB : Nat → List (Seg Rew0)) : Prop where
  hT : segsOf 0 (lenAt sA (2 * idx)) (show List (Cone Rew0) from body.target.fwd) = some fsT
  lT : fsT.length = NC
  pT : ∀ v < NC, ¬ act v → fsT[v]? = some .keep
  hTB : segsOf 0 (lenAt sA (2 * (idx + body.source.length)))
    (show List (Cone Rew0) from body.target.bwd) = some fsTB
  lTB : fsTB.length = NC
  pTB : ∀ v < NC, ¬ act v → fsTB[v]? = some .keep
  hR : ∀ k ≤ body.source.length, segsOf 0 (lenAt sA (2 * (idx + k)))
    (show List (Cone Rew0) from body.reg.getD k (Rew.id 1)) = some (fsR k)
  lR : ∀ k ≤ body.source.length, (fsR k).length = NC
  pR : ∀ k ≤ body.source.length, ∀ v < NC, ¬ act v → (fsR k)[v]? = some .keep
  hW : ∀ k < body.source.length, segsOf 0 (lenAt sA (2 * (idx + k) + 1))
    (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some (fsW k)
  lW : ∀ k < body.source.length, (fsW k).length = NC
  wW : ∀ k < body.source.length, segsWidth (fsW k) = lenAt sA (2 * (idx + k) + 1)
  pW : ∀ k < body.source.length, ∀ v < NC, ¬ act v → (fsW k)[v]? = some .keep
  hF : ∀ k < body.source.length, segsOf 0 (lenAt sA (2 * (idx + k)))
    (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd) = some (fsF k)
  lF : ∀ k < body.source.length, (fsF k).length = lenAt sA (2 * (idx + k) + 1)
  pF : ∀ k < body.source.length, ∀ v < NC, ¬ act v → (fsF k)[segStart (fsW k) v]? = some .keep
  hB : ∀ k < body.source.length, segsOf 0 (lenAt sA (2 * (idx + k + 1)))
    (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd) = some (fsB k)
  lB : ∀ k < body.source.length, (fsB k).length = lenAt sA (2 * (idx + k) + 1)
  pB : ∀ k < body.source.length, ∀ v < NC, ¬ act v → (fsB k)[segStart (fsW k) v]? = some .keep

theorem keepBlocks_at {act : Nat → Prop} {gs : List (Seg Rew0)} {F : List (Cone Rew0)}
    (hK : KeepBlocks act gs F) {len : Nat} {fsF : List (Seg Rew0)}
    (hF : segsOf 0 len F = some fsF) (hlF : segsWidth gs = fsF.length) {v : Nat}
    (hv : v < gs.length) (hk : gs[v]? = some .keep) (ha : ¬ act v) :
    fsF[segStart gs v]? = some .keep := by
  have hgv : gs[v] = .keep := by
    rw [List.getElem?_eq_getElem hv] at hk; exact Option.some.inj hk
  have hlt : segStart gs v + 0 < fsF.length := by
    have e1 := segStart_succ gs v hv
    have e2 : segStart gs (v + 1) ≤ segsWidth gs := segsWidth_take_le gs (v + 1)
    rw [hgv] at e1
    simp only [Seg.width] at e1
    omega
  have := hK len fsF hF v hv ha 0 (by rw [hgv]; simp [Seg.width]) hlt
  rw [List.getElem?_eq_getElem (by simpa using hlt)]
  simpa using this

/-- **The segment lists of a covered cone.** -/
theorem cone_segs {A S : Diag 2} (hA : (ops P.sig 2).checkD A = .ok ()) {leg : Rew 2}
    (hleg : (ops P.sig 2).checkR leg A = .ok S) {fs : List (Seg (Rew 1))}
    (hfs : segsOf 0 (show DiagN (Diag 1) (Rew 1) from A).cospans.length
      (show List (Cone (Rew 1)) from leg) = some fs)
    {t : Nat} {body : ConeBody (Rew 1)} (htb : fs[t]? = some (.cone body)) {sA : List (Diag 1)}
    (hsA : slicesAux (ops P.sig 1) (show DiagN (Diag 1) (Rew 1) from A).source
      (show DiagN (Diag 1) (Rew 1) from A).cospans = .ok sA)
    (hcov : CovSet (actCols (R := Rew0) body.target) body) :
    (∀ k (hk : k < body.source.length), body.source.getD k ⟨Rew.id 1, Rew.id 1⟩ ∈
      (show DiagN (Diag 1) (Rew 1) from A).cospans) ∧
    body.reg.length = body.source.length + 1 ∧ body.sing.length = body.source.length ∧
    ∃ NC fsT fsTB fsR fsW fsF fsB,
      ConeSegs (actCols (R := Rew0) body.target) sA (segStart fs t) body NC fsT fsTB fsR fsW fsF
        fsB := by
  let _ := instInhabitedDiag 1
  let _ := instInhabitedDiag 0
  obtain ⟨sl1, fs1, hsl1, hfs1, hseg, -⟩ := checkR_segsOK (o := ops P.sig 1) hleg
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl1)
  obtain rfl := Option.some.inj (hfs.symm.trans hfs1)
  obtain ⟨htl, hft⟩ := List.getElem?_eq_some_iff.mp htb
  obtain ⟨hcone, -, htake, hbound⟩ := (segsOK_at hseg t htl).2 body hft
  simp only [Nat.zero_add] at hcone htake hbound
  obtain ⟨ts, htsF, htsB, -, -, -⟩ := checkCone_ok hcone
  obtain ⟨hh, hlast, l1, l2, hsw, hst⟩ := checkCone_facts hcone htsF
  obtain ⟨sl2, hsl2, hokA⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hA
  obtain rfl := Except.ok.inj (hsA.symm.trans hsl2)
  obtain ⟨kT, kTB, kS⟩ := hcov
  set idx := segStart fs t with hidx
  set n := body.source.length with hn
  set act := actCols (R := Rew0) body.target with hact
  have hbd : idx + n ≤ (show DiagN (Diag 1) (Rew 1) from A).cospans.length := hbound
  -- the source cospans
  have hsrc : ∀ k (hk : k < n), body.source.getD k ⟨Rew.id 1, Rew.id 1⟩ =
      (show DiagN (Diag 1) (Rew 1) from A).cospans[idx + k]'(by omega) := by
    intro k hk
    have e := congrArg (·[k]?) htake
    simp only [List.getElem?_take_of_lt hk, List.getElem?_drop] at e
    rw [List.getD_eq_getElem?_getD, ← e, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hsrc? : ∀ k (hk : k < n), body.source[k]? = some (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩) :=
    fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hsing? : ∀ k (hk : k < n), body.sing[k]? = some (body.sing.getD k (Rew.id 1)) :=
    fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hreg? : ∀ k (hk : k ≤ n), body.reg[k]? = some (body.reg.getD k (Rew.id 1)) :=
    fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨fun k hk => by rw [hsrc k hk]; exact List.getElem_mem _, l2, l1, ?_⟩
  -- the target legs
  obtain ⟨fsT, hfsT, hlT, -⟩ := segs_len (sig := P.sig) htsF
  obtain ⟨fsTB, hfsTB, hlTB, -⟩ := segs_len (sig := P.sig) htsB
  set NC := fsT.length with hNC
  -- the singular witnesses and the source legs
  have hW0 : ∀ k, ∃ fsw : List (Seg Rew0), k < n →
      segsOf 0 (lenAt sA (2 * (idx + k) + 1))
        (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some fsw ∧
      fsw.length = NC ∧ segsWidth fsw = lenAt sA (2 * (idx + k) + 1) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨fsw, h1, h2, h3⟩ := segs_len (sig := P.sig) (hsw k _ (hsing? k hk))
      exact ⟨fsw, fun _ => ⟨h1, h2.trans (hlT.symm.trans rfl), h3⟩⟩
    · exact ⟨[], fun h => absurd h hk⟩
  choose fsW hfsW using hW0
  have hF0 : ∀ k, ∃ fsc : List (Seg Rew0), k < n →
      segsOf 0 (lenAt sA (2 * (idx + k)))
        (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).fwd) = some fsc ∧
      fsc.length = lenAt sA (2 * (idx + k) + 1) := by
    intro k
    by_cases hk : k < n
    · have hc := hokA.fwd_ok (idx + k) (by omega)
      rw [← hsrc k hk] at hc
      obtain ⟨fsc, h1, h2, -⟩ := segs_len (sig := P.sig) hc
      exact ⟨fsc, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hk⟩
  choose fsF hfsF using hF0
  have hB0 : ∀ k, ∃ fsc : List (Seg Rew0), k < n →
      segsOf 0 (lenAt sA (2 * (idx + k + 1)))
        (show List (Cone Rew0) from (body.source.getD k ⟨Rew.id 1, Rew.id 1⟩).bwd) = some fsc ∧
      fsc.length = lenAt sA (2 * (idx + k) + 1) := by
    intro k
    by_cases hk : k < n
    · have hc := hokA.bwd_ok (idx + k) (by omega)
      rw [← hsrc k hk] at hc
      obtain ⟨fsc, h1, h2, -⟩ := segs_len (sig := P.sig) hc
      exact ⟨fsc, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hk⟩
  choose fsB hfsB using hB0
  -- passive columns
  have pT : ∀ v < NC, ¬ act v → fsT[v]? = some .keep := fun v hv ha => by
    rw [List.getElem?_eq_getElem hv, kT _ fsT hfsT v hv ha]
  have pTB : ∀ v < NC, ¬ act v → fsTB[v]? = some .keep := fun v hv ha => by
    have hv' : v < fsTB.length := by rw [hlTB, ← hlT]; exact hv
    rw [List.getElem?_eq_getElem hv', kTB _ fsTB hfsTB v hv' ha]
  have pW : ∀ k < n, ∀ v < NC, ¬ act v → (fsW k)[v]? = some .keep := fun k hk v hv ha => by
    have hv' : v < (fsW k).length := by rw [(hfsW k hk).2.1]; exact hv
    rw [List.getElem?_eq_getElem hv',
      (kS k _ _ (hsing? k hk) (hsrc? k hk)).1 _ _ (hfsW k hk).1 v hv' ha]
  have pF : ∀ k < n, ∀ v < NC, ¬ act v → (fsF k)[segStart (fsW k) v]? = some .keep :=
    fun k hk v hv ha => keepBlocks_at
      ((kS k _ _ (hsing? k hk) (hsrc? k hk)).2 _ _ (hfsW k hk).1).1 (hfsF k hk).1
      ((hfsW k hk).2.2.trans (hfsF k hk).2.symm) (by rw [(hfsW k hk).2.1]; exact hv)
      (pW k hk v hv ha) ha
  have pB : ∀ k < n, ∀ v < NC, ¬ act v → (fsB k)[segStart (fsW k) v]? = some .keep :=
    fun k hk v hv ha => keepBlocks_at
      ((kS k _ _ (hsing? k hk) (hsrc? k hk)).2 _ _ (hfsW k hk).1).2 (hfsB k hk).1
      ((hfsW k hk).2.2.trans (hfsB k hk).2.symm) (by rw [(hfsW k hk).2.1]; exact hv)
      (pW k hk v hv ha) ha
  -- the regular witnesses
  have hR0 : ∀ k, ∃ fsr : List (Seg Rew0), k ≤ n →
      segsOf 0 (lenAt sA (2 * (idx + k)))
        (show List (Cone Rew0) from body.reg.getD k (Rew.id 1)) = some fsr ∧
      fsr.length = NC ∧ ∀ v < NC, ¬ act v → fsr[v]? = some .keep := by
    intro k
    by_cases hk : k < n
    · have hc := (hst k _ _ _ _ (hsrc? k hk) (hsing? k hk) (hreg? k (by omega))
        (hreg? (k + 1) (by omega))).1
      have hgs : segsOf 0 (fsF k).length
          (show List (Cone Rew0) from body.sing.getD k (Rew.id 1)) = some (fsW k) := by
        rw [(hfsF k hk).2]; exact (hfsW k hk).1
      obtain ⟨fsr, h1, h2, h3⟩ := comp_cols (sig := P.sig) hc (hfsF k hk).1 hgs
      refine ⟨fsr, fun _ => ⟨h1, h2.trans (hfsW k hk).2.1, fun v hv ha => ?_⟩⟩
      have hv' : v < (fsW k).length := by rw [(hfsW k hk).2.1]; exact hv
      have hk' := pW k hk v hv ha
      rw [List.getElem?_eq_getElem hv'] at hk'
      rw [h3 v hv' (Option.some.inj hk'), pF k hk v hv ha]
    · by_cases hkn : k = n
      · subst hkn
        have e : body.reg.getD n (Rew.id 1) = body.target.bwd := by
          rw [List.getLast?_eq_getElem?] at hlast
          rw [List.getD_eq_getElem?_getD, show n = body.reg.length - 1 by omega, hlast]
          rfl
        refine ⟨fsTB, fun _ => ⟨?_, hlTB.trans hlT.symm, pTB⟩⟩
        rw [e]; exact hfsTB
      · exact ⟨[], fun h => absurd h (by omega)⟩
  choose fsR hfsR using hR0
  exact ⟨NC, fsT, fsTB, fsR, fsW, fsF, fsB,
    { hT := hfsT, lT := rfl, pT := pT, hTB := hfsTB, lTB := hlTB.trans hlT.symm, pTB := pTB,
      hR := fun k hk => (hfsR k hk).1, lR := fun k hk => (hfsR k hk).2.1,
      pR := fun k hk => (hfsR k hk).2.2,
      hW := fun k hk => (hfsW k hk).1, lW := fun k hk => (hfsW k hk).2.1,
      wW := fun k hk => (hfsW k hk).2.2, pW := pW,
      hF := fun k hk => (hfsF k hk).1, lF := fun k hk => (hfsF k hk).2, pF := pF,
      hB := fun k hk => (hfsB k hk).1, lB := fun k hk => (hfsB k hk).2, pB := pB }⟩

end Diagram.Typing
