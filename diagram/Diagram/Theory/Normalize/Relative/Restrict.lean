module

public import Diagram.Theory.Normalize.Relative.Factor

/-!
# Deleting cospans of units: `Zigzag.restrict` and `insMap`

For a valid zigzag `P` and a strictly monotone `σ` whose unhit heights carry cospans
of units, `P.restrict σ O.inv` is valid and `insMap P σ O.inv : P.restrict σ → P` is
a simple degeneracy (HRV Lemma `degeneracy-cocartesian`: it inserts cospans of
isomorphisms).  Its regular components are the composites `chain` of the deleted
cospans, which are units.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)

set_option linter.unusedSectionVars false

theorem hitσ_iff {n m : ℕ} {σ : Fin m → Fin n} {h : Fin n} : hitσ σ h = true ↔ ∃ k, σ k = h := by
  simp [hitσ]

section

variable {P : Zigzag L} (hP : P.OK) {m : ℕ} {σ : Fin m → Fin P.len} (hσ : StrictMono σ)
  (hU : ∀ h : Fin P.len, (∀ k, σ k ≠ h) → O.IsUnit (P.fwd h) ∧ O.IsUnit (P.bwd h))
include hL hO hP hσ hU

omit hL hO hP hσ hU in
theorem chain_hit (k : Fin m) : chain P σ O.inv (σ k).succ = L.id (P.reg (σ k).succ) := by
  unfold chain
  simp only [Fin.val_succ, chainN, (σ k).isLt, dite_true]
  rw [if_pos (hitσ_iff.mpr ⟨k, rfl⟩)]
  rfl

omit hL hO hP hσ hU in
theorem chain_unhit (h : Fin P.len) (hh : ∀ k, σ k ≠ h) :
    chain P σ O.inv h.succ =
      L.comp (chain P σ O.inv h.castSucc) (L.comp (P.fwd h) (O.inv (P.bwd h))) := by
  unfold chain
  simp only [Fin.val_succ, chainN, h.isLt, dite_true]
  rw [if_neg (by rw [hitσ_iff]; rintro ⟨k, hk⟩; exact hh k hk)]
  rfl

/-- The composites of deleted cospans are units from the representative height. -/
theorem chain_spec (i : Fin (P.len + 1)) :
    O.IsUnit (chain P σ O.inv i) ∧ L.src (chain P σ O.inv i) = P.reg (rep σ (regDual σ i)) ∧
      L.tgt (chain P σ O.inv i) = P.reg i := by
  suffices H : ∀ n (hn : n < P.len + 1), O.IsUnit (chain P σ O.inv ⟨n, hn⟩) ∧
      L.src (chain P σ O.inv ⟨n, hn⟩) = P.reg (rep σ (regDual σ ⟨n, hn⟩)) ∧
      L.tgt (chain P σ O.inv ⟨n, hn⟩) = P.reg ⟨n, hn⟩ from H i.val i.isLt
  intro n
  induction n with
  | zero =>
    intro hn
    have e : (⟨0, hn⟩ : Fin (P.len + 1)) = 0 := rfl
    rw [e, regDual_zero, rep_zero]
    refine ⟨unit_id hL hO (hP.reg_ok 0), ?_, ?_⟩
    · exact hL.src_id _
    · exact hL.tgt_id _
  | succ n ih =>
    intro hn
    have hn' : n < P.len := by omega
    set h : Fin P.len := ⟨n, hn'⟩
    have e1 : (⟨n + 1, hn⟩ : Fin (P.len + 1)) = h.succ := rfl
    have e0 : (⟨n, by omega⟩ : Fin (P.len + 1)) = h.castSucc := rfl
    obtain ⟨u0, s0, t0⟩ := ih (by omega)
    rw [e0] at u0 s0 t0
    rw [e1]
    by_cases hh : ∃ k, σ k = h
    · obtain ⟨k, hk⟩ := hh
      rw [← hk, chain_hit, regDual_succ_hit hσ, rep_succ]
      exact ⟨unit_id hL hO (hP.reg_ok _), hL.src_id _, hL.tgt_id _⟩
    · push Not at hh
      rw [chain_unhit h hh, ← regDual_unhit hσ.monotone h hh]
      obtain ⟨uf, ub⟩ := hU h hh
      have pb := (unit_pair hL hO ub).2.2
      have e2 : L.tgt (P.fwd h) = L.src (O.inv (P.bwd h)) := by rw [hP.fwd_tgt, ← pb.tf, hP.bwd_tgt]
      have e3 : L.tgt (chain P σ O.inv h.castSucc) = L.src (L.comp (P.fwd h) (O.inv (P.bwd h))) := by
        rw [t0, hL.src_comp _ _ e2, hP.fwd_src]
      refine ⟨unit_comp hL hO u0 (unit_comp hL hO uf (unit_inv_unit hL hO ub) e2) e3, ?_, ?_⟩
      · rw [hL.src_comp _ _ e3, s0]
      · rw [hL.tgt_comp _ _ e3, hL.tgt_comp _ _ e2, pb.tg, hP.bwd_src]

theorem restrict_fwd_src (k : Fin m) :
    L.src (L.comp (chain P σ O.inv (σ k).castSucc) (P.fwd (σ k))) = P.reg (rep σ k.castSucc) := by
  obtain ⟨_, s, t⟩ := chain_spec hL hO hP hσ hU (σ k).castSucc
  rw [hL.src_comp _ _ (by rw [t, hP.fwd_src]), s, regDual_castSucc_hit hσ]

theorem restrict_ok : (P.restrict σ O.inv).OK where
  reg_ok _ := hP.reg_ok _
  sing_ok _ := hP.sing_ok _
  fwd_ok k := by
    obtain ⟨u, _, t⟩ := chain_spec hL hO hP hσ hU (σ k).castSucc
    exact hL.comp_ok _ _ u.1 (hP.fwd_ok _) (by rw [t, hP.fwd_src])
  bwd_ok _ := hP.bwd_ok _
  fwd_src k := restrict_fwd_src hL hO hP hσ hU k
  fwd_tgt k := by
    obtain ⟨_, _, t⟩ := chain_spec hL hO hP hσ hU (σ k).castSucc
    change L.tgt (L.comp _ _) = _
    rw [hL.tgt_comp _ _ (by rw [t, hP.fwd_src]), hP.fwd_tgt]
  bwd_src k := by
    change L.src (P.bwd (σ k)) = P.reg (rep σ k.succ)
    rw [hP.bwd_src, rep_succ]
  bwd_tgt _ := hP.bwd_tgt _

theorem insMap_ok : (insMap P σ O.inv).OK where
  dom_ok := restrict_ok hL hO hP hσ hU
  cod_ok := hP
  mono := hσ.monotone
  reg_eq := rfl
  singC_ok k := hL.id_ok _ (hP.sing_ok _)
  regC_ok i := (chain_spec hL hO hP hσ hU i).1.1
  singC_src k := hL.src_id _
  singC_tgt k := hL.tgt_id _
  regC_src i := (chain_spec hL hO hP hσ hU i).2.1
  regC_tgt i := (chain_spec hL hO hP hσ hU i).2.2
  left i j h1 h2 := by
    change σ j = i at h2
    subst h2
    obtain ⟨u, _, t⟩ := chain_spec hL hO hP hσ hU (σ j).castSucc
    change L.comp (L.comp (chain P σ O.inv (σ j).castSucc) (P.fwd (σ j))) (L.id (P.sing (σ j))) =
      L.comp (chain P σ O.inv (σ j).castSucc) (P.fwd (σ j))
    have e : L.tgt (L.comp (chain P σ O.inv (σ j).castSucc) (P.fwd (σ j))) = P.sing (σ j) := by
      rw [hL.tgt_comp _ _ (by rw [t, hP.fwd_src]), hP.fwd_tgt]
    rw [← e, hL.comp_id _ (hL.comp_ok _ _ u.1 (hP.fwd_ok _) (by rw [t, hP.fwd_src]))]
  right i j h1 h2 := by
    change σ j = i at h2
    subst h2
    change L.comp (P.bwd (σ j)) (L.id (P.sing (σ j))) = L.comp (chain P σ O.inv (σ j).succ) (P.bwd (σ j))
    rw [chain_hit, ← hP.bwd_src, hL.id_comp _ (hP.bwd_ok _), ← hP.bwd_tgt, hL.comp_id _ (hP.bwd_ok _)]
  inner j j' h1 h2 := by
    have := hσ.injective h2
    rw [this] at h1; omega
  empty i h := by
    change regDual σ i.castSucc = regDual σ i.succ at h
    have hh : ∀ k, σ k ≠ i := unhit_of_regDual_eq hσ i h
    change L.comp (chain P σ O.inv i.castSucc) (P.fwd i) = L.comp (chain P σ O.inv i.succ) (P.bwd i)
    obtain ⟨u, _, t⟩ := chain_spec hL hO hP hσ hU i.castSucc
    obtain ⟨_, ub⟩ := hU i hh
    have pb := (unit_pair hL hO ub).2.2
    have e2 : L.tgt (P.fwd i) = L.src (O.inv (P.bwd i)) := by rw [hP.fwd_tgt, ← pb.tf, hP.bwd_tgt]
    rw [chain_unhit i hh, hL.assoc _ _ _ u.1 (hL.comp_ok _ _ (hP.fwd_ok i) pb.okg e2) (hP.bwd_ok i)
      (by rw [t, hL.src_comp _ _ e2, hP.fwd_src]) (by rw [hL.tgt_comp _ _ e2, pb.tg]),
      hL.assoc _ _ _ (hP.fwd_ok i) pb.okg (hP.bwd_ok i) e2 pb.tg, pb.gf, ← pb.tf, hP.bwd_tgt, ← hP.fwd_tgt,
      hL.comp_id _ (hP.fwd_ok i)]

theorem insMap_deg : NormOps.DegZ O.Deg (insMap P σ O.inv) where
  ok := insMap_ok hL hO hP hσ hU
  strict := hσ
  singC k := hO.deg_id _ (hP.sing_ok _)
  regC i := unit_deg hL hO (chain_spec hL hO hP hσ hU i).1
  unhit h hh := by
    change O.Deg (L.comp (chain P σ O.inv h.castSucc) (P.fwd h))
    obtain ⟨u, _, t⟩ := chain_spec hL hO hP hσ hU h.castSucc
    exact hO.deg_comp _ _ (unit_deg hL hO u) (unit_deg hL hO (hU h hh).1) (by rw [t, hP.fwd_src])

end

end Diagram.Theory.Normalize.Relative
