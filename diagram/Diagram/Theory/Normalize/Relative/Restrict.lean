module

public import Diagram.Theory.Normalize.Relative.Factor

/-!
# Deleting identity cospans: `Zigzag.restrict` and `insMap`

For a valid zigzag `P` and a strictly monotone `σ` whose unhit heights carry
identity cospans, `P.restrict σ` is valid and `insMap P σ : P.restrict σ → P` is a
simple degeneracy (HRV Lemma `degeneracy-cocartesian`: it inserts identity
cospans, with identity slices).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)

set_option linter.unusedSectionVars false

section
variable {P : Zigzag L} (hP : P.OK) {m : ℕ} {σ : Fin m → Fin P.len} (hσ : StrictMono σ)
  (hid : ∀ h : Fin P.len, (∀ k, σ k ≠ h) →
    P.fwd h = L.id (P.reg h.castSucc) ∧ P.bwd h = L.id (P.reg h.succ))
include hL hP hσ hid

theorem reg_unhit (h : Fin P.len) (hh : ∀ k, σ k ≠ h) : P.reg h.castSucc = P.reg h.succ := by
  obtain ⟨h1, h2⟩ := hid h hh
  have a := hP.fwd_tgt h
  have b := hP.bwd_tgt h
  rw [h1, hL.tgt_id] at a
  rw [h2, hL.tgt_id] at b
  rw [a, b]

theorem reg_rep (i : Fin (P.len + 1)) : P.reg (rep σ (regDual σ i)) = P.reg i := by
  apply block_induction hσ (fun i => P.reg (rep σ (regDual σ i)) = P.reg i)
  · rw [regDual_zero, rep_zero]
  · intro k; rw [regDual_succ_hit hσ, rep_succ]
  · intro h hh IH
    rw [← regDual_unhit hσ.monotone h hh, IH, reg_unhit hL hP hσ hid h hh]

theorem restrict_fwd_src (k : Fin m) : L.src (P.fwd (σ k)) = P.reg (rep σ k.castSucc) := by
  rw [hP.fwd_src, ← regDual_castSucc_hit hσ k, reg_rep hL hP hσ hid]

theorem restrict_bwd_src (k : Fin m) : L.src (P.bwd (σ k)) = P.reg (rep σ k.succ) := by
  rw [hP.bwd_src, rep_succ]

theorem restrict_ok : (P.restrict σ).OK where
  reg_ok _ := hP.reg_ok _
  sing_ok _ := hP.sing_ok _
  fwd_ok _ := hP.fwd_ok _
  bwd_ok _ := hP.bwd_ok _
  fwd_src k := restrict_fwd_src hL hP hσ hid k
  fwd_tgt _ := hP.fwd_tgt _
  bwd_src k := restrict_bwd_src hL hP hσ hid k
  bwd_tgt _ := hP.bwd_tgt _

theorem insMap_ok : (insMap P σ).OK where
  dom_ok := restrict_ok hL hP hσ hid
  cod_ok := hP
  mono := hσ.monotone
  reg_eq := rfl
  singC_ok k := hL.id_ok _ (hP.sing_ok _)
  regC_ok i := hL.id_ok _ (hP.reg_ok _)
  singC_src k := hL.src_id _
  singC_tgt k := hL.tgt_id _
  regC_src i := by
    change L.src (L.id (P.reg i)) = P.reg (rep σ (regDual σ i))
    rw [hL.src_id]; exact (reg_rep hL hP hσ hid i).symm
  regC_tgt i := hL.tgt_id _
  left i j h1 h2 := by
    change σ j = i at h2
    subst h2
    change L.comp (P.fwd (σ j)) (L.id (P.sing (σ j))) = L.comp (L.id (P.reg (σ j).castSucc)) (P.fwd (σ j))
    exact fwd_id_eq hL hP (σ j)
  right i j h1 h2 := by
    change σ j = i at h2
    subst h2
    change L.comp (P.bwd (σ j)) (L.id (P.sing (σ j))) = L.comp (L.id (P.reg (σ j).succ)) (P.bwd (σ j))
    exact bwd_id_eq hL hP (σ j)
  inner j j' h1 h2 := by
    have := hσ.injective h2
    rw [this] at h1; omega
  empty i h := by
    change regDual σ i.castSucc = regDual σ i.succ at h
    have hh : ∀ k, σ k ≠ i := unhit_of_regDual_eq hσ i h
    change L.comp (L.id (P.reg i.castSucc)) (P.fwd i) = L.comp (L.id (P.reg i.succ)) (P.bwd i)
    obtain ⟨e1, e2⟩ := hid i hh
    rw [e1, e2]
    exact congrArg (fun x => L.comp (L.id x) (L.id x)) (reg_unhit hL hP hσ hid i hh)

include hO in
theorem insMap_deg : NormOps.DegZ O.Deg (insMap P σ) where
  ok := insMap_ok hL hP hσ hid
  strict := hσ
  singC k := hO.deg_id _ (hP.sing_ok _)
  regC i := hO.deg_id _ (hP.reg_ok _)
  unhit h hh := by
    change O.Deg (L.comp (L.id (P.reg h.castSucc)) (P.fwd h))
    rw [(hid h hh).1]
    exact (hL.id_id _ (hP.reg_ok _)).symm ▸ hO.deg_id _ (hP.reg_ok _)

end

end Diagram.Theory.Normalize.Relative
