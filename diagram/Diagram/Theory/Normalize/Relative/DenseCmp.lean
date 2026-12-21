module

public import Diagram.Theory.Normalize.Relative.NfEq
public import Diagram.Theory.Normalize.Dense

/-!
# HRV's parallel stage versus N2's dense stage 1 (dimension 2)

A dense 2-diagram `D : Zigzag (L.zz)` is normalised in two stages by both
algorithms.  HRV first normalises every slice (the regular slices absolutely, each
singular slice relative to the two leg composites from its normalised neighbours),
giving the zigzag `P` (`NormOps.P`), and then deletes the cospans of `P` with unit legs.
N2 first coarsens the top bundle over the fixed base (`Dense.normalizeD`, stage 1),
then normalises the base.  This file compares the first stages, retained set by
retained set, for identity-based degeneracies (`rigidBase`) over a lawful level.

* `closureFam_eq_stepFam`: on a dense 2-diagram the arrows of the base all point
  into singular positions, so N2's forward closure of the nontrivially labelled
  singulars stops after one step (`stepFam`).
* `hrv_reg_keep`, `hrv_sing_keep`: **HRV's parallel stage is N2's fixed-base
  normaliser without pins.**  The singulars HRV retains in the regular slice `i`
  and in the singular slice `h` are exactly those of `closureFam` of the unpinned
  labels, over `rPos i` and `sPos h`.
* `hrv_reg_eq_stage1`, `hrv_sing_eq_stage1`: **unconditional agreement with N2's
  lawful stage 1** `(toTower2 D _).stage1` (`Dense.normalizeDL`), which is that
  unpinned closure.  `Relative/DenseAgree.lean` upgrades this to equality of the
  coarsened diagrams and of the full dimension-2 normal forms.
* `hrv_reg_le_normalizeD`, `hrv_sing_le_normalizeD`: the pinned stage 1 `normalizeD`
  retains everything HRV's parallel stage retains; `hrv_reg_eq_normalizeD`,
  `hrv_sing_eq_normalizeD`: if no pin fires, they retain the same singulars.
* **The pinned encoding retains more** (`hrv_ne_normalizeD`).  Take the ℕ-labelled
  2-diagram `sepD`, made of one cospan `A → B ← A`.  Here `A` has a single trivially
  labelled singular (`0 → 0 ← 0`), `B` has a singular labelled `1`, and both legs
  have singular component `0 ≤ 1`.  HRV's regular slice at height 0 deletes the
  singular, because its absolute normal form has length 0.  The pinned stage 1 keeps
  it, because the leg's component there is not an identity (`srcPin`): without the
  laws of `L`, strict normalisation cannot recover the component once the singular
  is deleted.  Lawful stage 1 deletes it, as HRV does, absorbing the component
  into the leg composite.  This separates HRV from the pinned encoding
  `normalizeD`, not from N2's lawful normal form.

The second stages are related in `Relative/Direction.lean`: HRV's top stage is N2's
retention-constrained terminal coarsening of `P`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Dense

variable {L : Level}

/-! ## Transport along equal zigzags and maps -/

theorem nonTriv_congr [DecidableEq L.Obj] [DecidableEq L.Mor] {Z Z' : Zigzag L} (e : Z = Z') (j : Fin Z.len) (j' : Fin Z'.len)
    (hj : j.val = j'.val) : nonTriv (LInt.ofZigzag Z) j = nonTriv (LInt.ofZigzag Z') j' := by
  subst e; rw [Fin.ext hj]

theorem sing_congr {f g : ZMap L} (e : f = g) (t : Fin f.dom.len) (t' : Fin g.dom.len)
    (ht : t.val = t'.val) : (f.sing t).val = (g.sing t').val := by
  subst e; rw [Fin.ext ht]

/-- The singular map of `g` on natural-number heights (`0` out of range). -/
def singN (g : ZMap L) (m : ℕ) : ℕ := if hm : m < g.dom.len then (g.sing ⟨m, hm⟩).val else 0

theorem singN_val (g : ZMap L) (t : Fin g.dom.len) : singN g t.val = (g.sing t).val := by
  simp [singN]

/-- The heights hit by a composite. -/
theorem comp_hit (f g : ZMap L) (hc : f.cod = g.dom) (φ : ℕ → Prop) :
    (∃ t : Fin (ZMap.comp f g).dom.len, φ ((ZMap.comp f g).sing t).val) ↔
      ∃ t : Fin f.dom.len, φ (singN g (f.sing t).val) := by
  obtain ⟨X, Y, s, r, sc, rc⟩ := f
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at hc; subst hc
  rw [ZMap.comp_mk]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [singN_val (ZMap.mk Y Z s' r' sc' rc') (s t)]; exact ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [singN_val (ZMap.mk Y Z s' r' sc' rc') (s t)] at ht; exact ht⟩

/-- The heights hit by the relative normalisation are the retained ones. -/
theorem normZ_hit (O : NormOps L) (T : Zigzag L) (S : List (ZMap L)) (φ : ℕ → Prop) :
    (∃ t : Fin (O.normZ T S).dom.len, φ ((O.normZ T S).sing t).val) ↔
      ∃ j : Fin T.len, O.keep T S j = true ∧ φ j.val := by
  rw [normZ_eq]
  change (∃ k : Fin (O.kept T S).length, φ ((O.kept T S).get k).val) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    have hm : (O.kept T S).get k ∈ O.kept T S := List.get_mem _ _
    unfold NormOps.kept at hm
    exact ⟨_, (List.mem_filter.mp hm).2, hk⟩
  · rintro ⟨j, hj, hφ⟩
    have hm : j ∈ O.kept T S := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
    exact ⟨k, by rw [hk]; exact hφ⟩

/-! ## Dense 2-diagrams: fibres and legs -/

/-- Slices and legs of a dense 2-diagram, typed in `Zigzag L` and `ZMap L`. -/
abbrev regZ (D : D2 L) (i : Fin (D.len + 1)) : Zigzag L := D.reg i
abbrev singZ (D : D2 L) (h : Fin D.len) : Zigzag L := D.sing h
abbrev fwdZ (D : D2 L) (h : Fin D.len) : ZMap L := D.fwd h
abbrev bwdZ (D : D2 L) (h : Fin D.len) : ZMap L := D.bwd h

theorem dense_fib_rPos (D : D2 L) (i : Fin (D.len + 1)) : fib D (rPos i) = regZ D i :=
  (dite_eq_left (show (rPos i).val % 2 = 0 by simp [rPos_val])).trans
    (congrArg D.reg (Fin.ext (by simp [rPos_val])))

theorem dense_fib_sPos (D : D2 L) (h : Fin D.len) : fib D (sPos h) = singZ D h :=
  (dite_eq_right (show ¬ (sPos h).val % 2 = 0 by simp [sPos_val])).trans
    (congrArg D.sing (Fin.ext (by simp [sPos_val]; omega)))

/-- The base incidences `2h` (forward leg) and `2h+1` (backward leg). -/
abbrev fwdA {K : ℕ} (h : Fin K) : Fin (2 * K) := ⟨2 * h.val, by omega⟩
abbrev bwdA {K : ℕ} (h : Fin K) : Fin (2 * K) := ⟨2 * h.val + 1, by omega⟩

theorem dense_arrMap_fwd (D : D2 L) (h : Fin D.len) :
    arrMap D (fwdA h) = fwdZ D h :=
  (ite_eq_left (show (2 * h.val) % 2 = 0 by omega)).trans (congrArg D.fwd (Fin.ext (by simp)))

theorem dense_arrMap_bwd (D : D2 L) (h : Fin D.len) :
    arrMap D (bwdA h) = bwdZ D h :=
  (ite_eq_right (show ¬ (2 * h.val + 1) % 2 = 0 by omega)).trans (congrArg D.bwd (Fin.ext (by simp; omega)))

theorem arrTgt_ne_arrSrc {K : ℕ} (a a' : Fin (2 * K)) : arrTgt a ≠ arrSrc a' := by
  intro e
  have := congrArg Fin.val e
  simp only [arrTgt, arrSrc] at this
  omega

theorem arrTgt_eq_sPos {K : ℕ} (a : Fin (2 * K)) (h : Fin K) (e : arrTgt a = sPos h) :
    a.val = 2 * h.val ∨ a.val = 2 * h.val + 1 := by
  have := congrArg Fin.val e
  simp only [arrTgt, sPos_val] at this
  omega

/-! ## N2's closure on a dense 2-diagram is one step -/

section Step

variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- Nontrivially labelled, or the image along a leg of a nontrivially labelled
singular of the leg's source. -/
def stepFam (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).len p)) : Bool :=
  nonTriv ((toTower2 D hD).X p) j ||
    (List.finRange (2 * D.len)).any fun a => decide (arrTgt a = p) &&
      (List.finRange ((toTower2 D hD).len (arrSrc a))).any fun j' =>
        nonTriv ((toTower2 D hD).X (arrSrc a)) j' && decide (((toTower2 D hD).sing a j').val = j.val)

theorem stepFam_true_iff (D : D2 L) (hD : Typed D) (p : Pos D.len) (j : Fin ((toTower2 D hD).len p)) :
    stepFam D hD p j = true ↔ nonTriv ((toTower2 D hD).X p) j = true ∨
      ∃ a, arrTgt a = p ∧ ∃ j', nonTriv ((toTower2 D hD).X (arrSrc a)) j' = true ∧
        ((toTower2 D hD).sing a j').val = j.val := by
  simp [stepFam, List.any_eq_true]

/-- No leg ends at a regular position. -/
theorem stepFam_even (D : D2 L) (hD : Typed D) (p : Pos D.len) (hp : ∀ a, arrTgt a ≠ p)
    (j : Fin ((toTower2 D hD).len p)) : stepFam D hD p j = nonTriv ((toTower2 D hD).X p) j := by
  rw [Bool.eq_iff_iff, stepFam_true_iff]
  constructor
  · rintro (h | ⟨a, ha, -⟩)
    · exact h
    · exact absurd ha (hp a)
  · exact Or.inl

theorem stepFam_closed (D : D2 L) (hD : Typed D) (a : Fin (2 * D.len))
    (j : Fin ((toTower2 D hD).len (arrSrc a))) (hj : stepFam D hD (arrSrc a) j = true) :
    stepFam D hD (arrTgt a) ((toTower2 D hD).sing a j) = true := by
  have h1 : nonTriv ((toTower2 D hD).X (arrSrc a)) j = true :=
    (stepFam_even D hD (arrSrc a) (fun a' => arrTgt_ne_arrSrc a' a) j).symm.trans hj
  exact (stepFam_true_iff D hD _ _).mpr (Or.inr ⟨a, rfl, j, h1, rfl⟩)

theorem closureFam_closed_dense (D : D2 L) (hD : Typed D) (a : Fin (2 * D.len))
    (j : Fin ((toTower2 D hD).len (arrSrc a)))
    (hj : (toTower2 D hD).bundle.closureFam (toTower2 D hD).X (arrSrc a) j = true) :
    (toTower2 D hD).bundle.closureFam (toTower2 D hD).X (arrTgt a) ((toTower2 D hD).sing a j) = true :=
  OBundle.closureFam_closed (toTower2 D hD).bundle (toTower2 D hD).X a j hj

/-- **N2's forward closure on a dense 2-diagram stops after one step.** -/
theorem closureFam_eq_stepFam (D : D2 L) (hD : Typed D) :
    (toTower2 D hD).bundle.closureFam (toTower2 D hD).X = stepFam D hD := by
  funext p j
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    exact OBundle.closureFam_least (toTower2 D hD).bundle (toTower2 D hD).X (stepFam D hD)
      (fun a j hj => stepFam_closed D hD a j hj)
      (fun p j hj => (stepFam_true_iff D hD _ _).mpr (Or.inl hj)) p j h
  · intro h
    rcases (stepFam_true_iff D hD p j).mp h with h | ⟨a, rfl, j', h1, h2⟩
    · exact OBundle.nonTriv_le_closureFam (toTower2 D hD).bundle (toTower2 D hD).X p j h
    · have := closureFam_closed_dense D hD a j'
        (OBundle.nonTriv_le_closureFam (toTower2 D hD).bundle (toTower2 D hD).X _ j' h1)
      have e : (toTower2 D hD).sing a j' = j := Fin.ext h2
      rwa [e] at this

/-- N2's stage 1 retains the closure of the unpinned labels … -/
theorem closureFam_le_normalizeD (D : D2 L) (hD : Typed D) (p : Pos D.len)
    (j : Fin ((toTower2 D hD).len p))
    (h : (toTower2 D hD).bundle.closureFam (toTower2 D hD).X p j = true) :
    (normalizeD D hD).ret p j = true := by
  rw [ret_normalizeD]
  exact OBundle.closureFam_least (toTower2 D hD).bundle (toTower2 D hD).X _
    (OBundle.closureFam_closed (toTower2 D hD).bundle (pinned D hD))
    (fun p j hj => OBundle.nonTriv_le_closureFam (toTower2 D hD).bundle (pinned D hD) p j
      ((nonTriv_pinned D hD p j).mpr (Or.inl hj)))
    p j h

/-- … and nothing more when no pin fires. -/
theorem normalizeD_ret_eq_closureFam (D : D2 L) (hD : Typed D)
    (hp : ∀ p (j : Fin ((toTower2 D hD).len p)), pin D p j.val = false) :
    (normalizeD D hD).ret = (toTower2 D hD).bundle.closureFam (toTower2 D hD).X := by
  funext p j
  rw [Bool.eq_iff_iff]
  refine ⟨fun h => ?_, closureFam_le_normalizeD D hD p j⟩
  rw [ret_normalizeD] at h
  refine OBundle.closureFam_least (toTower2 D hD).bundle (pinned D hD) _
    (OBundle.closureFam_closed (toTower2 D hD).bundle (toTower2 D hD).X) (fun p j hj => ?_) p j h
  rcases (nonTriv_pinned D hD p j).mp hj with h1 | h1
  · exact OBundle.nonTriv_le_closureFam (toTower2 D hD).bundle (toTower2 D hD).X p j h1
  · rw [hp p j] at h1; cases h1

end Step

/-! ## HRV's parallel stage -/

section HRV

variable [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {D : D2 L} (hD : D.OK)
include hL hid hD

local notation "O₀" => NormOps.rigidBase L isId

/-- The sink of HRV's singular slice `h`: the two leg composites. -/
abbrev sSinkZ (isId : L.Mor → Bool) (D : D2 L) (h : Fin D.len) : List (ZMap L) :=
  (NormOps.rigidBase L isId).zz.sSink D [] h

/-- **Regular slices**: HRV retains in `D.reg i` exactly what N2's unpinned closure
retains over `rPos i`. -/
theorem hrv_reg_keep (i : Fin (D.len + 1)) (j : Fin (regZ D i).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (rPos i))) (e : j.val = j'.val) :
    (O₀).keep (regZ D i) [] j =
      (toTower2 D (Typed.of_ok hD)).bundle.closureFam (toTower2 D (Typed.of_ok hD)).X (rPos i) j' :=
  (keep_rigid_eq_nonTriv (T := regZ D i) hL isId hid (hD.reg_ok i) j).trans
    ((nonTriv_congr (dense_fib_rPos D i).symm j j' e).trans
      ((stepFam_even D (Typed.of_ok hD) (rPos i) (fun a ha => by
        have := congrArg Fin.val ha
        simp only [arrTgt, rPos_val] at this
        omega) j').symm.trans
        (congrFun (congrFun (closureFam_eq_stepFam D (Typed.of_ok hD)) (rPos i)) j').symm))

omit hD in
/-- The heights hit by a leg composite `dR ≫ g` out of a regular slice `X`. -/
theorem leg_hit (X : Zigzag L) (hX : X.OK) (g : ZMap L) (hg : g.dom = X) (n : ℕ) :
    (∃ t : Fin (ZMap.comp ((O₀).normZ X []) g).dom.len,
        ((ZMap.comp ((O₀).normZ X []) g).sing t).val = n) ↔
      ∃ j : Fin X.len, nonTriv (LInt.ofZigzag X) j = true ∧ singN g j.val = n := by
  have hO := NormOps.rigidBase_correct hL isId hid
  rw [comp_hit _ _ ((normZ_cod hL hO hX (fun _ hf => by cases hf)).trans hg.symm)
    (fun m => m = n)]
  rw [normZ_hit (O₀) X [] (fun m => singN g m = n)]
  simp only [keep_rigid_eq_nonTriv hL isId hid hX]

/-- HRV's hits in a singular slice: through `fwd h` from `reg h`, or through
`bwd h` from `reg (h+1)`. -/
theorem hrv_sing_hit (h : Fin D.len) (n : ℕ) :
    hitBy (sSinkZ isId D h) n = true ↔
      (∃ j1 : Fin (regZ D h.castSucc).len, nonTriv (LInt.ofZigzag (regZ D h.castSucc)) j1 = true ∧
        singN (fwdZ D h) j1.val = n) ∨
      (∃ j2 : Fin (regZ D h.succ).len, nonTriv (LInt.ofZigzag (regZ D h.succ)) j2 = true ∧
        singN (bwdZ D h) j2.val = n) := by
  have hf : (fwdZ D h).dom = regZ D h.castSucc := hD.fwd_src h
  have hb : (bwdZ D h).dom = regZ D h.succ := hD.bwd_src h
  refine hitBy_iff.trans ?_
  refine Iff.trans ?_ (or_congr (leg_hit hL isId hid (regZ D h.castSucc) (hD.reg_ok _) _ hf n)
    (leg_hit hL isId hid (regZ D h.succ) (hD.reg_ok _) _ hb n))
  constructor
  · rintro ⟨f, hf, t, ht⟩
    cases hf with
    | head => exact Or.inl ⟨t, ht⟩
    | tail _ hf =>
      cases hf with
      | head => exact Or.inr ⟨t, ht⟩
      | tail _ hf => cases hf
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · exact ⟨_, List.mem_cons_self, t, ht⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, t, ht⟩

omit hL hid in
/-- N2's one-step closure at a singular position, unfolded. -/
theorem n2_sing_hit (h : Fin D.len) (n : ℕ) :
    (∃ a, arrTgt a = sPos h ∧ ∃ j'', nonTriv ((toTower2 D (Typed.of_ok hD)).X (arrSrc a)) j'' = true ∧
        ((toTower2 D (Typed.of_ok hD)).sing a j'').val = n) ↔
      (∃ j1 : Fin (regZ D h.castSucc).len, nonTriv (LInt.ofZigzag (regZ D h.castSucc)) j1 = true ∧
        singN (fwdZ D h) j1.val = n) ∨
      (∃ j2 : Fin (regZ D h.succ).len, nonTriv (LInt.ofZigzag (regZ D h.succ)) j2 = true ∧
        singN (bwdZ D h) j2.val = n) := by
  have hf : (fwdZ D h).dom = regZ D h.castSucc := hD.fwd_src h
  have hb : (bwdZ D h).dom = regZ D h.succ := hD.bwd_src h
  have fF := (congrArg (fib D) (arrSrc_fwd' h)).trans (dense_fib_rPos D h.castSucc)
  have fB := (congrArg (fib D) (arrSrc_bwd' h)).trans (dense_fib_rPos D h.succ)
  have eF : (toTower2 D (Typed.of_ok hD)).len (arrSrc (fwdA h)) = (regZ D h.castSucc).len :=
    congrArg Zigzag.len fF
  have eB : (toTower2 D (Typed.of_ok hD)).len (arrSrc (bwdA h)) = (regZ D h.succ).len :=
    congrArg Zigzag.len fB
  constructor
  · rintro ⟨a, ha, j'', h1, h2⟩
    rcases arrTgt_eq_sPos a h ha with ha' | ha'
    · obtain rfl : a = fwdA h := Fin.ext ha'
      refine Or.inl ⟨Fin.cast eF j'', (nonTriv_congr fF _ _ rfl).symm.trans h1, ?_⟩
      have hlt : j''.val < (fwdZ D h).dom.len := by rw [hf]; exact (Fin.cast eF j'').isLt
      refine Eq.trans ?_ h2
      exact (singN_val (fwdZ D h) ⟨j''.val, hlt⟩).trans
        (sing_congr (dense_arrMap_fwd D h).symm _ _ rfl)
    · obtain rfl : a = bwdA h := Fin.ext ha'
      refine Or.inr ⟨Fin.cast eB j'', (nonTriv_congr fB _ _ rfl).symm.trans h1, ?_⟩
      have hlt : j''.val < (bwdZ D h).dom.len := by rw [hb]; exact (Fin.cast eB j'').isLt
      refine Eq.trans ?_ h2
      exact (singN_val (bwdZ D h) ⟨j''.val, hlt⟩).trans
        (sing_congr (dense_arrMap_bwd D h).symm _ _ rfl)
  · rintro (⟨j1, h1, h2⟩ | ⟨j2, h1, h2⟩)
    · refine ⟨fwdA h, arrTgt_fwd' h, Fin.cast eF.symm j1,
        (nonTriv_congr fF _ _ rfl).trans h1, ?_⟩
      have hlt : j1.val < (fwdZ D h).dom.len := by rw [hf]; exact j1.isLt
      refine Eq.trans ?_ h2
      exact (sing_congr (dense_arrMap_fwd D h) _ ⟨j1.val, hlt⟩ rfl).trans
        (singN_val (fwdZ D h) ⟨j1.val, hlt⟩).symm
    · refine ⟨bwdA h, arrTgt_bwd' h, Fin.cast eB.symm j2,
        (nonTriv_congr fB _ _ rfl).trans h1, ?_⟩
      have hlt : j2.val < (bwdZ D h).dom.len := by rw [hb]; exact j2.isLt
      refine Eq.trans ?_ h2
      exact (sing_congr (dense_arrMap_bwd D h) _ ⟨j2.val, hlt⟩ rfl).trans
        (singN_val (bwdZ D h) ⟨j2.val, hlt⟩).symm

/-- **Singular slices**: HRV retains in `D.sing h`, relative to the two leg
composites, exactly what N2's unpinned closure retains over `sPos h`. -/
theorem hrv_sing_keep (h : Fin D.len) (j : Fin (singZ D h).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (sPos h))) (e : j.val = j'.val) :
    (O₀).keep (singZ D h) (sSinkZ isId D h) j =
      (toTower2 D (Typed.of_ok hD)).bundle.closureFam (toTower2 D (Typed.of_ok hD)).X (sPos h) j' := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hS : ZSinkOK (singZ D h) (sSinkZ isId D h) :=
    sSink_ok hL.zz (hO.zz hL) hD (fun _ hf => by cases hf) h
  refine (keep_rigid (T := singZ D h) hL isId hid (hD.sing_ok h) hS j).trans (Eq.trans ?_
    (congrFun (congrFun (closureFam_eq_stepFam D (Typed.of_ok hD)) (sPos h)) j').symm)
  refine Bool.eq_iff_iff.mpr (Bool.or_eq_true_iff.trans (Iff.trans ?_ (stepFam_true_iff _ _ _ _).symm))
  refine or_congr (iff_of_eq (congrArg (· = true) (nonTriv_congr (dense_fib_sPos D h).symm j j' e))) ?_
  exact (iff_of_eq (congrArg (fun n => hitBy (sSinkZ isId D h) n = true) e)).trans
    ((hrv_sing_hit hL isId hid hD h j'.val).trans (n2_sing_hit hD h j'.val).symm)

/-- **N2's stage 1 retains everything HRV's parallel stage retains**, in the regular … -/
theorem hrv_reg_le_normalizeD (i : Fin (D.len + 1)) (j : Fin (regZ D i).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (rPos i))) (e : j.val = j'.val)
    (hk : (O₀).keep (regZ D i) [] j = true) : (normalizeD D (Typed.of_ok hD)).ret (rPos i) j' = true :=
  closureFam_le_normalizeD _ _ _ _ ((hrv_reg_keep hL isId hid hD i j j' e).symm.trans hk)

/-- … and in the singular slices. -/
theorem hrv_sing_le_normalizeD (h : Fin D.len) (j : Fin (singZ D h).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (sPos h))) (e : j.val = j'.val)
    (hk : (O₀).keep (singZ D h) (sSinkZ isId D h) j = true) :
    (normalizeD D (Typed.of_ok hD)).ret (sPos h) j' = true :=
  closureFam_le_normalizeD _ _ _ _ ((hrv_sing_keep hL isId hid hD h j j' e).symm.trans hk)

/-- **Unconditional agreement with N2's unpinned stage 1** (the lawful dense stage 1,
`(toTower2 D hT).stage1`): HRV's parallel stage retains exactly the same singulars,
in the regular … -/
theorem hrv_reg_eq_stage1 (i : Fin (D.len + 1)) (j : Fin (regZ D i).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (rPos i))) (e : j.val = j'.val) :
    (O₀).keep (regZ D i) [] j = (toTower2 D (Typed.of_ok hD)).stage1.ret (rPos i) j' :=
  (hrv_reg_keep hL isId hid hD i j j' e).trans
    (congrFun (congrFun (ret_normalizeB (toTower2 D (Typed.of_ok hD)).bundle
      (toTower2 D (Typed.of_ok hD)).X) _) j').symm

/-- … and in the singular slices. -/
theorem hrv_sing_eq_stage1 (h : Fin D.len) (j : Fin (singZ D h).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (sPos h))) (e : j.val = j'.val) :
    (O₀).keep (singZ D h) (sSinkZ isId D h) j = (toTower2 D (Typed.of_ok hD)).stage1.ret (sPos h) j' :=
  (hrv_sing_keep hL isId hid hD h j j' e).trans
    (congrFun (congrFun (ret_normalizeB (toTower2 D (Typed.of_ok hD)).bundle
      (toTower2 D (Typed.of_ok hD)).X) _) j').symm

/-- **Agreement without pins**: if no pin fires, HRV's parallel stage and N2's stage 1
retain the same singulars, in the regular … -/
theorem hrv_reg_eq_normalizeD (hp : ∀ p (j : Fin ((toTower2 D (Typed.of_ok hD)).len p)), pin D p j.val = false)
    (i : Fin (D.len + 1)) (j : Fin (regZ D i).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (rPos i))) (e : j.val = j'.val) :
    (O₀).keep (regZ D i) [] j = (normalizeD D (Typed.of_ok hD)).ret (rPos i) j' :=
  (hrv_reg_keep hL isId hid hD i j j' e).trans
    (congrFun (congrFun (normalizeD_ret_eq_closureFam D _ hp) _) j').symm

/-- … and in the singular slices. -/
theorem hrv_sing_eq_normalizeD (hp : ∀ p (j : Fin ((toTower2 D (Typed.of_ok hD)).len p)), pin D p j.val = false)
    (h : Fin D.len) (j : Fin (singZ D h).len)
    (j' : Fin ((toTower2 D (Typed.of_ok hD)).len (sPos h))) (e : j.val = j'.val) :
    (O₀).keep (singZ D h) (sSinkZ isId D h) j = (normalizeD D (Typed.of_ok hD)).ret (sPos h) j' :=
  (hrv_sing_keep hL isId hid hD h j j' e).trans
    (congrFun (congrFun (normalizeD_ret_eq_closureFam D _ hp) _) j').symm

end HRV

/-! ## Separation from the pinned encoding: a pin that HRV deletes -/

section Separation

/-- `0 → 0 ← 0`: one trivially labelled singular. -/
def sepA : Zigzag (Level.ofPreorder ℕ) :=
  ⟨1, fun _ => (0 : ℕ), fun _ => (0 : ℕ), fun _ => ((0 : ℕ), (0 : ℕ)), fun _ => ((0 : ℕ), (0 : ℕ))⟩
/-- `0 → 1 ← 0`. -/
def sepB : Zigzag (Level.ofPreorder ℕ) :=
  ⟨1, fun _ => (0 : ℕ), fun _ => (1 : ℕ), fun _ => ((0 : ℕ), (1 : ℕ)), fun _ => ((0 : ℕ), (1 : ℕ))⟩
/-- The leg `sepA → sepB`: identity singular map, singular component `0 ≤ 1`. -/
def sepLeg : ZMap (Level.ofPreorder ℕ) :=
  ⟨sepA, sepB, id, id, fun _ => ((0 : ℕ), (1 : ℕ)), fun _ => ((0 : ℕ), (0 : ℕ))⟩
/-- The 2-diagram `sepA → sepB ← sepA`. -/
def sepD : Zigzag (Level.ofPreorder ℕ).zz :=
  ⟨1, fun _ => sepA, fun _ => sepB, fun _ => sepLeg, fun _ => sepLeg⟩

theorem sepA_ok : sepA.OK where
  reg_ok _ := trivial
  sing_ok _ := trivial
  fwd_ok _ := show (0 : ℕ) ≤ 0 from le_rfl
  bwd_ok _ := show (0 : ℕ) ≤ 0 from le_rfl
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

theorem sepB_ok : sepB.OK where
  reg_ok _ := trivial
  sing_ok _ := trivial
  fwd_ok _ := show (0 : ℕ) ≤ 1 by decide
  bwd_ok _ := show (0 : ℕ) ≤ 1 by decide
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

theorem sepLeg_ok : sepLeg.OK where
  dom_ok := sepA_ok
  cod_ok := sepB_ok
  mono := monotone_id
  reg_eq := by funext i; revert i; decide
  singC_ok _ := show (0 : ℕ) ≤ 1 by decide
  regC_ok _ := show (0 : ℕ) ≤ 0 from le_rfl
  singC_src _ := rfl
  singC_tgt _ := rfl
  regC_src _ := rfl
  regC_tgt _ := rfl
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  inner _ _ _ _ := rfl
  empty _ _ := rfl

theorem sepD_ok : sepD.OK where
  reg_ok _ := sepA_ok
  sing_ok _ := sepB_ok
  fwd_ok _ := sepLeg_ok
  bwd_ok _ := sepLeg_ok
  fwd_src _ := rfl
  fwd_tgt _ := rfl
  bwd_src _ := rfl
  bwd_tgt _ := rfl

/-- **Separation of HRV from the pinned encoding.**  In the regular slice at height 0
of `sepD`, HRV's parallel stage deletes the singular (it is not kept, and the
absolute normal form of the slice has length 0), while the pinned stage 1
`normalizeD` retains it (a pin: the leg's singular component there is `0 ≤ 1`, not
an identity).  Lawful stage 1 deletes it too (`normalizeDL_sepD`,
`Relative/DenseAgree.lean`). -/
theorem hrv_ne_normalizeD :
    (thinOps ℕ).keep (regZ sepD 0) [] ⟨0, by decide⟩ = false ∧
      ((thinOps ℕ).normZ (regZ sepD 0) []).dom.len = 0 ∧
      (normalizeD sepD (Typed.of_ok sepD_ok)).ret (rPos 0) ⟨0, by decide⟩ = true :=
  ⟨by decide +kernel, by decide +kernel, normalizeD_pins _ _ _ _ (by decide +kernel)⟩

end Separation

end Diagram.Theory.Normalize.Relative
