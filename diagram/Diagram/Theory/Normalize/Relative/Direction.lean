module

public import Diagram.Theory.Normalize.Relative.NfEq
public import Diagram.Theory.Normalize.Relative.IsoNormal

/-!
# B3: the direction of normalisation, level by level

N2 normalises a labelled interval `T` by a **terminal outgoing coarsening**
`q : T ⟶ N`: every labelled coarsening `r : T ⟶ D` has a unique `h : D ⟶ N` with
`h ∘ r = q` (`normalize_universal`).  HRV normalises by a **least incoming
degeneracy** `d : N ⟶ T` through which the sink factors (`normZ_least`).  This file
compares the two orders, their transports, and their outputs.

The comparison is stated once, for the **top stage** over any lawful level `L` and
any correct normaliser with trivial units, and then iterated as `Correct.zz` is:
HRV's dimension-`(n+1)` normal form first normalises the slices in dimension `n`
(the zigzag `P`), then deletes cospans of `P`.  That second step is a dimension-1
problem over the level `Zⁿ(L)`, and it is exactly N2's terminal outgoing
coarsening of `P` with the hit heights as retention constraints
(`iter_norm_eq_normalizeRel`, `relNorm_succ_eq`; orders: `direction_iter`).  In
dimension 1 with identity-based degeneracies `P = T`, and every degeneracy is a
re-insertion map (`deg_eq_degR`).

**Admissible families.**  At the top stage both families are parameterised by the
same retained sets `R ⊆ {singular heights of P}`: those containing every
non-trivially labelled singular (`Adm`).

* coarsenings: `ret r` is admissible (`LCoarsening.nonTriv_le`), every admissible `R`
  is realised (`coarseningR`, with `ret = R`), and coarsenings with the same retained
  set are equal up to the canonical identification (`coarsening_agree_of_ret`);
* degeneracies: every admissible `R` is realised by the re-insertion map `degR R`
  (`degR_deg`, `degR_img`).  In dimension 1 these are all the degeneracies: the
  image of a degeneracy is admissible (`deg_img_triv`), and degeneracies with the
  same image are *equal* (`deg_eq_of_img`, `deg_eq_degR`).  Above dimension 1 a
  degeneracy may also delete a cospan whose two legs are one degeneracy; HRV's
  normal form never needs these, since after normalising slices it deletes only
  cospans of units.

The deleted set of either is the complement of `R`.

**Orders.**  On the common parameter both orders are inclusion of retained sets, but
the arrows go in opposite directions:

* `coarsening_hom_iff`: an arrow `r ⟶ q` of coarsenings out of `T` (`h ∘ r = q`)
  exists iff `ret q ⊆ ret r`;
* `degR_factors_iff`: `degR R'` factors through `degR R` iff `R' ⊆ R`
  (`zz_factors_iff_img'`: factorisation through a degeneracy with unit components is
  image inclusion; in dimension 1, `deg_factors_iff` for every degeneracy, also for
  the iso-normal form);
* `direction`: for admissible `R, R'`, `coarseningR R ⟶ coarseningR R'` iff
  `R' ⊆ R` iff `degR R' ⟶ degR R`.  The correspondence `R ↦ (coarseningR R, degR R)`
  reverses arrows; the terminal coarsening and the least degeneracy both retain the
  least admissible set.

**Transport.**  `coarseningR R` is the Wraith dual of `degR R`: on regular positions
it is the regular map of the degeneracy (`transport_rPos`), and on singular
positions it is a retraction of the degeneracy's singular map (`transport_sPos`).

**Outputs, with sinks.**  A sink `S` imposes the constraint "retain every hit height".
`IsTerminalRel M q` is terminality among coarsenings retaining `M`; it holds iff
`ret q = nonTriv ∨ M` (`isTerminalRel_iff`).  HRV's relative normal form in dimension 1
is the target of the terminal coarsening retaining the hit heights
(`hrv_isTerminalRel`, `normZ_eq_terminalRel`; `relNorm_one_eq` for thin labels), and
in every dimension the top stage is (`top_isTerminalRel`,
`normZ_eq_terminalRel_top`).  For
the empty sink this is `normZ_rigid_eq_nf`.  For the iso-normal form, the outputs
agree with all of the above exactly when isomorphisms are identities
(`rigid_eq_iso_iff`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape Diagram.Theory.Normalize

set_option linter.unusedSectionVars false

variable {L : Level}

/-- `n` is in the image of the singular map of `f`. -/
def Img (f : ZMap L) (n : ℕ) : Prop := ∃ k, (f.sing k).val = n

/-- Decidable form of `Img`. -/
def imgB (f : ZMap L) (n : ℕ) : Bool := (List.finRange f.dom.len).any (fun k => (f.sing k).val == n)

theorem imgB_iff (f : ZMap L) (n : ℕ) : imgB f n = true ↔ Img f n := by
  simp [imgB, Img]

/-! ## The HRV order: factorisation through a degeneracy with unit components -/

section Deg

variable {O : NormOps L} (hL : Lawful L) (hO : O.Correct)
include hL hO

/-- A valid map factors through a degeneracy with the same target whose components
are units iff its singular image lies in the degeneracy's. -/
theorem zz_factors_iff_img' (f d : ZMap L) (hf : f.OK) (hd : NormOps.DegZ O.Deg d)
    (hc : f.cod = d.cod) (hreg : ∀ i, O.IsUnit (d.regC i)) (hsing : ∀ k, O.IsUnit (d.singC k)) :
    Factors L.zz f d ↔ ∀ t, Img d (f.sing t).val := by
  constructor
  · rintro ⟨g, go, gc, rfl⟩ t
    obtain ⟨j, hj⟩ := comp_sing_hit g d gc t
    exact ⟨j, hj.symm⟩
  · intro h1
    apply zz_factors_of hL hO d f hd hf hc h1
    · intro i
      have := regCN_ok f hf hc i
      exact factors_unit hL hO (hreg i) this.1 (this.2.trans (hd.ok.regC_tgt i).symm)
    · intro t k hk
      have := singC_ok_tgt f hf hc t (d.sing k) hk.symm
      exact factors_unit hL hO (hsing k) this.1 (this.2.trans (hd.ok.singC_tgt k).symm)

/-- In dimension 1 (degeneracies one level down are units, rigid or iso base),
factorisation through a degeneracy is image inclusion. -/
theorem zz_factors_iff_img (hDU : ∀ f, O.Deg f → O.IsUnit f) (f d : ZMap L) (hf : f.OK)
    (hd : NormOps.DegZ O.Deg d) (hc : f.cod = d.cod) : Factors L.zz f d ↔ ∀ t, Img d (f.sing t).val :=
  zz_factors_iff_img' hL hO f d hf hd hc (fun i => hDU _ (hd.regC i)) (fun k => hDU _ (hd.singC k))

theorem img_incl_iff (d d' : ZMap L) : (∀ t, Img d' (d.sing t).val) ↔ ∀ n, Img d n → Img d' n := by
  constructor
  · rintro h n ⟨t, rfl⟩; exact h t
  · intro h t; exact h _ ⟨t, rfl⟩

/-- **The HRV order** on dimension-1 degeneracies into `T`: `d ⟶ d'` iff
`img d ⊆ img d'`. -/
theorem deg_factors_iff (hDU : ∀ f, O.Deg f → O.IsUnit f) (d d' : ZMap L)
    (hd : NormOps.DegZ O.Deg d) (hd' : NormOps.DegZ O.Deg d') (hc : d.cod = d'.cod) :
    Factors L.zz d d' ↔ ∀ n, Img d n → Img d' n := by
  rw [zz_factors_iff_img hL hO hDU d d' hd.ok hd' hc, img_incl_iff hL hO]

end Deg

/-! ## Outgoing coarsenings and retention constraints (any level) -/

section Coarse

/-- Admissible retained sets: every deleted singular is trivially labelled. -/
abbrev Adm (T : Zigzag L) (R : Fin T.len → Bool) : Prop := ∀ h, R h = false → (LInt.ofZigzag T).Triv h

/-- Admissible sets contain the non-trivial singulars. -/
theorem adm_iff [DecidableEq L.Obj] [DecidableEq L.Mor] {T : Zigzag L} (R : Fin T.len → Bool) :
    Adm T R ↔ ∀ h, nonTriv (LInt.ofZigzag T) h = true → R h = true := by
  constructor
  · intro hR h hn
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    exact (nonTriv_eq_true.mp hn) (hR h hc)
  · intro hR h hk
    by_contra hc
    have := hR h (nonTriv_eq_true.mpr hc)
    rw [hk] at this; cases this

theorem coarsening_adm [DecidableEq L.Obj] [DecidableEq L.Mor] {T : Zigzag L}
    (r : LCoarsening (LInt.ofZigzag T)) : Adm T (ret r.map) :=
  (adm_iff _).mpr r.nonTriv_le

/-- **The N2 order** on coarsenings out of `X`: `r ⟶ q` iff `ret q ⊆ ret r`. -/
theorem coarsening_hom_iff {k : ℕ} {X : LInt L k} (r q : LCoarsening X) :
    (∃ h : Pos r.m → Pos q.m, IsCoarsening h ∧ h ∘ r.map = q.map ∧ LInt.pull h q.tgt = r.tgt) ↔
      ∀ j, ret q.map j = true → ret r.map j = true := by
  constructor
  · rintro ⟨h, hh, e, -⟩
    exact (factor_iff r.isCoarsening q.isCoarsening).mp ⟨h, hh, e⟩
  · intro H
    exact (r.existsUnique_factor q H).exists

/-- Coarsenings with the same retained set agree (same size, map and target). -/
theorem coarsening_agree_of_ret {k : ℕ} {X : LInt L k} (r q : LCoarsening X)
    (e : ret r.map = ret q.map) :
    q.m = r.m ∧ (∀ p, (q.map p).val = (r.map p).val) ∧ q.tgt.toZigzag = r.tgt.toZigzag := by
  obtain ⟨h, hh, he, hp⟩ := (coarsening_hom_iff r q).mpr (fun j hj => by rw [e]; exact hj)
  obtain ⟨h', hh', -, -⟩ := (coarsening_hom_iff q r).mpr (fun j hj => by rw [← e]; exact hj)
  exact LCoarsening.agree_of_factors hh he hp hh'

/-- Terminality among the coarsenings out of `X` that retain `M`. -/
def IsTerminalRel {k : ℕ} {X : LInt L k} (M : Fin k → Bool) (q : LCoarsening X) : Prop :=
  (∀ j, M j = true → ret q.map j = true) ∧
    ∀ r : LCoarsening X, (∀ j, M j = true → ret r.map j = true) →
      ∃! h : Pos r.m → Pos q.m, IsCoarsening h ∧ h ∘ r.map = q.map ∧ LInt.pull h q.tgt = r.tgt

variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- N2 with retention constraints: retain the non-trivial singulars and `M`. -/
def normalizeRel {k : ℕ} (X : LInt L k) (M : Fin k → Bool) : LCoarsening X where
  m := numRet (fun j => nonTriv X j || M j)
  map := ofBits (fun j => nonTriv X j || M j)
  tgt := LInt.descend (ofBits (fun j => nonTriv X j || M j)) X
  isCoarsening := isCoarsening_ofBits _
  pull_eq := LInt.pull_descend (isCoarsening_ofBits _) fun j hj => by
    rw [ret_ofBits, Bool.or_eq_false_iff] at hj; exact nonTriv_eq_false.mp hj.1

theorem isTerminalRel_of_ret {k : ℕ} {X : LInt L k} (M : Fin k → Bool) (q : LCoarsening X)
    (hq : ret q.map = fun j => nonTriv X j || M j) : IsTerminalRel M q := by
  refine ⟨fun j hj => by rw [hq]; simp [hj], fun r hr => r.existsUnique_factor q fun j hj => ?_⟩
  rw [hq] at hj
  rcases Bool.or_eq_true_iff.mp hj with h | h
  · exact r.nonTriv_le j h
  · exact hr j h

/-- **Relative terminality** holds exactly for the coarsenings retaining
`nonTriv ∨ M`. -/
theorem isTerminalRel_iff {k : ℕ} {X : LInt L k} (M : Fin k → Bool) (q : LCoarsening X) :
    IsTerminalRel M q ↔ ret q.map = fun j => nonTriv X j || M j := by
  refine ⟨fun hq => ?_, isTerminalRel_of_ret M q⟩
  have h₀ := isTerminalRel_of_ret M (normalizeRel X M) (ret_ofBits _)
  obtain ⟨h, ⟨hh, e, ep⟩, -⟩ := hq.2 _ h₀.1
  obtain ⟨h', ⟨hh', -, -⟩, -⟩ := h₀.2 _ hq.1
  obtain ⟨-, hv, -⟩ := LCoarsening.agree_of_factors hh e ep hh'
  rw [← (ret_ofBits _ : ret (normalizeRel X M).map = _)]
  funext j
  simp only [ret, hv]
  rfl

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- Relatively terminal coarsenings agree. -/
theorem terminalRel_unique {k : ℕ} {X : LInt L k} {M : Fin k → Bool} {q q' : LCoarsening X}
    (hq : IsTerminalRel M q) (hq' : IsTerminalRel M q') :
    q.m = q'.m ∧ (∀ p, (q.map p).val = (q'.map p).val) ∧ q.tgt.toZigzag = q'.tgt.toZigzag := by
  obtain ⟨h, ⟨hh, e, ep⟩, -⟩ := hq.2 q' hq'.1
  obtain ⟨h', ⟨hh', -, -⟩, -⟩ := hq'.2 q hq.1
  exact LCoarsening.agree_of_factors hh e ep hh'

end Coarse

/-! ## The direction of factorisation at the top stage (any level with trivial units) -/

section Top

variable (hL : Lawful L) {O : NormOps L} (hO : O.Correct) (hU : O.UnitsTrivial) {P : Zigzag L}
  (hP : P.OK)
include hL hO hU hP

omit hL hO hU hP in
/-- The degeneracy enumerating `R`: re-insert the cospans outside `R`. -/
abbrev degR (O : NormOps L) (P : Zigzag L) (R : Fin P.len → Bool) : ZMap L :=
  insMap P (enumR R) O.inv

omit hU in
theorem degR_deg (R : Fin P.len → Bool) (hR : Adm P R) : NormOps.DegZ O.Deg (degR O P R) :=
  insMap_deg hL hO hP (enumR_strictMono R) (core_hU hL hO hP R hR)

omit hL hO hU hP in
theorem degR_img (R : Fin P.len → Bool) (h : Fin P.len) : Img (degR O P R) h.val ↔ R h = true := by
  rw [← mem_range_enumR R h]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, Fin.ext hk⟩, fun ⟨k, hk⟩ => ⟨k, congrArg Fin.val hk⟩⟩

omit hU in
theorem degR_units (R : Fin P.len → Bool) (hR : Adm P R) :
    (∀ i, O.IsUnit ((degR O P R).regC i)) ∧ ∀ k, O.IsUnit ((degR O P R).singC k) :=
  ⟨fun i => (chain_spec hL hO hP (enumR_strictMono R) (core_hU hL hO hP R hR) i).1,
    fun _ => unit_id hL hO (hP.sing_ok _)⟩

omit hU in
/-- Factorisation between re-insertion maps is inclusion of retained sets. -/
theorem degR_factors_iff (R R' : Fin P.len → Bool) (hR : Adm P R) (hR' : Adm P R') :
    Factors L.zz (degR O P R') (degR O P R) ↔ ∀ j, R' j = true → R j = true := by
  obtain ⟨u1, u2⟩ := degR_units hL hO hP R hR
  rw [zz_factors_iff_img' hL hO _ _ (degR_deg hL hO hP R' hR').ok (degR_deg hL hO hP R hR) rfl
    u1 u2, img_incl_iff hL hO]
  constructor
  · intro H j hj
    exact (degR_img R j).mp (H _ ((degR_img R' j).mpr hj))
  · rintro H n ⟨k, rfl⟩
    exact (degR_img R _).mpr (H _ ((degR_img R' _).mp ⟨k, rfl⟩))

/-- **B3 (the direction of factorisation).**  For admissible retained sets of a
valid zigzag `P` over any lawful level with trivial units, an arrow of outgoing
coarsenings `coarseningR R ⟶ coarseningR R'` exists iff `R' ⊆ R`, iff the incoming
degeneracy `degR R'` factors through `degR R`.  Arrows are reversed: terminal
outgoing coarsenings correspond to least incoming degeneracies. -/
theorem direction (R R' : Fin P.len → Bool) (hR : Adm P R) (hR' : Adm P R') :
    ((∃ h : Pos (coarseningR hL hO hU hP R hR).m → Pos (coarseningR hL hO hU hP R' hR').m,
        IsCoarsening h ∧ h ∘ (coarseningR hL hO hU hP R hR).map = (coarseningR hL hO hU hP R' hR').map ∧
        LInt.pull h (coarseningR hL hO hU hP R' hR').tgt = (coarseningR hL hO hU hP R hR).tgt) ↔
      ∀ j, R' j = true → R j = true) ∧
    (Factors L.zz (degR O P R') (degR O P R) ↔ ∀ j, R' j = true → R j = true) := by
  refine ⟨?_, degR_factors_iff hL hO hP R R' hR hR'⟩
  rw [coarsening_hom_iff, ret_coarseningR, ret_coarseningR]

omit hL hO hU hP in
/-- **Transport, regular positions**: the coarsening retaining `R` agrees on regular
positions with the regular map of the degeneracy `degR R`. -/
theorem transport_rPos (R : Fin P.len → Bool) (i : Fin (P.len + 1)) :
    cR R (rPos i) = rPos ((degR O P R).reg i) := cR_rPos R i

omit hL hO hU hP in
/-- **Transport, singular positions**: the coarsening retaining `R` is a retraction
of the singular map of `degR R`. -/
theorem transport_sPos (R : Fin P.len → Bool) (k : Fin (degR O P R).dom.len) :
    cR R (sPos ((degR O P R).sing k)) = sPos k := cR_sPos_hit R k

end Top

/-! ## Outputs at the top stage: sinks as retention constraints -/

section TopOut

variable [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) {O : NormOps L} (hO : O.Correct)
  (hU : O.UnitsTrivial) {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S)
include hL hO hU hT hS

/-- **The top stage of HRV's relative normalisation is relatively terminal**: as a
coarsening of the zigzag `P` of normalised slices it is terminal among those
retaining every height hit by the sink. -/
theorem top_isTerminalRel :
    IsTerminalRel (fun h => hitBy S h.val) (topCoarsening hL hO hU hT hS) := by
  rw [isTerminalRel_iff, ret_topCoarsening]
  funext h
  exact keep_eq hL hO hU hT hS h

/-- **Outputs agree at the top stage**: the source of `normZ T S` is the target of
any terminal coarsening of `P` retaining the hit heights. -/
theorem normZ_eq_terminalRel_top (q : LCoarsening (LInt.ofZigzag (O.P T S)))
    (hq : IsTerminalRel (fun h => hitBy S h.val) q) : q.tgt.toZigzag = (O.normZ T S).dom := by
  rw [← topCoarsening_tgt hL hO hU hT hS]
  exact (terminalRel_unique hq (top_isTerminalRel hL hO hU hT hS)).2.2

theorem normZ_eq_normalizeRel_top :
    (O.normZ T S).dom =
      (normalizeRel (LInt.ofZigzag (O.P T S)) (fun h => hitBy S h.val)).tgt.toZigzag :=
  (normZ_eq_terminalRel_top hL hO hU hT hS _ (isTerminalRel_of_ret _ _ (ret_ofBits _))).symm

end TopOut

/-! ## Every dimension -/

open Classical in
/-- **B3 in every dimension.**  Over a lawful level whose base normaliser is correct
with trivial units, the dimension-`(n+1)` normal form is obtained level by level:
normalise the slices in dimension `n` (giving `P`), then take N2's terminal
coarsening of `P` retaining the heights hit by the sink.  The top stage is the
dimension-1 comparison over the level `Zⁿ(L)` (`top_isTerminalRel`, `direction`). -/
theorem iter_norm_eq_normalizeRel (hL : Lawful L) {O : NormOps L} (hO : O.Correct)
    (hU : O.UnitsTrivial) (n : ℕ) {T : Zigzag (L.iter n)} (hT : T.OK) {S : List (ZMap (L.iter n))}
    (hS : ZSinkOK T S) :
    ((O.iter (n + 1)).norm T S).dom =
      (normalizeRel (LInt.ofZigzag ((O.iter n).P T S)) (fun h => hitBy S h.val)).tgt.toZigzag :=
  normZ_eq_normalizeRel_top (hL.iter n) (hO.iter hL n) (hU.iter hL n) hT hS

/-- **The direction of factorisation in every dimension**: the top-stage comparison
`direction` over the level `Zⁿ(L)`, with the iterated normaliser. -/
theorem direction_iter (hL : Lawful L) {O : NormOps L} (hO : O.Correct) (hU : O.UnitsTrivial)
    (n : ℕ) {P : Zigzag (L.iter n)} (hP : P.OK) (R R' : Fin P.len → Bool) (hR : Adm P R)
    (hR' : Adm P R') :
    (Factors (L.iter n).zz (degR (O.iter n) P R') (degR (O.iter n) P R) ↔
        ∀ j, R' j = true → R j = true) ∧
      ((∃ h : Pos (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R hR).m →
          Pos (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R' hR').m,
          IsCoarsening h ∧ h ∘ (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R hR).map =
            (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R' hR').map ∧
          LInt.pull h (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R' hR').tgt =
            (coarseningR (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R hR).tgt) ↔
        ∀ j, R' j = true → R j = true) :=
  (direction (hL.iter n) (hO.iter hL n) (hU.iter hL n) hP R R' hR hR').symm

open Classical in
/-- **Thin labels, every dimension**: `relNorm P (n+1) T S` is N2 with retention
constraints applied to the zigzag of dimension-`n` normal forms of the slices. -/
theorem relNorm_succ_eq (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    {T : Zigzag ((Level.ofPreorder P).iter n)} (hT : T.OK)
    {S : List (ZMap ((Level.ofPreorder P).iter n))} (hS : ZSinkOK T S) :
    ((relNorm P (n + 1) T S : ZMap ((Level.ofPreorder P).iter n))).dom =
      (normalizeRel (LInt.ofZigzag (((thinOps P).iter n).P T S)) (fun h => hitBy S h.val)).tgt.toZigzag :=
  iter_norm_eq_normalizeRel (Lawful.ofPartialOrder P) (thinOps_correct P) (thin_units P 0) n hT hS

/-! ## Dimension 1, identity-based degeneracies: every degeneracy, `P = T` -/

section Rigid1

variable (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f))) {T : Zigzag L} (hT : T.OK)
include hL hid hT

local notation "O₀" => NormOps.rigidBase L isId

omit hT in
theorem rigid_deg_unit : ∀ f, (O₀).Deg f → (O₀).IsUnit f := fun f hf => ⟨hf.1, (hid f hf.1).mpr hf.2⟩

/-- The deleted heights of a degeneracy into `T` are trivially labelled. -/
theorem deg_img_triv (d : ZMap L) (hd : NormOps.DegZ (O₀).Deg d) (hc : d.cod = T) (h : Fin T.len)
    (hh : ¬ Img d h.val) : (LInt.ofZigzag T).Triv h := by
  obtain ⟨N, T', D, Dr, Ds, Drc⟩ := d
  simp only at hc; subst hc
  have hun : ∀ k, D k ≠ h := fun k e => hh ⟨k, congrArg Fin.val e⟩
  have hDr : Dr = regDual D := hd.ok.reg_eq
  have hp : Dr h.castSucc = Dr h.succ := by rw [hDr]; exact regDual_unhit hd.strict.monotone h hun
  have u := hd.unhit h hun
  change (O₀).Deg (L.comp (Drc h.castSucc) (T'.fwd h)) at u
  have r1 : (O₀).Deg (Drc h.castSucc) := hd.regC _
  have r2 : (O₀).Deg (Drc h.succ) := hd.regC _
  have t1 : L.tgt (Drc h.castSucc) = T'.reg h.castSucc := hd.ok.regC_tgt _
  have t2 : L.tgt (Drc h.succ) = T'.reg h.succ := hd.ok.regC_tgt _
  have e1 : Drc h.castSucc = L.id (T'.reg h.castSucc) := by
    rw [← t1, tgt_of_isid hL r1.2]; exact r1.2
  have e2 : Drc h.succ = L.id (T'.reg h.succ) := by
    rw [← t2, tgt_of_isid hL r2.2]; exact r2.2
  have em : L.comp (Drc h.castSucc) (T'.fwd h) = L.comp (Drc h.succ) (T'.bwd h) := hd.ok.empty h hp
  rw [e1, e2, ← hT.fwd_src h, ← hT.bwd_src h, hL.id_comp _ (hT.fwd_ok h),
    hL.id_comp _ (hT.bwd_ok h)] at em
  have f1 : T'.fwd h = L.id (L.src (T'.fwd h)) := by
    have := u.2
    rw [e1, ← hT.fwd_src h, hL.id_comp _ (hT.fwd_ok h)] at this
    exact this
  have f2 : T'.bwd h = L.id (L.src (T'.bwd h)) := by rw [← em]; exact f1
  exact (triv_iff_ids hL hT h).mpr ⟨f1, f2⟩

/-- The image of a degeneracy into `T` is admissible. -/
theorem deg_adm (d : ZMap L) (hd : NormOps.DegZ (O₀).Deg d) (hc : d.cod = T) :
    Adm T (fun h => imgB d h.val) := by
  intro h hh
  change imgB d h.val = false at hh
  exact deg_img_triv hL isId hid hT d hd hc h (fun hi => by rw [(imgB_iff d _).mpr hi] at hh; cases hh)

omit hT in
/-- Degeneracies into `T` with the same image are equal. -/
theorem deg_eq_of_img (d d' : ZMap L) (hd : NormOps.DegZ (O₀).Deg d) (hd' : NormOps.DegZ (O₀).Deg d')
    (hc : d.cod = d'.cod) (e : ∀ n, Img d n ↔ Img d' n) : d = d' := by
  have hO := NormOps.rigidBase_correct hL isId hid
  have hDU := rigid_deg_unit hL isId hid
  exact deg_antisymm_eq hL.zz (hO.zz hL) ((rigidBase_units isId hid).zz hL) hd hd'
    ((deg_factors_iff hL hO hDU d d' hd hd' hc).mpr fun n => (e n).mp)
    ((deg_factors_iff hL hO hDU d' d hd' hd hc.symm).mpr fun n => (e n).mpr)

/-- Every dimension-1 degeneracy into `T` is the re-insertion map of its image. -/
theorem deg_eq_degR (d : ZMap L) (hd : NormOps.DegZ (O₀).Deg d) (hc : d.cod = T) :
    d = degR (O₀) T (fun h => imgB d h.val) := by
  apply deg_eq_of_img hL isId hid d _ hd
    (degR_deg hL (NormOps.rigidBase_correct hL isId hid) hT _
      (deg_adm hL isId hid hT d hd hc)) hc
  intro n
  constructor
  · rintro ⟨t, rfl⟩
    have hlt : (d.sing t).val < T.len := (d.sing t).isLt.trans_eq (congrArg Zigzag.len hc)
    exact (degR_img (O := O₀) _ ⟨_, hlt⟩).mpr ((imgB_iff d _).mpr ⟨t, rfl⟩)
  · rintro ⟨k, rfl⟩
    exact (imgB_iff d _).mp ((degR_img (O := O₀) (fun h => imgB d h.val) (enumR _ k)).mp ⟨k, rfl⟩)

variable [DecidableEq L.Obj] [DecidableEq L.Mor] {S : List (ZMap L)} (hS : ZSinkOK T S)
include hS

/-- **HRV's relative normal form is relatively terminal**: as a coarsening of `T` it
is terminal among those retaining every height hit by the sink. -/
theorem hrv_isTerminalRel :
    IsTerminalRel (fun h => hitBy S h.val) (hrvCoarsening hL isId hid hT hS) := by
  rw [isTerminalRel_iff, ret_hrvCoarsening]
  funext h
  exact keep_rigid hL isId hid hT hS h

/-- **Outputs agree**: the source of HRV's relative normalisation is the target of
any terminal coarsening retaining the hit heights (in particular N2's
`normalizeRel`). -/
theorem normZ_eq_terminalRel (q : LCoarsening (LInt.ofZigzag T))
    (hq : IsTerminalRel (fun h => hitBy S h.val) q) : q.tgt.toZigzag = ((O₀).normZ T S).dom := by
  rw [← hrvCoarsening_tgt hL isId hid hT hS]
  exact (terminalRel_unique hq (hrv_isTerminalRel hL isId hid hT hS)).2.2

theorem normZ_eq_normalizeRel :
    ((O₀).normZ T S).dom = (normalizeRel (LInt.ofZigzag T) (fun h => hitBy S h.val)).tgt.toZigzag :=
  (normZ_eq_terminalRel hL isId hid hT hS _
    (isTerminalRel_of_ret _ _ (ret_ofBits _))).symm

/-- … and the two maps are Wraith dual: on positions the terminal coarsening is the
regular map `regDual σ` of `normZ T S` (`normZ_eq`) and a retraction of its singular
map `σ`. -/
theorem normZ_transport :
    (∀ i, (hrvCoarsening hL isId hid hT hS).map (rPos i) = rPos (regDual ((O₀).σ T S) i)) ∧
    ∀ k, (hrvCoarsening hL isId hid hT hS).map (sPos ((O₀).σ T S k)) = sPos k :=
  ⟨fun i => cR_rPos _ i, fun k => cR_sPos_hit _ k⟩

end Rigid1

/-- **Outputs for thin labels**: in dimension 1, `relNorm` is N2 with retention
constraints. -/
theorem relNorm_one_eq (P : Type) [PartialOrder P] [DecidableEq P] {T : Zigzag (Level.ofPreorder P)}
    (hT : T.OK) {S : List (ZMap (Level.ofPreorder P))} (hS : ZSinkOK T S) :
    ((relNorm P 1 T S : ZMap (Level.ofPreorder P))).dom =
      (normalizeRel (LInt.ofZigzag T) (fun h => hitBy S h.val)).tgt.toZigzag :=
  normZ_eq_normalizeRel (Lawful.ofPartialOrder P) _ (thin_isId_iff P) hT hS

end Diagram.Theory.Normalize.Relative
