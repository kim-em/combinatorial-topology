module

public import Diagram.Theory.Normalize.Relative.Correct

/-!
# Normalisation preserves globularity

HRV §Globularity (`2205.08952/arxiv.tex:1588–1676`).  In `Zⁿ(C)`:

* a map is *globular* if `n = 0`, or its regular slices are isomorphisms (here,
  for identity-based degeneracies, identities) and its singular slices are globular;
* an object is *globular* if `n = 0`, or it is a zigzag of globular objects and
  globular maps;
* a map is *regularly normalising* if `n = 0`, or its regular slices are
  normalising (absolute normalisations of their targets) and its singular slices
  are regularly normalising.

`GlobInv O G` is the invariant of HRV Lemma `normalisation-invariant` for one
level, together with the closure property "regularly normalising ≫ globular is
regularly normalising" used in its proof.  `GlobInv.zz` lifts it along the zigzag
construction; `GlobInv.iter` gives it in every dimension, and `relNorm_globular` /
`absNorm_globular` are HRV Lemma `normalisation-invariant` and Proposition
`normalisation-globular` for thin labels.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

/-- Globularity predicates on one level. -/
structure GlobPreds (L : Level) where
  GObj : L.Obj → Prop
  GMor : L.Mor → Prop
  RN : L.Mor → Prop

variable {L : Level}

/-- Dimension 0: everything is globular and regularly normalising. -/
def GlobPreds.base (L : Level) : GlobPreds L := ⟨fun _ => True, fun _ => True, fun _ => True⟩

/-- The predicates one dimension up. -/
def GlobPreds.zz (G : GlobPreds L) (O : NormOps L) : GlobPreds L.zz where
  GObj := fun (X : Zigzag L) => (∀ i, G.GObj (X.reg i)) ∧
    ∀ j, G.GObj (X.sing j) ∧ G.GMor (X.fwd j) ∧ G.GMor (X.bwd j)
  GMor := fun (f : ZMap L) => (∀ i, f.regC i = L.id (L.src (f.regC i))) ∧ ∀ j, G.GMor (f.singC j)
  RN := fun (f : ZMap L) => (∀ i, f.regC i = O.norm (f.cod.reg i) []) ∧ ∀ j, G.RN (f.singC j)

/-- The predicates in every dimension. -/
def GlobPreds.iter (G : GlobPreds L) (O : NormOps L) : (n : ℕ) → GlobPreds (L.iter n)
  | 0 => G
  | n + 1 => (G.iter O n).zz (O.iter n)

/-- HRV Lemma `normalisation-invariant` at one level, plus closure of regularly
normalising maps under post-composition with globular maps. -/
structure GlobInv (O : NormOps L) (G : GlobPreds L) : Prop where
  inv : ∀ T S, L.ObjOK T → SinkOK L T S → G.GObj T → (∀ f ∈ S, G.RN f) →
    G.GObj (L.src (O.norm T S)) ∧ (∀ f ∈ S, G.GMor (O.fac (O.norm T S) f)) ∧ G.RN (O.norm T S)
  rn_comp : ∀ r g, L.MorOK r → L.MorOK g → L.tgt r = L.src g → G.RN r → G.GMor g →
    G.RN (L.comp r g)

theorem GlobInv.base (O : NormOps L) : GlobInv O (GlobPreds.base L) where
  inv _ _ _ _ _ _ := ⟨trivial, fun _ _ => trivial, trivial⟩
  rn_comp _ _ _ _ _ _ _ := trivial

set_option linter.unusedSectionVars false

section Lift

variable {O : NormOps L} {G : GlobPreds L} (hL : Lawful L) (hO : O.Correct) (hU : O.UnitsTrivial)
  (hG : GlobInv O G)
include hL hO hU hG

omit hG in
/-- A sink all of whose maps are the absolute normalisation has that as its
relative normalisation. -/
theorem norm_of_all_eq {T : L.Obj} {S : List L.Mor} (hT : L.ObjOK T) (hS : SinkOK L T S)
    (h : ∀ x ∈ S, x = O.norm T []) : O.norm T S = O.norm T [] := by
  cases S with
  | nil => rfl
  | cons x xs =>
    have hn : SinkOK L T [] := fun _ hf => by cases hf
    have hd := hO.norm_deg T [] hT hn
    apply norm_eq_self_eq hL hO hU hT hS hd (hO.norm_tgt T [] hT hn)
    · rw [← h x List.mem_cons_self]; exact List.mem_cons_self
    · intro f hf; rw [h f hf]; exact factors_self hL (hO.deg_ok _ hd)

theorem zz_rn_comp (r g : ZMap L) (hr : r.OK) (hg : g.OK) (h : r.cod = g.dom)
    (hrn : (G.zz O).RN r) (hgm : (G.zz O).GMor g) : (G.zz O).RN (ZMap.comp r g) := by
  obtain ⟨A, Y, s, rr, sc, rc⟩ := r
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at h; subst h
  obtain ⟨hr1, hr2⟩ := hrn
  obtain ⟨hg1, hg2⟩ := hgm
  rw [ZMap.comp_mk]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · change L.comp (rc (r' i)) (rc' i) = O.norm (Z.reg i) []
    have e1 : rc (r' i) = O.norm (Y.reg (r' i)) [] := hr1 (r' i)
    have e2 : rc' i = L.id (L.src (rc' i)) := hg1 i
    have hs : L.src (rc' i) = Y.reg (r' i) := hg.regC_src i
    have ht : L.tgt (rc' i) = Z.reg i := hg.regC_tgt i
    have hZ : Z.reg i = Y.reg (r' i) := by rw [← ht, e2, hL.tgt_id, hs]
    have hY : L.ObjOK (Y.reg (r' i)) := hr.cod_ok.reg_ok _
    have hn : SinkOK L (Y.reg (r' i)) [] := fun _ hf => by cases hf
    have htn := hO.norm_tgt _ [] hY hn
    rw [e2, hs, e1, hZ]
    calc L.comp (O.norm (Y.reg (r' i)) []) (L.id (Y.reg (r' i)))
        = L.comp (O.norm (Y.reg (r' i)) []) (L.id (L.tgt (O.norm (Y.reg (r' i)) []))) := by rw [htn]
      _ = _ := hL.comp_id _ (hO.deg_ok _ (hO.norm_deg _ _ hY hn))
  · exact hG.rn_comp _ _ (hr.singC_ok j) (hg.singC_ok _)
      (by rw [hr.singC_tgt, hg.singC_src]) (hr2 j) (hg2 _)

section Construction

variable {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S)
  (hTG : (G.zz O).GObj T) (hSR : ∀ f ∈ S, (G.zz O).RN f)
include hT hS hTG hSR

omit hG hTG hSR in
/-- With trivial units, the re-insertion composites are identities. -/
theorem chain_triv (i : Fin (T.len + 1)) :
    chain (O.P T S) (O.σ T S) O.inv i = L.id (L.src (O.dR T S i)) := by
  have cs := chain_spec hL hO (P_ok hL hO hT hS) σ_strictMono (ins_hid hL hO hT hS) i
  have e := hU _ cs.1
  have t : L.src (chain (O.P T S) (O.σ T S) O.inv i) = L.src (O.dR T S i) := by
    have t := congrArg L.tgt e
    rw [hL.tgt_id, cs.2.2] at t
    exact t.symm
  rw [e, t]

omit hG hTG hSR in
theorem rfwd_triv (k : Fin (O.kept T S).length) :
    ((O.P T S).restrict (O.σ T S) O.inv).fwd k = (O.P T S).fwd (O.σ T S k) := by
  change L.comp (chain (O.P T S) (O.σ T S) O.inv (O.σ T S k).castSucc) _ = _
  have hP := P_ok hL hO hT hS
  rw [chain_triv hL hO hU hT hS, ← pfwd_src hL hO hT hS, hL.id_comp _ (hP.fwd_ok _)]

omit hG hTG in
theorem dR_eq (i : Fin (T.len + 1)) : O.dR T S i = O.norm (T.reg i) [] := by
  unfold NormOps.dR
  apply norm_of_all_eq hL hO hU (hT.reg_ok i) (regSink_ok hL hO hT hS i)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have h1 := (hSR f hf).1
  obtain ⟨fo, fc⟩ := hS f hf
  obtain ⟨A, C, s, r, sc, rc⟩ := f
  change C = T at fc
  subst fc
  rw [ZMap.regCN_val (ZMap.mk A C s r sc rc) i]
  exact h1 i

theorem dR_inv (i : Fin (T.len + 1)) :
    G.GObj (L.src (O.dR T S i)) ∧ G.RN (O.dR T S i) := by
  rw [dR_eq hL hO hU hT hS hSR i]
  have := hG.inv (T.reg i) [] (hT.reg_ok i) (fun _ hf => by cases hf) (hTG.1 i) (fun _ hf => by cases hf)
  exact ⟨this.1, this.2.2⟩

theorem sSink_rn (h : Fin T.len) : ∀ x ∈ O.sSink T S h, G.RN x := by
  intro x hx
  simp only [NormOps.sSink, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact hG.rn_comp _ _ (dR_ok hL hO hT hS _) (hT.fwd_ok h)
      (by rw [dR_tgt hL hO hT hS, hT.fwd_src]) (dR_inv hL hO hU hG hT hS hTG hSR _).2 (hTG.2 h).2.1
  · exact hG.rn_comp _ _ (dR_ok hL hO hT hS _) (hT.bwd_ok h)
      (by rw [dR_tgt hL hO hT hS, hT.bwd_src]) (dR_inv hL hO hU hG hT hS hTG hSR _).2 (hTG.2 h).2.2
  · obtain ⟨f, hf, t, -, rfl⟩ := mem_singSink.mp hx
    exact (hSR f hf).2 t

theorem dS_inv (h : Fin T.len) :
    G.GObj (L.src (O.dS T S h)) ∧ (∀ x ∈ O.sSink T S h, G.GMor (O.fac (O.dS T S h) x)) ∧
      G.RN (O.dS T S h) :=
  hG.inv _ _ (hT.sing_ok h) (sSink_ok hL hO hT hS h) (hTG.2 h).1 (sSink_rn hL hO hU hG hT hS hTG hSR h)

/-- **HRV Lemma `normalisation-invariant`** at `L.zz`. -/
theorem normZ_glob :
    (G.zz O).GObj (O.normZ T S).dom ∧ (∀ f ∈ S, (G.zz O).GMor (O.facZ (O.normZ T S) f)) ∧
      (G.zz O).RN (O.normZ T S) := by
  have hR := dR_inv hL hO hU hG hT hS hTG hSR
  have hD := dS_inv hL hO hU hG hT hS hTG hSR
  have hσ : StrictMono (O.σ T S) := σ_strictMono
  refine ⟨?_, ?_, ?_⟩
  · rw [normZ_eq]
    refine ⟨fun p => (hR _).1, fun k => ⟨(hD _).1, ?_,
      (hD _).2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
    rw [rfwd_triv hL hO hU hT hS]
    exact (hD _).2.1 _ List.mem_cons_self
  · intro f hf
    have hZ := hO.zz hL
    obtain ⟨go, gc, ge⟩ := fac_spec hL.zz hZ (normZ_deg hL hO hT hS) (normZ_factors hL hO hT hS f hf)
    have hRN := hSR f hf
    change ZMap.OK (O.facZ (O.normZ T S) f) at go
    change (O.facZ (O.normZ T S) f).cod = (O.normZ T S).dom at gc
    change ZMap.comp (O.facZ (O.normZ T S) f) (O.normZ T S) = f at ge
    generalize O.facZ (O.normZ T S) f = g at go gc ge ⊢
    rw [normZ_eq] at gc ge
    obtain ⟨A, N0, s, r, sc, rc⟩ := g
    change N0 = _ at gc
    subst gc
    rw [ZMap.comp_mk] at ge
    subst ge
    refine ⟨fun p => ?_, fun t => ?_⟩
    · have e := hRN.1 (rep (O.σ T S) p)
      change L.comp (rc (regDual (O.σ T S) (rep (O.σ T S) p)))
        (L.comp (chain (O.P T S) (O.σ T S) O.inv _) (O.dR T S _)) = O.norm (T.reg _) [] at e
      rw [regDual_rep hσ p, chain_triv hL hO hU hT hS, hL.id_comp _ (dR_ok hL hO hT hS _),
        dR_eq hL hO hU hT hS hSR] at e
      change rc p = L.id (L.src (rc p))
      have hn : SinkOK L (T.reg (rep (O.σ T S) p)) [] := fun _ hf => by cases hf
      have hd := hO.norm_deg _ _ (hT.reg_ok _) hn
      have ht : L.tgt (rc p) = L.src (O.norm (T.reg (rep (O.σ T S) p)) []) := by
        rw [go.regC_tgt p, ← dR_eq hL hO hU hT hS hSR]
      have m := hO.deg_mono _ _ _ (go.regC_ok p) (hL.id_ok _ (hL.src_ok _ (hO.deg_ok _ hd))) hd ht
        (hL.tgt_id _) (e.trans (hL.id_comp _ (hO.deg_ok _ hd)).symm)
      have m' : rc p = L.id (L.src (O.norm (T.reg (rep (O.σ T S) p)) [])) := m
      rw [m', hL.src_id]
    · change G.GMor (sc t)
      have hx : L.comp (sc t) (L.comp (L.id (L.src (O.dS T S (O.σ T S (s t)))))
          (O.dS T S (O.σ T S (s t)))) ∈ O.sSink T S (O.σ T S (s t)) := by
        simp only [NormOps.sSink, List.mem_cons]
        exact Or.inr (Or.inr (mem_singSink.mpr ⟨_, hf, t, rfl, rfl⟩))
      have := (hD _).2.1 _ hx
      rw [hL.id_comp _ (dS_ok hL hO hT hS _),
        hO.fac_comp _ _ (go.singC_ok t) (dS_deg hL hO hT hS _) (go.singC_tgt t)] at this
      exact this
  · rw [normZ_eq]
    refine ⟨fun i => ?_, fun k => ?_⟩
    · change L.comp (chain (O.P T S) (O.σ T S) O.inv i) (O.dR T S i) = O.norm (T.reg i) []
      rw [chain_triv hL hO hU hT hS, hL.id_comp _ (dR_ok hL hO hT hS i), dR_eq hL hO hU hT hS hSR i]
    · change G.RN (L.comp (L.id (L.src (O.dS T S _))) (O.dS T S _))
      rw [hL.id_comp _ (dS_ok hL hO hT hS _)]
      exact (hD _).2.2

end Construction

/-- The invariant lifts along the zigzag construction. -/
theorem GlobInv.zz : GlobInv O.zz (G.zz O) where
  inv _ _ hT hS hTG hSR := normZ_glob hL hO hU hG hT hS hTG hSR
  rn_comp r g hr hg h hrn hgm := zz_rn_comp hL hO hU hG r g hr hg h hrn hgm

end Lift

/-- The invariant in every dimension. -/
theorem GlobInv.iter {O : NormOps L} {G : GlobPreds L} (hL : Lawful L) (hO : O.Correct)
    (hU : O.UnitsTrivial) (hG : GlobInv O G) : ∀ n, GlobInv (O.iter n) (G.iter O n)
  | 0 => hG
  | n + 1 => (GlobInv.iter hL hO hU hG n).zz (hL.iter n) (hO.iter hL n) (hU.iter hL n)

/-- The first clause of `GlobPreds.zz`'s globular maps is the library's
`ZMap.Globular` (identity regular slices). -/
theorem regC_id_iff_globular (hL : Lawful L) {f : ZMap L} (hf : f.OK) :
    (∀ i, f.regC i = L.id (L.src (f.regC i))) ↔ f.Globular := by
  constructor
  · intro h i
    have e := h i
    rw [hf.regC_src] at e
    refine ⟨?_, e⟩
    rw [← hf.regC_tgt i, e, hL.tgt_id]
  · intro h i
    rw [hf.regC_src, (h i).2]

/-! ## Thin labels -/

section Thin

variable (P : Type) [PartialOrder P] [DecidableEq P]

/-- HRV's globularity predicates on `Zⁿ(P)`. -/
def thinGlob (n : ℕ) : GlobPreds ((Level.ofPreorder P).iter n) :=
  (GlobPreds.base _).iter (thinOps P) n

theorem thinGlob_inv (n : ℕ) : GlobInv ((thinOps P).iter n) (thinGlob P n) :=
  GlobInv.iter (Lawful.ofPartialOrder P) (thinOps_correct P) (thin_units P 0) (GlobInv.base _) n

variable {P} {n : ℕ} {T : NDiagram (Level.ofPreorder P) n} {S : List ((Level.ofPreorder P).iter n).Mor}

/-- **HRV Lemma `normalisation-invariant`**: relative normalisation of a globular
diagram for a sink of regularly normalising maps has globular source, globular
factorisations, and is itself regularly normalising. -/
theorem relNorm_globular (hT : ((Level.ofPreorder P).iter n).ObjOK T) (hS : SinkOK _ T S)
    (hTG : (thinGlob P n).GObj T) (hSR : ∀ f ∈ S, (thinGlob P n).RN f) :
    (thinGlob P n).GObj (((Level.ofPreorder P).iter n).src (relNorm P n T S)) ∧
      (∀ f ∈ S, (thinGlob P n).GMor (relFac P n (relNorm P n T S) f)) ∧
      (thinGlob P n).RN (relNorm P n T S) :=
  (thinGlob_inv P n).inv T S hT hS hTG hSR

/-- **HRV Proposition `normalisation-globular`**: the normal form of a globular
diagram is globular (and its normalising degeneracy is regularly normalising). -/
theorem absNorm_globular (hT : ((Level.ofPreorder P).iter n).ObjOK T)
    (hTG : (thinGlob P n).GObj T) :
    (thinGlob P n).GObj (((Level.ofPreorder P).iter n).src (absNorm P n T)) ∧
      (thinGlob P n).RN (absNorm P n T) := by
  have := relNorm_globular (S := []) hT (fun _ hf => by cases hf) hTG (fun _ hf => by cases hf)
  exact ⟨this.1, this.2.2⟩

end Thin

end Diagram.Theory.Normalize.Relative
