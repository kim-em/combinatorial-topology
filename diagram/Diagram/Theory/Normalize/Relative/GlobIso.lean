module

public import Diagram.Theory.Normalize.Relative.Glob
public import Diagram.Theory.Normalize.Relative.IsoNormal

/-!
# Normalisation preserves globularity, with isomorphisms as units

HRV §Globularity (`2205.08952/arxiv.tex:1588–1676`) in HRV's own setting, where
units are isomorphisms rather than identities.  `Glob.lean` proves the same results
under `UnitsTrivial`; here no hypothesis on units is made.  In `Zⁿ(C)`:

* a map is *globular* if `n = 0`, or its regular slices are units (isomorphisms, for
  `isoOps`) and its singular slices are globular;
* an object is *globular* if `n = 0`, or it is a zigzag of globular objects and
  globular maps;
* a map is *regularly normalising* if `n = 0`, or its regular slices are absolute
  normalisations of their targets — determined only up to a unit, so
  `NormOps.NormUpTo`: a unit followed by the computed `O.norm T []` — and its
  singular slices are regularly normalising.

`GlobInvU O G` is HRV Lemma `normalisation-invariant` at one level together with
three closure properties used in its proof: regularly normalising maps are closed
under post-composition with globular maps and under pre-composition with units, and
globular maps under pre-composition with units.  The new ingredient one dimension up
is `normUpTo_comp_unit`: an absolute normal form moves along an isomorphism
(`norm_comp_deg` with an empty sink and a unit as the degeneracy).

`GlobInvU.zz` lifts the invariant along the zigzag construction and `GlobInvU.iter`
gives it in every dimension for any correct operations.  For HRV's iso-normal form
`isoOps`, `isoNorm_globular` / `isoAbsNorm_globular` are HRV Lemma
`normalisation-invariant` and Proposition `normalisation-globular`;
`isoGlob_gmor_iff` and `isoGlob_rn_iff` unfold the predicates to isomorphisms.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

/-- `r` is the absolute normalisation of `T` up to a unit: `r = w ≫ O.norm T []`
for a unit `w`. -/
def NormOps.NormUpTo (O : NormOps L) (r : L.Mor) (T : L.Obj) : Prop :=
  ∃ w, O.IsUnit w ∧ L.tgt w = L.src (O.norm T []) ∧ L.comp w (O.norm T []) = r

/-- The predicates one dimension up, with units for regular slices. -/
def GlobPreds.zzU (G : GlobPreds L) (O : NormOps L) : GlobPreds L.zz where
  GObj := fun (X : Zigzag L) => (∀ i, G.GObj (X.reg i)) ∧
    ∀ j, G.GObj (X.sing j) ∧ G.GMor (X.fwd j) ∧ G.GMor (X.bwd j)
  GMor := fun (f : ZMap L) => (∀ i, O.IsUnit (f.regC i)) ∧ ∀ j, G.GMor (f.singC j)
  RN := fun (f : ZMap L) => (∀ i, O.NormUpTo (f.regC i) (f.cod.reg i)) ∧ ∀ j, G.RN (f.singC j)

/-- The predicates in every dimension. -/
def GlobPreds.iterU (G : GlobPreds L) (O : NormOps L) : (n : ℕ) → GlobPreds (L.iter n)
  | 0 => G
  | n + 1 => (G.iterU O n).zzU (O.iter n)

/-- HRV Lemma `normalisation-invariant` at one level, plus the closure properties
used to lift it. -/
structure GlobInvU (O : NormOps L) (G : GlobPreds L) : Prop extends GlobInv O G where
  rn_unit : ∀ u r, O.IsUnit u → L.MorOK r → L.tgt u = L.src r → G.RN r → G.RN (L.comp u r)
  gmor_unit_comp : ∀ u g, O.IsUnit u → L.MorOK g → L.tgt u = L.src g → G.GMor g →
    G.GMor (L.comp u g)

theorem GlobInvU.base (O : NormOps L) : GlobInvU O (GlobPreds.base L) where
  toGlobInv := GlobInv.base O
  rn_unit _ _ _ _ _ _ := trivial
  gmor_unit_comp _ _ _ _ _ _ := trivial

set_option linter.unusedSectionVars false

section Lift

variable {O : NormOps L} {G : GlobPreds L} (hL : Lawful L) (hO : O.Correct) (hG : GlobInvU O G)
include hL hO hG

omit hG in
theorem normUpTo_norm {T : L.Obj} (hT : L.ObjOK T) : O.NormUpTo (O.norm T []) T := by
  have oν := hO.deg_ok _ (hO.norm_deg T [] hT (fun _ hf => by cases hf))
  exact ⟨_, unit_id hL hO (hL.src_ok _ oν), hL.tgt_id _, hL.id_comp _ oν⟩

omit hG in
theorem normUpTo_unit_comp {u r : L.Mor} {T : L.Obj} (hu : O.IsUnit u) (hut : L.tgt u = L.src r)
    (hT : L.ObjOK T) (hr : O.NormUpTo r T) : O.NormUpTo (L.comp u r) T := by
  obtain ⟨w, hw, hwt, rfl⟩ := hr
  have oν := hO.deg_ok _ (hO.norm_deg T [] hT (fun _ hf => by cases hf))
  have e : L.tgt u = L.src w := by rw [hut, hL.src_comp _ _ hwt]
  refine ⟨L.comp u w, unit_comp hL hO hu hw e, by rw [hL.tgt_comp _ _ e, hwt], ?_⟩
  exact hL.assoc _ _ _ hu.1 hw.1 oν e hwt

omit hG in
/-- **An absolute normal form moves along an isomorphism**: if `r` normalises `T` up
to a unit and `u : T → T'` is a unit, then `r ≫ u` normalises `T'` up to a unit. -/
theorem normUpTo_comp_unit {r u : L.Mor} {T : L.Obj} (hT : L.ObjOK T) (hr : O.NormUpTo r T)
    (hu : O.IsUnit u) (hut : L.src u = T) : O.NormUpTo (L.comp r u) (L.tgt u) := by
  obtain ⟨w, hw, hwt, rfl⟩ := hr
  have hn : SinkOK L T [] := fun _ hf => by cases hf
  have oν := hO.deg_ok _ (hO.norm_deg T [] hT hn)
  have tν := hO.norm_tgt T [] hT hn
  obtain ⟨w2, hw2, hw2t, hw2e⟩ :=
    norm_comp_deg hL hO (unit_deg hL hO hu) (S₀ := []) (fun _ hf => by cases hf)
  rw [hut] at hw2t hw2e
  simp only [List.map_nil] at hw2e
  have e1 : L.tgt (O.norm T []) = L.src u := by rw [tν, hut]
  have sX : L.src (L.comp (O.norm T []) u) = L.src (O.norm T []) := hL.src_comp _ _ e1
  have oX : L.MorOK (L.comp (O.norm T []) u) := hL.comp_ok _ _ oν hu.1 e1
  rw [sX] at hw2t
  obtain ⟨-, -, p⟩ := unit_pair hL hO hw2
  have t2 : L.tgt w2 = L.src (L.comp (O.norm T []) u) := by rw [hw2t, sX]
  have twi : L.tgt w = L.src (O.inv w2) := by rw [hwt, ← hw2t, p.tf]
  have ti : L.tgt (O.inv w2) = L.src (L.comp w2 (L.comp (O.norm T []) u)) := by
    rw [p.tg, hL.src_comp _ _ t2]
  refine ⟨L.comp w (O.inv w2), unit_comp hL hO hw (unit_inv_unit hL hO hw2) twi, ?_, ?_⟩
  · rw [hL.tgt_comp _ _ twi, ti, hw2e]
  · rw [← hw2e, hL.assoc _ _ _ hw.1 p.okg (hL.comp_ok _ _ hw2.1 oX t2) twi ti,
      ← hL.assoc _ _ _ p.okg hw2.1 oX p.tg t2, p.gf,
      show L.src (O.inv w2) = L.src (L.comp (O.norm T []) u) by rw [← p.tf, t2],
      hL.id_comp _ oX, ← hL.assoc _ _ _ hw.1 oν hu.1 hwt e1]

omit hL hO hG in
theorem zz_unit_comps {u : ZMap L} (hu : O.zz.IsUnit u) :
    (∀ j, O.IsUnit (u.singC j)) ∧ ∀ i, O.IsUnit (u.regC i) := by
  obtain ⟨hf, h⟩ := hu
  have hf : u.OK := hf
  change O.isUnitZ u = true at h
  simp only [NormOps.isUnitZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -⟩, hsc⟩, hrc⟩ := h
  exact ⟨fun j => ⟨hf.singC_ok j, hsc j⟩, fun i => ⟨hf.regC_ok i, hrc i⟩⟩

theorem zzU_rn_comp (r g : ZMap L) (hr : r.OK) (hg : g.OK) (h : r.cod = g.dom)
    (hrn : (G.zzU O).RN r) (hgm : (G.zzU O).GMor g) : (G.zzU O).RN (ZMap.comp r g) := by
  obtain ⟨A, Y, s, rr, sc, rc⟩ := r
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at h; subst h
  obtain ⟨hr1, hr2⟩ := hrn
  obtain ⟨hg1, hg2⟩ := hgm
  rw [ZMap.comp_mk]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · change O.NormUpTo (L.comp (rc (r' i)) (rc' i)) (Z.reg i)
    have h1 : O.NormUpTo (rc (r' i)) (Y.reg (r' i)) := hr1 (r' i)
    have h2 : O.IsUnit (rc' i) := hg1 i
    have := normUpTo_comp_unit hL hO (hr.cod_ok.reg_ok _) h1 h2 (hg.regC_src i)
    have ht : L.tgt (rc' i) = Z.reg i := hg.regC_tgt i
    rwa [ht] at this
  · exact hG.rn_comp _ _ (hr.singC_ok j) (hg.singC_ok _)
      (by rw [hr.singC_tgt, hg.singC_src]) (hr2 j) (hg2 _)

theorem zzU_rn_unit (u r : ZMap L) (hu : O.zz.IsUnit u) (hr : r.OK) (h : u.cod = r.dom)
    (hrn : (G.zzU O).RN r) : (G.zzU O).RN (ZMap.comp u r) := by
  obtain ⟨hsc, hrc⟩ := zz_unit_comps hu
  have ho : u.OK := hu.1
  obtain ⟨A, Y, s, rr, sc, rc⟩ := u
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := r
  simp only at h; subst h
  obtain ⟨hr1, hr2⟩ := hrn
  rw [ZMap.comp_mk]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · change O.NormUpTo (L.comp (rc (r' i)) (rc' i)) (Z.reg i)
    have t : L.tgt (rc (r' i)) = L.src (rc' i) := (ho.regC_tgt (r' i)).trans (hr.regC_src i).symm
    exact normUpTo_unit_comp hL hO (hrc (r' i)) t (hr.cod_ok.reg_ok i) (hr1 i)
  · have t : L.tgt (sc j) = L.src (sc' (s j)) := (ho.singC_tgt j).trans (hr.singC_src _).symm
    exact hG.rn_unit _ _ (hsc j) (hr.singC_ok _) t (hr2 _)

theorem zzU_gmor_unit_comp (u g : ZMap L) (hu : O.zz.IsUnit u) (hg : g.OK) (h : u.cod = g.dom)
    (hgm : (G.zzU O).GMor g) : (G.zzU O).GMor (ZMap.comp u g) := by
  obtain ⟨hsc, hrc⟩ := zz_unit_comps hu
  have ho : u.OK := hu.1
  obtain ⟨A, Y, s, rr, sc, rc⟩ := u
  obtain ⟨Y', Z, s', r', sc', rc'⟩ := g
  simp only at h; subst h
  obtain ⟨hg1, hg2⟩ := hgm
  rw [ZMap.comp_mk]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have t : L.tgt (rc (r' i)) = L.src (rc' i) := (ho.regC_tgt (r' i)).trans (hg.regC_src i).symm
    exact unit_comp hL hO (hrc (r' i)) (hg1 i) t
  · have t : L.tgt (sc j) = L.src (sc' (s j)) := (ho.singC_tgt j).trans (hg.singC_src _).symm
    exact hG.gmor_unit_comp _ _ (hsc j) (hg.singC_ok _) t (hg2 _)

section Construction

variable {T : Zigzag L} (hT : T.OK) {S : List (ZMap L)} (hS : ZSinkOK T S)
  (hTG : (G.zzU O).GObj T) (hSR : ∀ f ∈ S, (G.zzU O).RN f)
include hT hS hTG hSR

omit hG hTG in
theorem regSink_upTo (i : Fin (T.len + 1)) : ∀ x ∈ regSink S i.val, O.NormUpTo x (T.reg i) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have h1 := (hSR f hf).1
  obtain ⟨fo, fc⟩ := hS f hf
  obtain ⟨A, C, s, r, sc, rc⟩ := f
  change C = T at fc
  subst fc
  rw [ZMap.regCN_val (ZMap.mk A C s r sc rc) i]
  exact h1 i

omit hG hTG in
/-- The regular slices `dR` normalise `T.reg i` up to a unit. -/
theorem dR_upTo (i : Fin (T.len + 1)) : O.NormUpTo (O.dR T S i) (T.reg i) := by
  by_cases hne : S = []
  · subst hne
    exact normUpTo_norm hL hO (hT.reg_ok i)
  · have hn : SinkOK L (T.reg i) [] := fun _ hf => by cases hf
    have hne' : regSink S i.val ≠ [] := by
      unfold regSink; rwa [Ne, List.map_eq_nil_iff]
    exact norm_of_units hL hO (hT.reg_ok i) (regSink_ok hL hO hT hS i) (hO.norm_deg _ _ (hT.reg_ok i) hn)
      (hO.norm_tgt _ _ (hT.reg_ok i) hn) hne' (regSink_upTo hL hO hT hS hSR i)

theorem dR_invU (i : Fin (T.len + 1)) :
    G.GObj (L.src (O.dR T S i)) ∧ G.RN (O.dR T S i) := by
  have hn : SinkOK L (T.reg i) [] := fun _ hf => by cases hf
  have h0 := hG.inv (T.reg i) [] (hT.reg_ok i) hn (hTG.1 i) (fun _ hf => by cases hf)
  have oν := hO.deg_ok _ (hO.norm_deg _ _ (hT.reg_ok i) hn)
  have := hG.inv (T.reg i) (regSink S i.val) (hT.reg_ok i) (regSink_ok hL hO hT hS i) (hTG.1 i) (by
    intro x hx
    obtain ⟨w, hw, hwt, rfl⟩ := regSink_upTo hL hO hT hS hSR i x hx
    exact hG.rn_unit _ _ hw oν hwt h0.2.2)
  exact ⟨this.1, this.2.2⟩

theorem sSink_rnU (h : Fin T.len) : ∀ x ∈ O.sSink T S h, G.RN x := by
  intro x hx
  simp only [NormOps.sSink, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · exact hG.rn_comp _ _ (dR_ok hL hO hT hS _) (hT.fwd_ok h)
      (by rw [dR_tgt hL hO hT hS, hT.fwd_src]) (dR_invU hL hO hG hT hS hTG hSR _).2 (hTG.2 h).2.1
  · exact hG.rn_comp _ _ (dR_ok hL hO hT hS _) (hT.bwd_ok h)
      (by rw [dR_tgt hL hO hT hS, hT.bwd_src]) (dR_invU hL hO hG hT hS hTG hSR _).2 (hTG.2 h).2.2
  · obtain ⟨f, hf, t, -, rfl⟩ := mem_singSink.mp hx
    exact (hSR f hf).2 t

theorem dS_invU (h : Fin T.len) :
    G.GObj (L.src (O.dS T S h)) ∧ (∀ x ∈ O.sSink T S h, G.GMor (O.fac (O.dS T S h) x)) ∧
      G.RN (O.dS T S h) :=
  hG.inv _ _ (hT.sing_ok h) (sSink_ok hL hO hT hS h) (hTG.2 h).1 (sSink_rnU hL hO hG hT hS hTG hSR h)

/-- **HRV Lemma `normalisation-invariant`** at `L.zz`, units being isomorphisms. -/
theorem normZ_globU :
    (G.zzU O).GObj (O.normZ T S).dom ∧ (∀ f ∈ S, (G.zzU O).GMor (O.facZ (O.normZ T S) f)) ∧
      (G.zzU O).RN (O.normZ T S) := by
  have hR := dR_invU hL hO hG hT hS hTG hSR
  have hD := dS_invU hL hO hG hT hS hTG hSR
  have hσ : StrictMono (O.σ T S) := σ_strictMono
  have hP := P_ok hL hO hT hS
  have cs := chain_spec hL hO hP hσ (ins_hid hL hO hT hS)
  refine ⟨?_, ?_, ?_⟩
  · rw [normZ_eq]
    refine ⟨fun p => (hR _).1, fun k => ⟨(hD _).1, ?_,
      (hD _).2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
    have c := cs (O.σ T S k).castSucc
    exact hG.gmor_unit_comp _ _ c.1 (hP.fwd_ok _) (by rw [c.2.2, hP.fwd_src])
      ((hD _).2.1 _ List.mem_cons_self)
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
      change ∃ w₁, O.IsUnit w₁ ∧ L.tgt w₁ = L.src (O.norm (T.reg (rep (O.σ T S) p)) []) ∧
        L.comp w₁ (O.norm (T.reg (rep (O.σ T S) p)) []) =
          L.comp (rc (regDual (O.σ T S) (rep (O.σ T S) p)))
            (L.comp (chain (O.P T S) (O.σ T S) O.inv (rep (O.σ T S) p)) (O.dR T S (rep (O.σ T S) p))) at e
      obtain ⟨w₁, hw₁, hw₁t, hw₁e⟩ := e
      rw [regDual_rep hσ p] at hw₁e
      obtain ⟨w, hw, hwt, hwe⟩ := dR_upTo hL hO hT hS hSR (rep (O.σ T S) p)
      rw [← hwe] at hw₁e
      change O.IsUnit (rc p)
      have hn : SinkOK L (T.reg (rep (O.σ T S) p)) [] := fun _ hf => by cases hf
      have dν := hO.norm_deg _ _ (hT.reg_ok (rep (O.σ T S) p)) hn
      have c := cs (rep (O.σ T S) p)
      have tcw : L.tgt (chain (O.P T S) (O.σ T S) O.inv (rep (O.σ T S) p)) = L.src w := by
        rw [c.2.2]
        change L.src (O.dR T S _) = _
        rw [← hwe, hL.src_comp _ _ hwt]
      have hxt : L.tgt (rc p) = L.src (L.comp (chain (O.P T S) (O.σ T S) O.inv (rep (O.σ T S) p)) w) := by
        rw [hL.src_comp _ _ tcw, c.2.1, regDual_rep hσ p]
        exact go.regC_tgt p
      apply unit_of_comp_units hL hO (go.regC_ok p) (unit_comp hL hO c.1 hw tcw) hw₁ dν
        (by rw [hL.tgt_comp _ _ tcw, hwt]) hw₁t hxt
      rw [hL.assoc _ _ _ c.1.1 hw.1 (hO.deg_ok _ dν) tcw hwt]
      exact hw₁e.symm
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
    · change O.NormUpTo (L.comp (chain (O.P T S) (O.σ T S) O.inv i) (O.dR T S i)) (T.reg i)
      exact normUpTo_unit_comp hL hO (cs i).1 (cs i).2.2 (hT.reg_ok i) (dR_upTo hL hO hT hS hSR i)
    · change G.RN (L.comp (L.id (L.src (O.dS T S _))) (O.dS T S _))
      rw [hL.id_comp _ (dS_ok hL hO hT hS _)]
      exact (hD _).2.2

end Construction

/-- The invariant lifts along the zigzag construction. -/
theorem GlobInvU.zz : GlobInvU O.zz (G.zzU O) where
  inv _ _ hT hS hTG hSR := normZ_globU hL hO hG hT hS hTG hSR
  rn_comp r g hr hg h hrn hgm := zzU_rn_comp hL hO hG r g hr hg h hrn hgm
  rn_unit u r hu hr h hrn := zzU_rn_unit hL hO hG u r hu hr h hrn
  gmor_unit_comp u g hu hg h hgm := zzU_gmor_unit_comp hL hO hG u g hu hg h hgm

end Lift

/-- The invariant in every dimension, for any correct operations. -/
theorem GlobInvU.iter {O : NormOps L} {G : GlobPreds L} (hL : Lawful L) (hO : O.Correct)
    (hG : GlobInvU O G) : ∀ n, GlobInvU (O.iter n) (G.iterU O n)
  | 0 => hG
  | n + 1 => (GlobInvU.iter hL hO hG n).zz (hL.iter n) (hO.iter hL n)

/-! ## The iso-normal form -/

section Iso

/-- HRV's globularity predicates on `Zⁿ(L)` for the iso-normal form. -/
def isoGlob (L : Level) (isIso : L.Mor → Bool) (inv : L.Mor → L.Mor) (n : ℕ) :
    GlobPreds (L.iter n) :=
  (GlobPreds.base L).iterU (NormOps.isoBase L isIso inv) n

variable (hL : Lawful L) {isIso : L.Mor → Bool} {inv : L.Mor → L.Mor}
  (hiso : ∀ f, L.MorOK f → (isIso f = true ↔ ∃ g, InvPair L f g))
  (hinv : ∀ f, L.MorOK f → isIso f = true → InvPair L f (inv f))
include hL hiso hinv

theorem isoGlob_inv (n : ℕ) : GlobInvU (isoOps L isIso inv n) (isoGlob L isIso inv n) :=
  GlobInvU.iter hL (NormOps.isoBase_correct hL isIso inv hiso hinv) (GlobInvU.base _) n

/-- Globular maps one dimension up: regular slices are isomorphisms and singular
slices are globular. -/
theorem isoGlob_gmor_iff (n : ℕ) (f : ZMap (L.iter n)) (hf : f.OK) :
    (isoGlob L isIso inv (n + 1)).GMor f ↔
      (∀ i, ∃ g, InvPair (L.iter n) (f.regC i) g) ∧ ∀ j, (isoGlob L isIso inv n).GMor (f.singC j) := by
  change (∀ i, (isoOps L isIso inv n).IsUnit (f.regC i)) ∧ _ ↔ _
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  exact ⟨fun h => (isoOps_isUnit_iff hL hiso hinv n _ h.1).mp h.2,
    fun h => ⟨hf.regC_ok i, (isoOps_isUnit_iff hL hiso hinv n _ (hf.regC_ok i)).mpr h⟩⟩

/-- Regularly normalising maps one dimension up: each regular slice is the absolute
normal form of its target after an isomorphism, and singular slices are regularly
normalising. -/
theorem isoGlob_rn_iff (n : ℕ) (f : ZMap (L.iter n)) :
    (isoGlob L isIso inv (n + 1)).RN f ↔
      (∀ i, ∃ w, (∃ w', InvPair (L.iter n) w w') ∧
        (L.iter n).tgt w = (L.iter n).src ((isoOps L isIso inv n).norm (f.cod.reg i) []) ∧
        (L.iter n).comp w ((isoOps L isIso inv n).norm (f.cod.reg i) []) = f.regC i) ∧
      ∀ j, (isoGlob L isIso inv n).RN (f.singC j) := by
  change (∀ i, (isoOps L isIso inv n).NormUpTo (f.regC i) (f.cod.reg i)) ∧ _ ↔ _
  refine and_congr (forall_congr' fun i => ?_) Iff.rfl
  constructor
  · rintro ⟨w, hw, hwt, hwe⟩
    exact ⟨w, (isoOps_isUnit_iff hL hiso hinv n _ hw.1).mp hw.2, hwt, hwe⟩
  · rintro ⟨w, ⟨w', p⟩, hwt, hwe⟩
    exact ⟨w, ⟨p.okf, (isoOps_isUnit_iff hL hiso hinv n _ p.okf).mpr ⟨w', p⟩⟩, hwt, hwe⟩

variable {n : ℕ} {T : (L.iter n).Obj} {S : List (L.iter n).Mor}

/-- **HRV Lemma `normalisation-invariant`**, iso-normal form: relative normalisation
of a globular diagram for a sink of regularly normalising maps has globular source,
globular factorisations, and is itself regularly normalising. -/
theorem isoNorm_globular (hT : (L.iter n).ObjOK T) (hS : SinkOK _ T S)
    (hTG : (isoGlob L isIso inv n).GObj T) (hSR : ∀ f ∈ S, (isoGlob L isIso inv n).RN f) :
    let O := isoOps L isIso inv n
    (isoGlob L isIso inv n).GObj ((L.iter n).src (O.norm T S)) ∧
      (∀ f ∈ S, (isoGlob L isIso inv n).GMor (O.fac (O.norm T S) f)) ∧
      (isoGlob L isIso inv n).RN (O.norm T S) :=
  (isoGlob_inv hL hiso hinv n).inv T S hT hS hTG hSR

/-- **HRV Proposition `normalisation-globular`**, iso-normal form: the normal form of
a globular diagram is globular, and its normalising degeneracy is regularly
normalising. -/
theorem isoAbsNorm_globular (hT : (L.iter n).ObjOK T) (hTG : (isoGlob L isIso inv n).GObj T) :
    let O := isoOps L isIso inv n
    (isoGlob L isIso inv n).GObj ((L.iter n).src (O.norm T [])) ∧
      (isoGlob L isIso inv n).RN (O.norm T []) := by
  have := isoNorm_globular hL hiso hinv (S := []) hT (fun _ hf => by cases hf) hTG
    (fun _ hf => by cases hf)
  exact ⟨this.1, this.2.2⟩

end Iso

end Diagram.Theory.Normalize.Relative
