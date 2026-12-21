module

public import Diagram.Theory.Normalize.Relative.Spec

/-!
# Degeneracies at `L.zz`

Given a lawful level `L` with correct operations `O`, the HRV lemma chain for the
degeneracies `NormOps.DegZ O.Deg` of `L.zz`: identities are degeneracies, they
compose (HRV Def `def:degeneracy-map`, closure under composition), are
left-cancellable (HRV `lemma:degeneracy-closure`) and monic (HRV
`lemma:degeneracy-monomorphism`); the identity test and the factoring operation
are correct.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level} {O : NormOps L} (hL : Lawful L) (hO : O.Correct)
include hL hO

set_option linter.unusedSectionVars false

/-- Mutually inverse degeneracies of `L.zz` pass the unit test. -/
theorem zz_unit_of_inv (u v : ZMap L) (hu : NormOps.DegZ O.Deg u) (hv : NormOps.DegZ O.Deg v)
    (h : InvPair L.zz u v) : O.isUnitZ u = true := by
  obtain ⟨hlen, hs, hsc, hrc⟩ := zz_inv_of hL O.Deg (fun f => O.isUnit f = true)
    (fun f g hf hg p => hO.unit_of_inv f g hf hg p) u v hu.ok hv.ok ⟨hu.singC, hu.regC⟩
    ⟨hv.singC, hv.regC⟩ h.tf h.tg h.fg h.gf
  simp only [NormOps.isUnitZ, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlen, hs⟩, hsc⟩, hrc⟩

omit hL hO in
theorem regDual_self {n : ℕ} : regDual (fun j : Fin n => j) = fun i => i := by
  funext i
  apply regDual_ext (fun _ _ h => h)
  intro k; rfl

theorem zz_unit_inv_mk {n : ℕ} (Xr : Fin (n + 1) → L.Obj) (Xs : Fin n → L.Obj) (Xf Xb : Fin n → L.Mor)
    (Yr : Fin (n + 1) → L.Obj) (Ys : Fin n → L.Obj) (Yf Yb : Fin n → L.Mor)
    (Fs : Fin n → L.Mor) (Frc : Fin (n + 1) → L.Mor)
    (hf : ZMap.OK (⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨n, Yr, Ys, Yf, Yb⟩, fun j => j, fun i => i, Fs, Frc⟩ : ZMap L))
    (hsc : ∀ j, O.isUnit (Fs j) = true) (hrc : ∀ i, O.isUnit (Frc i) = true) :
    NormOps.DegZ O.Deg (⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨n, Yr, Ys, Yf, Yb⟩, fun j => j, fun i => i, Fs, Frc⟩ : ZMap L) ∧
      NormOps.DegZ O.Deg (O.invZ ⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨n, Yr, Ys, Yf, Yb⟩, fun j => j, fun i => i, Fs, Frc⟩) ∧
      InvPair L.zz ⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨n, Yr, Ys, Yf, Yb⟩, fun j => j, fun i => i, Fs, Frc⟩
        (O.invZ ⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨n, Yr, Ys, Yf, Yb⟩, fun j => j, fun i => i, Fs, Frc⟩) := by
  set X : Zigzag L := ⟨n, Xr, Xs, Xf, Xb⟩
  set Y : Zigzag L := ⟨n, Yr, Ys, Yf, Yb⟩
  have hX : X.OK := hf.dom_ok
  have hY : Y.OK := hf.cod_ok
  have ps : ∀ j, InvPair L (Fs j) (O.inv (Fs j)) := fun j => (hO.unit_inv _ (hf.singC_ok j) (hsc j)).2.2
  have pr : ∀ i, InvPair L (Frc i) (O.inv (Frc i)) := fun i => (hO.unit_inv _ (hf.regC_ok i) (hrc i)).2.2
  have hinv : O.invZ ⟨X, Y, fun j => j, fun i => i, Fs, Frc⟩ =
      ⟨Y, X, fun j => j, fun i => i, fun j => O.inv (Fs j), fun i => O.inv (Frc i)⟩ := by
    unfold NormOps.invZ
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    rfl
  have sS : ∀ j, L.src (Fs j) = X.sing j := hf.singC_src
  have tS : ∀ j, L.tgt (Fs j) = Y.sing j := hf.singC_tgt
  have sR : ∀ i, L.src (Frc i) = X.reg i := hf.regC_src
  have tR : ∀ i, L.tgt (Frc i) = Y.reg i := hf.regC_tgt
  have gok : ZMap.OK (⟨Y, X, fun j => j, fun i => i, fun j => O.inv (Fs j), fun i => O.inv (Frc i)⟩ :
      ZMap L) := {
    dom_ok := hY,
    cod_ok := hX,
    mono := fun _ _ h => h,
    reg_eq := (regDual_self (n := n)).symm,
    singC_ok := fun j => (ps j).okg,
    regC_ok := fun i => (pr i).okg,
    singC_src := fun j => by rw [← (ps j).tf, tS],
    singC_tgt := fun j => by rw [(ps j).tg, sS],
    regC_src := fun i => by rw [← (pr i).tf, tR],
    regC_tgt := fun i => by rw [(pr i).tg, sR],
    left := fun i j h1 h2 => by
      change j = i at h2; subst h2
      have e : L.comp (X.fwd j) (Fs j) = L.comp (Frc j.castSucc) (Y.fwd j) := hf.left j j rfl rfl
      exact (InvPair.conj hL (ps j) (pr j.castSucc) (hX.fwd_ok j) (hY.fwd_ok j)
        (by rw [hX.fwd_tgt, sS]) (by rw [tR, hY.fwd_src]) e).symm,
    right := fun i j h1 h2 => by
      change j = i at h2; subst h2
      have e : L.comp (X.bwd j) (Fs j) = L.comp (Frc j.succ) (Y.bwd j) := hf.right j j rfl rfl
      exact (InvPair.conj hL (ps j) (pr j.succ) (hX.bwd_ok j) (hY.bwd_ok j)
        (by rw [hX.bwd_tgt, sS]) (by rw [tR, hY.bwd_src]) e).symm,
    inner := fun j j' h1 h2 => by
      change j = j' at h2; subst h2; omega,
    empty := fun i h => by
      change i.castSucc = i.succ at h
      exact absurd (congrArg Fin.val h) (by simp) }
  have gdeg : NormOps.DegZ O.Deg
      (⟨Y, X, fun j => j, fun i => i, fun j => O.inv (Fs j), fun i => O.inv (Frc i)⟩ : ZMap L) := {
    ok := gok,
    strict := fun _ _ h => h,
    singC := fun j => (hO.unit_inv _ (hf.singC_ok j) (hsc j)).2.1,
    regC := fun i => (hO.unit_inv _ (hf.regC_ok i) (hrc i)).2.1,
    unhit := fun h hh => absurd rfl (hh h) }
  have fdeg : NormOps.DegZ O.Deg (⟨X, Y, fun j => j, fun i => i, Fs, Frc⟩ : ZMap L) := {
    ok := hf,
    strict := fun _ _ h => h,
    singC := fun j => (hO.unit_inv _ (hf.singC_ok j) (hsc j)).1,
    regC := fun i => (hO.unit_inv _ (hf.regC_ok i) (hrc i)).1,
    unhit := fun h hh => absurd rfl (hh h) }
  rw [hinv]
  refine ⟨fdeg, gdeg, hf, gok, rfl, rfl, ?_, ?_⟩
  · change ZMap.comp ⟨X, Y, fun j => j, fun i => i, Fs, Frc⟩
      ⟨Y, X, fun j => j, fun i => i, fun j => O.inv (Fs j), fun i => O.inv (Frc i)⟩ = ZMap.id X
    rw [ZMap.comp_mk, ZMap.id_eq]
    congr
    · funext j; rw [(ps j).fg, sS]
    · funext i; rw [(pr i).fg, sR]
  · change ZMap.comp ⟨Y, X, fun j => j, fun i => i, fun j => O.inv (Fs j), fun i => O.inv (Frc i)⟩
      ⟨X, Y, fun j => j, fun i => i, Fs, Frc⟩ = ZMap.id Y
    rw [ZMap.comp_mk, ZMap.id_eq]
    congr
    · funext j; rw [(ps j).gf, ← (ps j).tf, tS]
    · funext i; rw [(pr i).gf, ← (pr i).tf, tR]

/-- **The unit test at `L.zz` is correct**: a unit is a degeneracy, and `invZ`
computes a degeneracy inverse to it. -/
theorem zz_unit_inv (f : ZMap L) (hf : f.OK) (hu : O.isUnitZ f = true) :
    NormOps.DegZ O.Deg f ∧ NormOps.DegZ O.Deg (O.invZ f) ∧ InvPair L.zz f (O.invZ f) := by
  simp only [NormOps.isUnitZ, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hlen, hs⟩, hsc⟩, hrc⟩ := hu
  obtain ⟨⟨n, Xr, Xs, Xf, Xb⟩, ⟨m, Yr, Ys, Yf, Yb⟩, F, Fr, Fs, Frc⟩ := f
  change n = m at hlen
  subst hlen
  obtain rfl : F = fun j => j := funext fun j => Fin.ext (hs j)
  have hFr : Fr = fun i => i := by
    have e : Fr = regDual (fun j : Fin n => j) := hf.reg_eq
    rw [e]; exact regDual_self
  subst hFr
  exact zz_unit_inv_mk hL hO _ _ _ _ _ _ _ _ _ _ hf hsc hrc

theorem zz_deg_id (X : Zigzag L) (hX : X.OK) : NormOps.DegZ O.Deg (ZMap.id X) where
  ok := zz_id_ok hL X hX
  strict := fun _ _ h => h
  singC j := hO.deg_id _ (hX.sing_ok j)
  regC i := hO.deg_id _ (hX.reg_ok i)
  unhit h hh := absurd rfl (hh h)

theorem DegZ.mk_reg {N T : Zigzag L} {D : Fin N.len → Fin T.len} {Dr : Fin (T.len + 1) → Fin (N.len + 1)}
    {Ds : Fin N.len → L.Mor} {Drc : Fin (T.len + 1) → L.Mor}
    (hd : NormOps.DegZ O.Deg (ZMap.mk N T D Dr Ds Drc)) : Dr = regDual D := hd.ok.reg_eq

theorem zz_deg_comp (d e : ZMap L) (hd : NormOps.DegZ O.Deg d) (he : NormOps.DegZ O.Deg e)
    (h : d.cod = e.dom) : NormOps.DegZ O.Deg (ZMap.comp d e) := by
  have hok := zz_comp_ok hL _ _ hd.ok he.ok h
  obtain ⟨X, Y, F, Fr, Fs, Frc⟩ := d
  obtain ⟨Y', Z, G, Gr, Gs, Grc⟩ := e
  simp only at h; subst h
  rw [ZMap.comp_mk] at hok ⊢
  have hY : Y.OK := hd.ok.cod_ok
  have hZ : Z.OK := he.ok.cod_ok
  have hGr : Gr = regDual G := he.ok.reg_eq
  exact
  { ok := hok
    strict := he.strict.comp hd.strict
    singC := fun j => hO.deg_comp _ _ (hd.singC j) (he.singC _) (by rw [hd.ok.singC_tgt, he.ok.singC_src])
    regC := fun i => hO.deg_comp _ _ (hd.regC _) (he.regC i) (by rw [hd.ok.regC_tgt, he.ok.regC_src])
    unhit := fun h hh => by
      change O.Deg (L.comp (L.comp (Frc (Gr h.castSucc)) (Grc h.castSucc)) (Z.fwd h))
      have oA := hd.ok.regC_ok (Gr h.castSucc)
      have oB := he.ok.regC_ok h.castSucc
      have tAB : L.tgt (Frc (Gr h.castSucc)) = L.src (Grc h.castSucc) := by
        rw [hd.ok.regC_tgt, he.ok.regC_src]
      rw [hL.assoc _ _ _ oA oB (hZ.fwd_ok h) tAB (by rw [he.ok.regC_tgt, hZ.fwd_src])]
      by_cases hG : ∃ y, G y = h
      · obtain ⟨y, rfl⟩ := hG
        have hyF : ∀ k, F k ≠ y := fun k hk => hh k (by change G (F k) = G y; rw [hk])
        have hcs : Gr (G y).castSucc = y.castSucc := by rw [hGr]; exact regDual_castSucc_hit he.strict y
        have hl := he.ok.left (G y) y hcs rfl
        dsimp only at hl
        rw [← hl, hcs, ← hL.assoc _ _ _ (hd.ok.regC_ok _) (hY.fwd_ok y) (he.ok.singC_ok y)
          (by rw [hd.ok.regC_tgt, hY.fwd_src]) (by rw [hY.fwd_tgt, he.ok.singC_src])]
        exact hO.deg_comp _ _ (hd.unhit y hyF) (he.singC y)
          (by rw [hL.tgt_comp _ _ (by rw [hd.ok.regC_tgt, hY.fwd_src]), hY.fwd_tgt, he.ok.singC_src])
      · have hu := he.unhit h (fun k hk => hG ⟨k, hk⟩)
        exact hO.deg_comp _ _ (hd.regC _) hu
          (by rw [hd.ok.regC_tgt, hL.src_comp _ _ (by rw [he.ok.regC_tgt, hZ.fwd_src]), he.ok.regC_src]) }

theorem zz_deg_cancel (g d : ZMap L) (hg : g.OK) (hd : NormOps.DegZ O.Deg d) (h : g.cod = d.dom)
    (hgd : NormOps.DegZ O.Deg (ZMap.comp g d)) : NormOps.DegZ O.Deg g := by
  obtain ⟨A, N, s, r, sc, rc⟩ := g
  obtain ⟨N', T, D, Dr, Ds, Drc⟩ := d
  simp only at h; subst h
  rw [ZMap.comp_mk] at hgd
  have hN : N.OK := hd.ok.dom_ok
  have hDr : Dr = regDual D := hd.ok.reg_eq
  have hsm : Monotone s := hg.mono
  have hDm : Monotone D := hd.ok.mono
  exact
  { ok := hg
    strict := fun a b hab => lt_of_not_ge (fun hge => absurd (hgd.strict hab) (not_lt.mpr (hDm hge)))
    singC := fun j => hO.deg_cancel _ _ (hg.singC_ok j) (hd.singC _)
      (by rw [hg.singC_tgt, hd.ok.singC_src]) (hgd.singC j)
    regC := fun p => by
      have hrep : Dr (rep D p) = p := by rw [hDr]; exact regDual_rep hd.strict p
      have key := hO.deg_cancel _ _ (hg.regC_ok _) (hd.regC (rep D p))
        (by rw [hg.regC_tgt, hd.ok.regC_src]) (hgd.regC (rep D p))
      change O.Deg (rc p)
      change O.Deg (rc (Dr (rep D p))) at key
      rwa [hrep] at key
    unhit := fun h hh => by
      change O.Deg (L.comp (rc h.castSucc) (N.fwd h))
      have hu := hgd.unhit (D h) (fun k hk => hh k (hd.strict.injective hk))
      change O.Deg (L.comp (L.comp (rc (Dr (D h).castSucc)) (Drc (D h).castSucc)) (T.fwd (D h))) at hu
      have hcs : Dr (D h).castSucc = h.castSucc := by rw [hDr]; exact regDual_castSucc_hit hd.strict h
      have hl := hd.ok.left (D h) h hcs rfl
      dsimp only at hl
      have hT : T.OK := hd.ok.cod_ok
      rw [hL.assoc _ _ _ (hg.regC_ok _) (hd.ok.regC_ok _) (hT.fwd_ok _)
        (by rw [hg.regC_tgt, hd.ok.regC_src]) (by rw [hd.ok.regC_tgt, hT.fwd_src]), ← hl, hcs,
        ← hL.assoc _ _ _ (hg.regC_ok _) (hN.fwd_ok h) (hd.ok.singC_ok h)
          (by rw [hg.regC_tgt, hN.fwd_src]) (by rw [hN.fwd_tgt, hd.ok.singC_src])] at hu
      exact hO.deg_cancel _ _ (hL.comp_ok _ _ (hg.regC_ok _) (hN.fwd_ok h) (by rw [hg.regC_tgt, hN.fwd_src]))
        (hd.singC h) (by rw [hL.tgt_comp _ _ (by rw [hg.regC_tgt, hN.fwd_src]), hN.fwd_tgt, hd.ok.singC_src]) hu }

theorem zz_deg_mono (g₁ g₂ d : ZMap L) (h₁ : g₁.OK) (h₂ : g₂.OK) (hd : NormOps.DegZ O.Deg d)
    (e₁ : g₁.cod = d.dom) (e₂ : g₂.cod = d.dom) (e : ZMap.comp g₁ d = ZMap.comp g₂ d) : g₁ = g₂ := by
  obtain ⟨A, N, s, r, sc, rc⟩ := g₁
  obtain ⟨A', N', s', r', sc', rc'⟩ := g₂
  obtain ⟨N'', T, D, Dr, Ds, Drc⟩ := d
  simp only at e₁ e₂; subst e₁ e₂
  rw [ZMap.comp_mk, ZMap.comp_mk] at e
  simp only [ZMap.mk.injEq, true_and] at e
  obtain ⟨hA, hs, -, hsc, hrc⟩ := e
  subst hA
  simp only [heq_eq_eq] at hs hsc hrc
  have hDr : Dr = regDual D := hd.ok.reg_eq
  have hss : s = s' := funext fun j => hd.strict.injective (congrFun hs j)
  subst hss
  have hr : r = r' := by rw [show r = regDual s from h₁.reg_eq, show r' = regDual s from h₂.reg_eq]
  subst hr
  congr
  · funext j
    exact hO.deg_mono (sc j) (sc' j) (Ds (s j)) (h₁.singC_ok j) (h₂.singC_ok j) (hd.singC _)
      (by rw [h₁.singC_tgt, hd.ok.singC_src]) (by rw [h₂.singC_tgt, hd.ok.singC_src]) (congrFun hsc j)
  · funext p
    have hrep : Dr (rep D p) = p := by rw [hDr]; exact regDual_rep hd.strict p
    have := hO.deg_mono _ _ _ (h₁.regC_ok _) (h₂.regC_ok _) (hd.regC (rep D p))
      (by rw [h₁.regC_tgt, hd.ok.regC_src]) (by rw [h₂.regC_tgt, hd.ok.regC_src]) (congrFun hrc (rep D p))
    rwa [hrep] at this

omit hL hO in
theorem pre_sing {d : ZMap L} (hd : Function.Injective d.sing) (k : Fin d.dom.len) :
    d.pre (d.sing k).val = some k := by
  have hs : (d.pre (d.sing k).val).isSome := by
    unfold ZMap.pre
    rw [List.find?_isSome]
    exact ⟨k, List.mem_finRange k, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [hx]
  have := List.find?_some hx
  simp only [beq_iff_eq] at this
  rw [hd (Fin.ext this)]

omit hL hO in
theorem pre_isSome {d : ZMap L} {x : ℕ} (h : ∃ k, (d.sing k).val = x) : (d.pre x).isSome := by
  obtain ⟨k, rfl⟩ := h
  unfold ZMap.pre
  rw [List.find?_isSome]
  exact ⟨k, List.mem_finRange k, by simp⟩

omit hL hO in
/-- `facZ` in closed form when every singular height has a preimage. -/
theorem facZ_eq (d f : ZMap L) (σ : Fin f.dom.len → Fin d.dom.len)
    (h : ∀ t, d.pre (f.sing t).val = some (σ t)) :
    O.facZ d f = ⟨f.dom, d.dom, σ, regDual σ, fun t => O.fac (d.singC (σ t)) (f.singC t),
      fun p => O.fac (d.regC (rep d.sing p)) (f.regCN (rep d.sing p).val)⟩ := by
  have hs : ∀ t, (d.pre (f.sing t).val).isSome := fun t => by rw [h]; rfl
  have hσ : (fun t => (d.pre (f.sing t).val).get (hs t)) = σ := funext fun t => by
    apply Option.some_injective; rw [Option.some_get, h]
  unfold NormOps.facZ
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  simp only
  rw [hσ]
  congr
  funext t
  congr 2
  exact congrFun hσ t

theorem zz_fac_comp (g d : ZMap L) (hg : g.OK) (hd : NormOps.DegZ O.Deg d) (h : g.cod = d.dom) :
    O.facZ d (ZMap.comp g d) = g := by
  have hinj := hd.strict.injective
  obtain ⟨A, N, s, r, sc, rc⟩ := g
  obtain ⟨N', T, D, Dr, Ds, Drc⟩ := d
  simp only at h; subst h
  have hDr : Dr = regDual D := hd.ok.reg_eq
  rw [ZMap.comp_mk, facZ_eq (O := O) _ _ s]
  · simp only
    have hr : regDual s = r := hg.reg_eq.symm
    congr
    · funext t
      exact hO.fac_comp _ _ (hg.singC_ok t) (hd.singC _) (by rw [hg.singC_tgt, hd.ok.singC_src])
    · funext p
      rw [ZMap.regCN_val]
      have hrep : Dr (rep D p) = p := by rw [hDr]; exact regDual_rep hd.strict p
      change O.fac (Drc (rep D p)) (L.comp (rc (Dr (rep D p))) (Drc (rep D p))) = rc p
      rw [hO.fac_comp _ _ (hg.regC_ok _) (hd.regC _) (by rw [hg.regC_tgt, hd.ok.regC_src]), hrep]
  · intro t
    exact pre_sing (d := ⟨N, T, D, Dr, Ds, Drc⟩) hinj (s t)

end Diagram.Theory.Normalize.Relative
