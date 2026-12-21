module

public import Diagram.Theory.Normalize.Relative.DenseAgreeStep

/-!
# HRV normalisation equals the top-first normal form in every dimension

For identity-based degeneracies (`rigidBase`) over a lawful level, HRV's absolute normal
form of a valid dense `(n + 1)`-diagram is the top-first strict normal form `normalizeZ`.

The comparison is made for valid dense bundles `E` of any height over any base.  `hrvD n E`
assigns to every element `v` of the base the degeneracy from the fibre of the normal form
`NF n E` to the fibre of `E` that re-inserts what normalisation deleted: at height 1 the
re-insertion of stage 1 with identity components; at height `n + 2` the re-insertion of
stage 1 of the reclassified bundle `fold (NF (n + 1) (unfold E))`, with slice components
`hrvD` of the unfolding (`stepD`).

* **`hrvD_spec`**: at every height and over every base, `hrvD n E v` is HRV's relative
  normalisation of the fibre `E.fib v` for the sink `sinkOf E (hrvD n E) v` of the
  composites `hrvD (src a) ≫ E.map a` over the arrows into `v`; it is an HRV degeneracy;
  and the maps of `NF n E` are natural along it.  The base has no acyclicity hypothesis:
  this is a fixed-point property of the sinks.  The proof is by induction on the height,
  with the top stage `top_eq`/`top_deg`/`top_nat` (`Relative/DenseAgreeTop.lean`) and the
  slice comparison `step_hR`/`step_hS` (`Relative/DenseAgreeStep.lean`).
* **`normZ_rigid_eq_normalizeZ`**: over the point the sink is empty, so HRV's absolute
  normal form of a valid dense `(n + 1)`-diagram is `normalizeZ n D hD`.
* **`absNorm_eq_normalizeZ`**: the instance for thin labels, e.g. HRV's `Zⁿ⁺¹(ℕ)`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Diagram.Theory.Normalize ZBundle LInt

set_option linter.unusedSectionVars false

section

variable {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- **The re-insertion degeneracies of the normal form**: at every element `v` of the base,
a zigzag map from the fibre of `NF n E` to the fibre of `E`. -/
def hrvD : (n : ℕ) → {G : Graph} → (E : ZBundle G (L.iter n)) → E.OK → Fin G.n → ZMap (L.iter n)
  | 0, _, E, hE => insD (K := L) E E hE.typed (fun _ => rfl)
      (fun v i => L.id ((E.fib v).reg i)) (fun v j => L.id ((E.fib v).sing j))
  | n + 1, _, E, hE => stepD (M := L.iter n) E hE (NF n (E.unfold hE.typed) (unfold_ok hE))
      (hrvD n (E.unfold hE.typed) (unfold_ok hE))

theorem hrvD_dom : ∀ (n : ℕ) {G : Graph} (E : ZBundle G (L.iter n)) (hE : E.OK) (v : Fin G.n),
    (hrvD n E hE v).dom = (NF n E hE).fib v
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

theorem hrvD_cod : ∀ (n : ℕ) {G : Graph} (E : ZBundle G (L.iter n)) (hE : E.OK) (v : Fin G.n),
    (hrvD n E hE v).cod = E.fib v
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

variable (hL : Lawful L) (isId : L.Mor → Bool)
  (hid : ∀ f, L.MorOK f → (isId f = true ↔ f = L.id (L.src f)))

local notation "O₀" => NormOps.rigidBase L isId

include hL hid in
/-- The hypotheses of the top stage at height 1: `F = E`, identity slice components. -/
theorem topHyp_zero {G : Graph} (E : ZBundle G L) (hE : E.OK) :
    TopHyp (O₀) E E hE hE (fun _ => rfl) (fun v i => L.id ((E.fib v).reg i))
      (fun v j => L.id ((E.fib v).sing j)) where
  sing _ _ := rfl
  dR_deg v i := ⟨hL.id_ok _ ((hE.fib_ok v).reg_ok i), by rw [hL.src_id]⟩
  dR_src _ _ := hL.src_id _
  dR_tgt _ _ := hL.tgt_id _
  dS_deg v h := ⟨hL.id_ok _ ((hE.fib_ok v).sing_ok h), by rw [hL.src_id]⟩
  dS_src _ _ := hL.src_id _
  dS_tgt _ _ := hL.tgt_id _
  fwd v h := fwd_id_eq hL (hE.fib_ok v) h
  bwd v h := bwd_id_eq hL (hE.fib_ok v) h
  sc a j x y w hx hw hy := by
    obtain rfl : x = w := Fin.ext (hx.trans hw.symm)
    obtain rfl : x = Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j := Fin.ext hx
    have ht : L.tgt ((E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j)) =
        (E.fib (G.tgt a)).sing y := by
      rw [(hE.map_ok a).singC_tgt]
      exact zsing_congr (hE.cod a) _ _ hy.symm
    have hs : L.src ((E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j)) =
        (E.fib (G.src a)).sing j := by
      rw [(hE.map_ok a).singC_src]
      exact zsing_congr (hE.dom a) _ _ hx
    rw [← ht, ← hs, hL.comp_id _ ((hE.map_ok a).singC_ok _), hL.id_comp _ ((hE.map_ok a).singC_ok _)]
  rc a i x w hx hw := by
    obtain rfl : x = w := Fin.ext (hx.trans hw.symm)
    have ht : L.tgt ((E.map a).regC x) = (E.fib (G.tgt a)).reg i := by
      rw [(hE.map_ok a).regC_tgt]
      exact zreg_congr (hE.cod a) _ _ hx
    have hs : L.src ((E.map a).regC x) =
        (E.fib (G.src a)).reg (regDual ((E.toO hE.typed).sing a) i) := by
      rw [(hE.map_ok a).regC_src]
      refine zreg_congr (hE.dom a) _ _ ?_
      rw [(hE.map_ok a).reg_eq]
      exact regDual_val_congr (E.map a).sing ((E.toO hE.typed).sing a)
        (congrArg Zigzag.len (hE.dom a)) (fun j => rfl) _ _ hx
    rw [← ht, ← hs, hL.comp_id _ ((hE.map_ok a).regC_ok x), hL.id_comp _ ((hE.map_ok a).regC_ok x)]
  hR _ _ := rfl
  hS _ _ := rfl

include hL hid in
/-- The hypotheses of the top stage at height `n + 2`: `F = fold (NF (n + 1) (unfold E))`,
slice components `hrvD` of the unfolding. -/
theorem topHyp_succ (n : ℕ) {G : Graph} (E : ZBundle G (L.iter n).zz) (hE : E.OK)
    (SH : StepHyp ((O₀).iter n) E hE (NF n (E.unfold hE.typed) (unfold_ok hE))
      (hrvD n (E.unfold hE.typed) (unfold_ok hE))) :
    TopHyp (K := (L.iter n).zz) ((O₀).iter n).zz E
      (fold (E.toO hE.typed) (NF n (E.unfold hE.typed) (unfold_ok hE))) hE
      (TC.fold_ok hL hE _) (fun _ => rfl)
      (fun v i => hrvD n (E.unfold hE.typed) (unfold_ok hE) ((E.toO hE.typed).vtx v (rPos i)))
      (fun v j => hrvD n (E.unfold hE.typed) (unfold_ok hE) ((E.toO hE.typed).vtx v (sPos j))) where
  sing _ _ := rfl
  dR_deg _ _ := SH.deg _
  dR_src v i := SH.dom _
  dR_tgt v i := (SH.cod _).trans (unfold_fib_rPos E hE.typed v i)
  dS_deg _ _ := SH.deg _
  dS_src v h := SH.dom _
  dS_tgt v h := (SH.cod _).trans (unfold_fib_sPos E hE.typed v h)
  fwd v h := by
    have nat := SH.nat ((E.toO hE.typed).enc (.fwd v h))
    rw [OBundle.total_tgt, OBundle.total_src, unfold_map_fwd] at nat
    exact nat
  bwd v h := by
    have nat := SH.nat ((E.toO hE.typed).enc (.bwd v h))
    rw [OBundle.total_tgt, OBundle.total_src, unfold_map_bwd] at nat
    exact nat
  sc a j x y w hx hw hy := by
    obtain rfl : j = x := Fin.ext hx.symm
    obtain rfl : w = Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j := Fin.ext hw
    obtain rfl : y = (E.toO hE.typed).sing a j := Fin.ext hy
    have nat := SH.nat ((E.toO hE.typed).enc (.sc a j))
    rw [OBundle.total_tgt, OBundle.total_src, unfold_map_sc] at nat
    exact nat
  rc a i x w hx hw := by
    obtain rfl : i = x := Fin.ext hx.symm
    obtain rfl : w = Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i := Fin.ext hw
    have nat := SH.nat ((E.toO hE.typed).enc (.rc a i))
    rw [OBundle.total_tgt, OBundle.total_src, unfold_map_rc] at nat
    exact nat
  hR := step_hR (hL.iter n) ((NormOps.rigidBase_correct hL isId hid).iter hL n)
    ((rigidBase_units isId hid).iter hL n) SH
  hS := step_hS (hL.iter n) ((NormOps.rigidBase_correct hL isId hid).iter hL n)
    ((rigidBase_units isId hid).iter hL n) SH (NF_ok hL n _ _) (TC.fold_ok hL hE _)

include hL hid in
/-- **HRV normalisation is the top-first normal form, over every base, at every height.**
`hrvD n E v` is HRV's relative normalisation of `E.fib v` for the sink of the composites
`hrvD (src a) ≫ E.map a` over the arrows `a` into `v`, it is an HRV degeneracy, and the
maps of the normal form `NF n E` are natural along it. -/
theorem hrvD_spec : ∀ (n : ℕ) {G : Graph} (E : ZBundle G (L.iter n)) (hE : E.OK),
    (∀ v, hrvD n E hE v = ((O₀).iter n).normZ (E.fib v) (sinkOf E (hrvD n E hE) v)) ∧
    (∀ v, NormOps.DegZ ((O₀).iter n).Deg (hrvD n E hE v)) ∧
    (∀ a, ZMap.comp ((NF n E hE).map a) (hrvD n E hE (G.tgt a)) =
      ZMap.comp (hrvD n E hE (G.src a)) (E.map a))
  | 0, _, E, hE =>
    have hO := NormOps.rigidBase_correct hL isId hid
    have hU := rigidBase_units isId hid
    ⟨top_eq hL hO hU (topHyp_zero hL isId hid E hE), top_deg hL hO hU (topHyp_zero hL isId hid E hE),
      top_nat hL hO hU (topHyp_zero hL isId hid E hE)⟩
  | n + 1, _, E, hE => by
    obtain ⟨c, d, nat⟩ := hrvD_spec n (E.unfold hE.typed) (unfold_ok hE)
    have H := topHyp_succ hL isId hid n E hE ⟨c, d, hrvD_dom n (E.unfold hE.typed) (unfold_ok hE),
      hrvD_cod n (E.unfold hE.typed) (unfold_ok hE), nat⟩
    have hLz := hL.iter (n + 1)
    have hOz := (NormOps.rigidBase_correct hL isId hid).iter hL (n + 1)
    have hUz := (rigidBase_units isId hid).iter hL (n + 1)
    exact ⟨top_eq hLz hOz hUz H, top_deg hLz hOz hUz H, top_nat hLz hOz hUz H⟩

include hL hid in
/-- **Agreement in every dimension**: for identity-based degeneracies over a lawful level,
HRV's absolute normal form of a valid dense `(n + 1)`-diagram is the top-first strict
normal form `normalizeZ`. -/
theorem normZ_rigid_eq_normalizeZ (n : ℕ) (D : Zigzag (L.iter n)) (hD : D.OK) :
    (((NormOps.rigidBase L isId).iter n).normZ D []).dom = normalizeZ n D hD := by
  have h := (hrvD_spec hL isId hid n (ZBundle.ofZigzag D) ((ZBundle.ofZigzag_ok_iff D).2 hD)).1 0
  have hs : sinkOf (ZBundle.ofZigzag D)
      (hrvD n (ZBundle.ofZigzag D) ((ZBundle.ofZigzag_ok_iff D).2 hD)) 0 = [] := rfl
  rw [hs] at h
  exact (congrArg ZMap.dom h).symm.trans (hrvD_dom n _ _ 0)

end

/-- **Agreement for thin labels in every dimension**: the absolute HRV normal form of a
valid `P`-labelled dense `(n + 1)`-diagram (HRV's `Zⁿ⁺¹(ℕ)` for `P = ℕ`) is the top-first
strict normal form `normalizeZ`. -/
theorem absNorm_eq_normalizeZ (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    (D : Zigzag ((Level.ofPreorder P).iter n)) (hD : D.OK) :
    ((absNorm P (n + 1) D : ZMap ((Level.ofPreorder P).iter n))).dom = normalizeZ n D hD :=
  normZ_rigid_eq_normalizeZ (Lawful.ofPartialOrder P) _ (thin_isId_iff P) n D hD

end Diagram.Theory.Normalize.Relative
