module

public import Diagram.Internal.Eval.PairBook
public import Diagram.Internal.Eval.Window

/-!
# Diagram.Internal.Eval.Resolve3Checked — the resolution theorem in dimension 3 (PLAN §7.1 K1)

The checker-level facts `StepFacts` of `Eval.Resolve3Main` hold for every checked 3-cell whose
code is classified:

* the bookkeeping and the pairing of the segments come from the slices and the classification
  (`stepFacts_of_windows`, `Eval.PairBook`);
* the windows of the 3-cells come from the checker (`stepWindows_of_checked`, from
  `MergeG.window_of_checkCone`, `Eval.Window`).

So **the resolution theorem in dimension 3** needs only `ConeClassified` (K2's `cone3_classify`),
the resolution of the source 2-diagram, and decidable checks on the presentation: `Tagged`,
`Tagged3`, `Tagged3Bwd`, `AtomBdry`, `AtomCone` and `Apex3`
(`Cell.resolve3H?_isSome_of_classified`). Its value in every Gray model is well defined
(`eval3_wellDefined_of_classified`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing CategoryTheory GrayCategory

universe w₃ w₂ v u

variable {P : CheckedPres}

/-- **The windows of the forward cones of every step of a checked 3-code**, from the checker. -/
theorem stepWindows_of_checked (hA : AtomBdry P) (hC : AtomCone P) (hX : Apex3 P) {d : Diag 3}
    (hd : d.check P.sig = .ok ()) {sl : List (Diag 2)} (hsl : d.slices P.sig = .ok sl) (b : Nat) :
    StepWindows P d sl d.src.src.src.gen.id b d.src.src.cospans := by
  intro j c hs s hc hcode hok hs' m hm
  let _ := Diagram.Internal.instInhabitedDiag 2
  have hsl' : slicesAux (ops P.sig 2) (show DiagN (Diag 2) (Rew 2) from d).source
      (show DiagN (Diag 2) (Rew 2) from d).cospans = .ok sl := hsl
  obtain ⟨sl'', hsl'', hok'⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  rw [hsl'] at hsl''
  obtain rfl := Except.ok.inj hsl''
  obtain ⟨hjl, hcj⟩ := List.getElem?_eq_some_iff.mp hc
  have hlen := (slicesAux_spec hsl').1
  have h2j : 2 * j < sl.length := by
    rw [hlen]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt hjl))
  have hR : (sl.getD (2 * j) default).src = d.src.src := slices_source hsl' (2 * j) h2j
  have hfA := hok'.fwd_ok j hjl
  rw [hcj] at hfA
  obtain ⟨sl₁, hsl₁, hcones⟩ := checkR_cones hfA
  -- the reading and its cone
  unfold decodeStep at hs'
  split at hs'
  · rename_i F B hF hB
    split_ifs at hs'
    obtain rfl := Option.some.inj hs'
    obtain ⟨k, hk, hmk⟩ := mem_mapM_inv hF m hm
    have hW := MergeG.window_of_checkCone hA hC hX (R := sl.getD (2 * j) default) hsl₁
      (hcones k hk) (readMergeG_sound hmk).1 (readMergeG_back hmk) hcode (b := b)
      (by rw [hR]; exact hok)
    rwa [hR] at hW
  · exact absurd hs' (by simp)

/-- **The resolution theorem in dimension 3.** On a presentation with the decidable checks
`Tagged`, `Tagged3`, `Tagged3Bwd`, `AtomBdry`, `AtomCone` and `Apex3`, a checked 3-cell resolves
if its code is classified (`ConeClassified`, K2's `cone3_classify`) and its source 2-diagram
resolves (`hb`, `hE`, which the 2-dimensional theorem gives for typed unit-free sources). -/
theorem Cell.resolve3H?_isSome_of_classified (hT : Tagged P) (hT3 : Tagged3 P)
    (hT3b : Tagged3Bwd P) (hA : AtomBdry P) (hC : AtomCone P) (hX : Apex3 P)
    {s t : Diag 2} (c : Cell P 3 s t) (hCl : ConeClassified P c.code) {b : Nat}
    (hb : wEnd P s.src.src.gen.id s.src.cospans = some b) {hs : List (List Event)}
    (hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans = some hs) :
    (Cell.resolve3H? c).isSome := by
  let _ := Diagram.Internal.instInhabitedDiag 2
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have hbd := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hW := stepWindows_of_checked hA hC hX hd hsl b
  rw [hbd.1] at hW
  exact Cell.resolve3H?_isSome_of_facts hT hT3 hT3b c hCl hsl hb hE
    (stepFacts_of_windows hT hT3 hT3b hCl hsl hW)

/-- **Evaluation of checked 3-cells is well defined in every Gray model**, under the hypotheses
of the resolution theorem: a checked 3-cell has exactly one resolution, so its value
`evalCell3H G r` depends only on the cell. -/
theorem eval3_wellDefined_of_classified (hT : Tagged P) (hT3 : Tagged3 P) (hT3b : Tagged3Bwd P)
    (hA : AtomBdry P) (hC : AtomCone P) (hX : Apex3 P)
    {s t : Diag 2} (c : Cell P 3 s t) (hCl : ConeClassified P c.code) {b : Nat}
    (hb : wEnd P s.src.src.gen.id s.src.cospans = some b) {hs : List (List Event)}
    (hE : resolveH P s.src.src.gen.id b s.src.cospans s.cospans = some hs) :
    ∃ r : Resolution3H c, ∀ r' : Resolution3H c, r' = r ∧
      ∀ {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B),
        HEq (evalCell3H G r') (evalCell3H G r) := by
  obtain ⟨r, -⟩ := Option.isSome_iff_exists.mp
    (Cell.resolve3H?_isSome_of_classified hT hT3 hT3b hA hC hX c hCl hb hE)
  exact ⟨r, fun r' => ⟨Resolution3H.ext_tagged hT r' r, fun G => evalCell3H_unique G hT r' r⟩⟩

end Diagram.Internal.Eval
