module

public import Diagram.Internal.Eval.Resolve3Checked
public import Diagram.Internal.Eval.Classify3
public import Diagram.Typing.Tensor

/-!
# Diagram.Internal.Eval.Resolve3Typed — the source of a typed 3-cell resolves (PLAN §7.1 K1)

The resolution theorem in dimension 3 (`Cell.resolve3H?_isSome_of_classified`,
`Eval.Resolve3Checked`) takes the resolution of the source 2-diagram as hypotheses `hb`, `hE`.
They come from the 2-dimensional resolution theorem (`hchain_of_typed`, `Eval.ResolveTyped`):

* the source of a checked code is checked (`check_src`) and, if the code is typed, typed
  (`localTyped_src`);
* the source is the first slice of the 3-code, so `UF3` says that its 1-dimensional slices have no
  weak unit.

`source_resolves` gives `hb`, `hE` from these. So the resolution theorem in dimension 3 needs only
`ConeClassified`, typing (`LocalTyped`, `UF3`) and decidable checks on the presentation
(`Cell.resolve3H?_isSome_of_typed3`, `eval3_wellDefined_of_typed3`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing CategoryTheory GrayCategory

universe w₃ w₂ v u

variable {P : CheckedPres}

/-- **The source of a checked, typed 3-code with no weak unit in its slices resolves into
heights**, by the 2-dimensional resolution theorem. -/
theorem source_resolves (hR : Resolvable P) {d : Diag 3} (hd : d.check P.sig = .ok ())
    (ht : LocalTyped P 3 d) (hU : UF3 P d) :
    ∃ b hs, wEnd P d.src.src.src.gen.id d.src.src.cospans = some b ∧
      resolveH P d.src.src.src.gen.id b d.src.src.cospans d.src.cospans = some hs := by
  let _ := Diagram.Internal.instInhabitedDiag 2
  have hds := check_src hd
  have hts := localTyped_src hR.lawful hR.nondeg hd ht
  obtain ⟨sl, hsl, -⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  have hmem : d.src ∈ sl := by
    have h0 : sl.getD 0 default = d.src := slicesAux_head hsl
    have hlen := (slicesAux_spec hsl).1
    rw [← h0]
    exact getD_mem (by omega)
  obtain ⟨sl1, hsl1, -⟩ := checkD_slices (o := ops P.sig 1) (fwdSound_ops P.sig 1) hds
  obtain ⟨b, hch⟩ := hchain_of_typed hR hds hts hsl1 ((hU sl hsl _ hmem).2 sl1 hsl1)
  obtain ⟨hs, hres, -, -⟩ := resolveH_of_chain P hch
  exact ⟨b, hs, HChain.src_end P hch, hres⟩

/-- **The resolution theorem in dimension 3, from typing.** On a presentation with the
decidable checks `Resolvable`, `Tagged`, `Tagged3`, `Tagged3Bwd` and `Apex3`, a checked, locally
typed 3-cell with no weak unit in its slices (`UF3`) resolves if its code is classified
(`ConeClassified`, K2's `cone3_classify`). -/
theorem Cell.resolve3H?_isSome_of_typed3 (hR : Resolvable P) (hT : Tagged P) (hT3 : Tagged3 P)
    (hT3b : Tagged3Bwd P) (hX : Apex3 P) {s t : Diag 2} (c : Cell P 3 s t)
    (ht : LocalTyped P 3 c.code) (hU : UF3 P c.code) (hCl : ConeClassified P c.code) :
    (Cell.resolve3H? c).isSome := by
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  have hbd := c.bdry
  simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨b, hs, hb, hE⟩ := source_resolves hR hd ht hU
  rw [hbd.1] at hb hE
  exact Cell.resolve3H?_isSome_of_classified hT hT3 hT3b hR.atomBdry hR.atomCone hX c hCl hb hE

/-- **Evaluation of checked, typed 3-cells is well defined in every Gray model**, under the
hypotheses of `Cell.resolve3H?_isSome_of_typed3`. -/
theorem eval3_wellDefined_of_typed3 (hR : Resolvable P) (hT : Tagged P) (hT3 : Tagged3 P)
    (hT3b : Tagged3Bwd P) (hX : Apex3 P) {s t : Diag 2} (c : Cell P 3 s t)
    (ht : LocalTyped P 3 c.code) (hU : UF3 P c.code) (hCl : ConeClassified P c.code) :
    ∃ r : Resolution3H c, ∀ r' : Resolution3H c, r' = r ∧
      ∀ {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 P B),
        HEq (evalCell3H G r') (evalCell3H G r) := by
  obtain ⟨r, -⟩ := Option.isSome_iff_exists.mp
    (Cell.resolve3H?_isSome_of_typed3 hR hT hT3 hT3b hX c ht hU hCl)
  exact ⟨r, fun r' => ⟨Resolution3H.ext_tagged hT r' r, fun G => evalCell3H_unique G hT r' r⟩⟩

/-- **The resolution theorem in dimension 3, from typing and the merge decomposition.** With
K2's `cone3_classify`, the classification needs only `MergeCover` (and `hB3`). -/
theorem Cell.resolve3H?_isSome_of_mergeCover (hR : Resolvable P)
    (hB3 : ∀ g, (atom3 P g).isSome → (bd3Ev? P g).isSome) (hT : Tagged P) (hT3 : Tagged3 P)
    (hT3b : Tagged3Bwd P) (hX : Apex3 P) {s t : Diag 2} (c : Cell P 3 s t)
    (ht : LocalTyped P 3 c.code) (hU : UF3 P c.code) (hM : MergeCover P c.code) :
    (Cell.resolve3H? c).isSome :=
  Cell.resolve3H?_isSome_of_typed3 hR hT hT3 hT3b hX c ht hU
    (cone3_classify hR.lawful hR.nondeg hR.normal hB3 ((isOk_unit_iff _).mp c.ok) ht hU hM)

end Diagram.Internal.Eval
