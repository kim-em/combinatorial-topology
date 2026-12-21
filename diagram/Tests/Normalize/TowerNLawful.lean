import Diagram.Theory.Normalize.TowerN
import Tests.Normalize.TowerN

/-!
# Tests.Normalize.TowerNLawful — the per-position cross-label model fails even for lawful labels

The height-2 tower below is labelled in the thin category `PB = Bool` (so every law holds):
fibre labels are monotone, and each cross label is the unique morphism from the source label
to the label of the image position (`crL`).  The labelling is a functor on the total poset.
Still, `normalizeN` is not terminal and no terminal tower coarsening exists.

The cause is the per-position encoding of cross labels (`OBundle.Cross`): the pin over `r₁`
compares cross labels with different codomains, `(F,F)` at `ρ₀` and `(F,T)` at `σ₀`.  In
DD's model a cross label belongs to each related pair, and merging `ρ₀ σ₀ ρ₁` over `r₁` is
allowed: the coarse regular relates to both target positions, with the labels `(F,F)` and
`(F,T)`.  In a thin category there are never pins, so DD's stage 1 deletes the singular over
`r₁` and the counterexample disappears.  This is a defect of the encoding, not of Thm. 2.45.
-/

namespace Tests.Normalize.TowerNLawful

open Diagram.Theory.Shape Diagram.Theory.Normalize Tests.Normalize Tests.Normalize.LBundle
  Tests.Normalize.TowerN

/-- Fibre labels: `[F,T,F]` over `r₀`, `s₀` (a nontrivial singular), `[F,F,F]` elsewhere. -/
def XL : E2.toO.Labels PB := fun i =>
  if i.val = 0 ∨ i.val = 1 then thin 1 [false, true, false] else thin 1 [false, false, false]

/-- Cross labels: the unique morphism of `PB` from the source label to the label of the image
position (the singular functions are identities, so position `x` goes to position `x`). -/
def crL : E2.toO.Cross PB := fun e x =>
  ((XL (E2.toO.src e)).obj x, (XL (E2.toO.tgt e)).obj (Fin.cast (by rfl) x))

/-- Lawfulness: every cross label is a morphism of `PB` (source label ≤ target label) with
the right endpoints. -/
example : (List.finRange 4).all (fun e => (List.finRange 3).all fun x =>
    decide ((crL e x).1 ≤ (crL e x).2)) = true := by decide +kernel

def TL : Tower 1 PB := ⟨S1, E2, XL, crL⟩

def RL : TowerNC 1 TL := ⟨keepAll, normalizeLB _ _ _⟩

-- The top singular over `r₁` is trivially labelled but pinned.
example : nonTriv (XL ⟨2, by decide⟩) j0 = false := by decide +kernel
example : E2.toO.pin crL ⟨2, by decide⟩ j0 = true := by decide +kernel
-- Stage 1 keeps it (and its image over `s₁`), and drops the singular over `r₂`.
example : List.ofFn (fun i : Fin 5 => (normalizeN 1 TL).1.ret i j0) =
    [true, true, true, true, false] := by decide +kernel
theorem nfL_bottom : List.ofFn (fun j : Fin 2 => (normalizeN 1 TL).2.ret j0 j) =
    [true, true] := by decide +kernel
theorem RL_bottom : List.ofFn (fun j : Fin 2 => RL.2.ret j0 j) = [true, false] := by
  decide +kernel

/-- **No terminal tower coarsening**, for a lawful (thin) labelling. -/
theorem TL_not_exists_isTop : ¬ ∃ R : TowerNC 1 TL, IsTop R :=
  not_exists_isTop_one RL j0 ⟨1, by decide⟩ (by decide +kernel) (by decide +kernel)

end Tests.Normalize.TowerNLawful
