import Diagram.Theory.Normalize.DenseLawful
import Tests.Normalize.Oracle

/-!
# Tests.Normalize.DenseLawful — the lawful dense normal form on the pinned counterexample

`Dense.Example.D` (over the group `ℤ/2`) has no terminal *pin-respecting* dense tower
coarsening (`Dense.Example.no_isTop`).  The level is lawful, so the lawful normal form of
`Diagram.Theory.Normalize.DenseLawful` (no pins) applies and is terminal.  Kernel checks: the
pin at `r₁` is spurious (lawful stage 1 deletes every top singular), and lawful stage 2 keeps
exactly the base singular `1`, whose leg `fwd₁` has the non-identity components.
-/

namespace Tests.Normalize.DenseLawful

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Dense
  Diagram.Theory.Normalize.Dense.Example

/-- `ℤ/2` as a one-object level is lawful. -/
theorem lawful_X2 : Relative.Lawful X2 where
  src_id _ := rfl
  tgt_id _ := rfl
  id_ok _ _ := trivial
  src_ok _ _ := trivial
  tgt_ok _ _ := trivial
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_ok _ _ _ _ _ := trivial
  id_comp f _ := Bool.false_xor f
  comp_id f _ := Bool.xor_false f
  assoc f g h _ _ _ _ _ := Bool.xor_assoc f g h

/-- **The lawful dense normal form of the pinned counterexample is terminal.** -/
theorem isTop_example : IsTop (nfFullLC D (Typed.of_ok D_ok)) := nfFullLC_isTop lawful_X2 D_ok

/-- It is valid. -/
theorem ok_example : (nfFullL D (Typed.of_ok D_ok)).OK := nfFullL_ok lawful_X2 D_ok

-- Pinned stage 1 keeps the singular over `r₁` (pinned by the components of `fwd₁`); lawful
-- stage 1 deletes every top singular.
example : (normalizeD D typed).ret (rPos 1) ⟨0, by decide⟩ = true := by decide +kernel
example : (List.finRange 5).all (fun p =>
    (List.finRange ((toTower2 D (Typed.of_ok D_ok)).bundle.len p)).all fun j =>
      !(normalizeDL D (Typed.of_ok D_ok)).ret p j) = true := by decide +kernel
-- Lawful stage 2 deletes base singular `0` and keeps base singular `1`.
theorem stage2L_example : List.ofFn (fun J : Fin 2 => ret (stage2L D (Typed.of_ok D_ok)).map J) =
    [false, true] := by decide +kernel

end Tests.Normalize.DenseLawful
