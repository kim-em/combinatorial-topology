module

public import FCT.Truss.Bordism

/-!
# Concordances are not diposet bundle maps (PLAN B1, row BU5)

PLAN B1 asks to compare concordances (DD's 1-truss bundle bordisms, Def. 2.1.96) with
Dorn–Douglas's 1-truss bundle maps (DD Def. 2.1.87: diposet maps of total posets over a base
map), on the actual
subcategory, or to exhibit the mismatch.  Over the point base, a concordance of 1-truss bundles
is a bordism of fibres (`TrsConc₁.equivalence`, hom sets intrinsic), and a base-preserving bundle
map is a 1-truss map of fibres (`OneTrussStr.Hom`, DD Def. 2.1.16).  These differ in both
directions, already between the open 1-trusses `Open 1 = 𝕋(3, 1)` and `Open 0 = 𝕋(1, 1)`:

* covariantly: there is no bordism `Open 1 ⇸ Open 0` (`isEmpty_bordism_open_one_zero`) but there
  is a regular 1-truss map `Open 1 → Open 0` (`collapseOpen`);
* contravariantly, even for regular maps: there is still no bordism `Open 1 ⇸ Open 0`, but two
  distinct regular maps `Open 0 → Open 1`, `r₀ ↦ r₀` and `r₀ ↦ r₁` (`pickReg`).

So `bordism_ne_trussMap`: no correspondence between concordances and (regular) bundle maps holds
on all maps.  Both maps `pickReg` fail to preserve endpoints (`r₀` is both endpoints of `Open 0`);
the comparison on the subcategory where it holds (regular, singular-bijective maps, which on
open fibres are the endpoint-preserving ones, against bordisms with injective singular function)
is `FCT.Truss.CofunctorialBordism`.
-/

@[expose] public section

namespace FCT.Truss

open Coord

/-- There is no bordism `Open 1 ⇸ Open 0`. -/
theorem isEmpty_bordism_open_one_zero : IsEmpty (Bordism (str 3 1) (str 1 1)) :=
  ⟨fun B => not_isBordism_point_disappears B.rel B.isBordism⟩

/-- The regular map `Open 0 → Open 1` picking the regular element `r_i`, `i ∈ {0, 1}`. -/
def pickReg (i : Fin 2) : OneTrussStr.Hom (str 1 1) (str 3 1) where
  toFun _ := ⟨⟨2 * i.val, by omega⟩⟩
  face_mono _ _ _ := le_rfl
  frame_mono _ _ _ := le_refl (α := ℕ) _

theorem pickReg_isRegular (i : Fin 2) : (pickReg i).IsRegular := by
  intro _ _
  show (str 3 1).dim ⟨⟨2 * i.val, _⟩⟩ = 1
  rw [str_dim, dim_eq_one_iff]
  unfold IsReg
  simp only [Fin.val_one]
  omega

/-- **Concordances over a point are not bundle maps, in either direction.** -/
theorem bordism_ne_trussMap :
    IsEmpty (Bordism (str 3 1) (str 1 1)) ∧ collapseOpen.IsRegular ∧
      (pickReg 0).IsRegular ∧ (pickReg 1).IsRegular ∧
      (pickReg 0).toFun ≠ (pickReg 1).toFun :=
  ⟨isEmpty_bordism_open_one_zero, fun _ _ => rfl, pickReg_isRegular 0, pickReg_isRegular 1,
    fun h => absurd (congrFun h ⟨0⟩) (by decide)⟩

end FCT.Truss
