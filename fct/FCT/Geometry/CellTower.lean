module

public import FCT.Geometry.BaseCell

/-!
# The integral proframed cell of a framed cell

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Constr 3.3.12 and Term 3.3.13.
Iterating `FrCellComplex.exists_base`, a collapsible `n`-framed regular cell `C` with a bottom
element is the top of a **tower of framed regular cells**

  `C = X_n → X_{n-1} → ⋯ → X_1 → X_0 = [0]`

(`FrCellComplex.IsCellTower`, **`FrCellComplex.isCellTower`**).  Each step is a cellular linear
step onto a collapsible framed regular cell with bottom, collapsing exactly the vectors of top
label and keeping the other labels; each step restricts to a linear step `Ici c → Ici (p c)`
between closed cells.  Following these restrictions down the tower restricts the whole integral
to a closed cell (DD Obs 3.3.9, read along the tower).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

namespace FrCellComplex

/-- `C` is the top of a **tower of framed regular cells** (DD Constr 3.3.12): a point for `n = 0`;
otherwise a cellular linear step `p` onto the top `B` of such a tower, collapsing exactly the
vectors of top label, keeping the labels of the others (shifted by `Fin.castSucc`), and restricting
to a linear step on every closed cell. -/
def IsCellTower : (n : ℕ) → FrCellComplex.{u} n → Prop
  | 0, C => Subsingleton C.X ∧ Nonempty C.X
  | n + 1, C => ∃ (B : FrCellComplex.{u} n) (p : C.X → B.X) (h : C.X → ℕ),
      IsLinearStep C.K B.K p h ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
      (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]) (hab' : B.K.IsSimplex ![p a, p b]),
        C.F.lab hab = (B.F.lab hab').castSucc) ∧
      IsCellularMap p ∧ (∃ x₀ : B.X, ∀ w, x₀ ≤ w) ∧
      (∃ hmono : Monotone p, ∀ c : C.X,
        IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
          ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
          (h ∘ Subtype.val)) ∧
      IsCellTower n B

/-- **The integral proframed cell** (DD Constr 3.3.12): every collapsible framed regular cell
with a bottom element is the top of a tower of framed regular cells. -/
theorem isCellTower : ∀ (n : ℕ) (C : FrCellComplex.{u} n), C.IsCollapsible →
    (∃ x₀ : C.X, ∀ y, x₀ ≤ y) → IsCellTower n C
  | 0, C, hC, ⟨x₀, _⟩ => by
    refine ⟨?_, ⟨x₀⟩⟩
    cases hC with
    | point _ hs _ => exact hs
    | step _ _ _ k => exact k.elim0
  | n + 1, C, hC, ⟨x₀, hx₀⟩ => by
    obtain ⟨B, p, h, hL, hlab, hlab', hcell, hbot, hB, hmono, hres⟩ := C.exists_base hC hx₀
    exact ⟨B, p, h, hL, hlab, hlab', hcell, ⟨p x₀, hbot⟩, ⟨hmono, hres⟩,
      isCellTower n B hB ⟨p x₀, hbot⟩⟩

end FrCellComplex

end FCT.Geometry
