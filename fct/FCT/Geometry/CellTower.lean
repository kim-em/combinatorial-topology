module

public import FCT.Geometry.BaseCell

/-!
# The integral proframed cell of a framed cell

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Constr 3.3.12 and Term 3.3.13.
Iterating `FrCellComplex.exists_base`, a collapsible `n`-framed regular cell `C` with a bottom
element is the top of a **tower of framed regular cells**

  `C = X_n → X_{n-1} → ⋯ → X_1 → X_0 = [0]`

(`FrCellComplex.IsCellTower`, **`FrCellComplex.isCellTower`**).  Each step is a step of framed
regular cells (`FrCellComplex.IsCellStep`): a cellular linear step onto a collapsible framed
regular cell with bottom, collapsing exactly the vectors of top label and keeping the other
labels.  Each step restricts to a step of framed regular cells between the closed subcells
`C.subcell c → B.subcell (p c)` (**`FrCellComplex.IsCellStep.subcell`**).  Following these
restrictions down the tower gives the tower of every closed subcell, made of the restricted steps:
DD Obs 3.3.9, the integral of a closed subcell is the restriction of the integral.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

namespace FrCellComplex

/-- The **closed subcell** `Ici c` of a framed regular cell complex, with the restricted
framing: a framed regular cell with bottom `c`. -/
def subcell {n : ℕ} (C : FrCellComplex.{u} n) (c : C.X) : FrCellComplex.{u} n where
  X := Ici c
  plCellular := C.plCellular.Ici c
  K := C.K.induce (Ici c)
  isFace_iff := isFace_induce_iff (fun σ => C.isFace_iff σ) _
  F := C.F.induce (Ici c)
  cell := fun x => by
    let e : Ici x ≃ Ici x.1 :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun u => ⟨⟨u.1, x.2.trans u.2⟩, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine IsCollapsible.of_equiv e (fun _ => Iff.rfl) (fun a b hab hab' => ?_) (C.cell x.1)
    have h₁ := OrdComplex.isSimplex_induce_pair.1 hab
    have h₂ := OrdComplex.isSimplex_induce_pair.1 h₁
    rw [Framing.lab_induce _ _ hab h₁, Framing.lab_induce _ _ h₁ h₂,
      Framing.lab_induce _ _ hab' h₂]

lemma subcell_bot {n : ℕ} (C : FrCellComplex.{u} n) (c : C.X) :
    ∀ y : (C.subcell c).X, (⟨c, le_rfl⟩ : Ici c) ≤ y := fun y => y.2

/-- A **step of framed regular cells** (one step of DD Constr 3.3.12): a cellular linear step
`p : C.X → B.X` onto a framed regular cell with bottom, collapsing exactly the vectors of top
label and keeping the labels of the others (shifted by `Fin.castSucc`). -/
def IsCellStep {n : ℕ} (C : FrCellComplex.{u} (n + 1)) (B : FrCellComplex.{u} n) (p : C.X → B.X)
    (h : C.X → ℕ) : Prop :=
  IsLinearStep C.K B.K p h ∧
    (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]), C.F.lab hab = Fin.last n ↔ p a = p b) ∧
    (∀ ⦃a b : C.X⦄ (hab : C.K.IsSimplex ![a, b]) (hab' : B.K.IsSimplex ![p a, p b]),
      C.F.lab hab = (B.F.lab hab').castSucc) ∧
    IsCellularMap p ∧ ∃ x₀ : B.X, ∀ w, x₀ ≤ w

/-- **Steps of framed regular cells restrict to closed subcells** (DD Obs 3.3.9): if the
restriction of a step `p` to a closed cell `Ici c` is a linear step onto `Ici (p c)`, it is a
step of framed regular cells from `C.subcell c` to `B.subcell (p c)`. -/
theorem IsCellStep.subcell {n : ℕ} {C : FrCellComplex.{u} (n + 1)} {B : FrCellComplex.{u} n}
    {p : C.X → B.X} {h : C.X → ℕ} (hs : IsCellStep C B p h) (hmono : Monotone p) (c : C.X)
    (hres : IsLinearStep (C.K.induce (Ici c)) (B.K.induce (Ici (p c)))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
      (h ∘ Subtype.val)) :
    IsCellStep (C.subcell c) (B.subcell (p c))
      ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
      (h ∘ Subtype.val) := by
  obtain ⟨-, hlab, hlab', hcell, -⟩ := hs
  refine ⟨hres, fun a b hab => ?_, fun a b hab hab' => ?_, ⟨fun x y hxy => hmono hxy,
    fun x => ?_⟩, ⟨⟨p c, le_rfl⟩, fun w => w.2⟩⟩
  · have h₁ := OrdComplex.isSimplex_induce_pair.1 hab
    change (C.F.induce (Ici c)).lab hab = _ ↔ _
    rw [Framing.lab_induce _ _ hab h₁, hlab h₁]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  · have h₁ := OrdComplex.isSimplex_induce_pair.1 hab
    have h₂ := OrdComplex.isSimplex_induce_pair.1 hab'
    change (C.F.induce (Ici c)).lab hab = ((B.F.induce (Ici (p c))).lab hab').castSucc
    rw [Framing.lab_induce _ _ hab h₁, Framing.lab_induce _ _ hab' h₂]
    exact hlab' h₁ h₂
  · apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hmono hy
    · intro w hw
      have hw' : p x.1 ≤ w.1 := hw
      obtain ⟨z, hz, hzw⟩ : w.1 ∈ p '' Ici x.1 := by rw [hcell.2]; exact hw'
      exact ⟨⟨z, x.2.trans hz⟩, hz, Subtype.ext hzw⟩

/-- `C` is the top of a **tower of framed regular cells** (DD Constr 3.3.12): a point for `n = 0`;
otherwise a step of framed regular cells `p` onto the top `B` of such a tower, which restricts on
every closed subcell `C.subcell c` to a step of framed regular cells onto `B.subcell (p c)`.
Following these restrictions down the tower gives the **restricted tower** of every closed
subcell, whose steps are named: at each level the restriction of the step of the level above
(DD Obs 3.3.9). -/
def IsCellTower : (n : ℕ) → FrCellComplex.{u} n → Prop
  | 0, C => Subsingleton C.X ∧ Nonempty C.X
  | n + 1, C => ∃ (B : FrCellComplex.{u} n) (p : C.X → B.X) (h : C.X → ℕ),
      IsCellStep C B p h ∧
      (∃ hmono : Monotone p, ∀ c : C.X,
        IsCellStep (C.subcell c) (B.subcell (p c))
          ((show MapsTo p (Ici c) (Ici (p c)) from fun _ hx => hmono hx).restrict p _ _)
          (h ∘ Subtype.val)) ∧
      IsCellTower n B

/-- **The integral proframed cell** (DD Constr 3.3.12 with Obs 3.3.9): every collapsible framed
regular cell with a bottom element is the top of a tower of framed regular cells, whose steps
restrict to steps of framed regular cells between closed subcells. -/
theorem isCellTower : ∀ (n : ℕ) (C : FrCellComplex.{u} n), C.IsCollapsible →
    (∃ x₀ : C.X, ∀ y, x₀ ≤ y) → IsCellTower n C
  | 0, C, hC, ⟨x₀, _⟩ => by
    refine ⟨?_, ⟨x₀⟩⟩
    cases hC with
    | point _ hs _ => exact hs
    | step _ _ _ k => exact k.elim0
  | n + 1, C, hC, ⟨x₀, hx₀⟩ => by
    obtain ⟨B, p, h, hL, hlab, hlab', hcell, hbot, hB, hmono, hres⟩ := C.exists_base hC hx₀
    have hs : IsCellStep C B p h := ⟨hL, hlab, hlab', hcell, ⟨p x₀, hbot⟩⟩
    exact ⟨B, p, h, hs, ⟨hmono, fun c => hs.subcell hmono c (hres c)⟩,
      isCellTower n B hB ⟨p x₀, hbot⟩⟩

/-- The closed subcells of a collapsible framed regular cell complex are collapsible. -/
lemma subcell_isCollapsible {n : ℕ} (C : FrCellComplex.{u} n) (c : C.X) :
    (C.subcell c).IsCollapsible := C.cell c

end FrCellComplex

end FCT.Geometry
