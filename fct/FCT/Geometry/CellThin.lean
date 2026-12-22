module

public import FCT.Geometry.FramedCells
public import FCT.Geometry.SphereThin
public import FCT.Geometry.ThinShellable

/-!
# PL cellular posets are thin

In a PL cellular poset `X` (DD Def 1.3.18, `IsPLCellular`) the strict upper closure `Ioi x` of
every element realizes to a standard PL sphere, so the chains of `Ioi x` form a pseudomanifold
(`IsPLCellular.chainPseudomanifold`, from `chainPseudomanifold_of_standardSpherePair`): the order
complex of the boundary of every cell is pure, and each of its ridges lies in exactly two facets.
In particular every interval of length two in `X` is a diamond (`IsPLCellular.isThinInterior`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {X : Type*} [PartialOrder X]

/-- **The boundary of a PL cell is a pseudomanifold**: in a finite PL cellular poset the chains
of `Ioi x` form a pseudomanifold. -/
theorem IsPLCellular.chainPseudomanifold [Finite X] (h : IsPLCellular X) (x : X) :
    ∃ r, ChainPseudomanifold (Ioi x) r := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨r, hr⟩ := h x
  exact ⟨r, chainPseudomanifold_of_standardSpherePair hr⟩

/-- **PL cellular posets are thin**: every interval of length two has four elements. -/
theorem IsPLCellular.isThinInterior [Finite X] (h : IsPLCellular X) : IsThinInterior X := by
  rintro x z ⟨y, hxy, hyz⟩
  obtain ⟨r, hr⟩ := h.chainPseudomanifold x
  have h2 := hr.ncard_Ioo hxy hyz
  have hxz : x < z := hxy.lt.trans hyz.lt
  have hI : Icc x z = insert x (insert z (Ioo x z)) := by
    ext v
    simp only [mem_Icc, mem_insert_iff, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact Or.inl rfl
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hxz.le⟩
      · exact ⟨hxz.le, le_rfl⟩
      · exact ⟨h1.le, h2.le⟩
  rw [Nat.card_coe_set_eq, hI, ncard_insert_of_notMem, ncard_insert_of_notMem, h2]
  · exact fun hz => lt_irrefl _ hz.2
  · rintro (e | hx)
    · exact hxz.ne e
    · exact lt_irrefl _ hx.1

end FCT.Geometry
