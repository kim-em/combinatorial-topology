module

public import FCT.Tangle.GlobularLocal

/-!
# Local braces of raw globular towers (Wei's thesis Thm 4.31)

The local brace of a cell is a lower sub-tower of the tower: its inclusion is a lower embedding
over the inclusion of the principal down-set of the base (`STower.isLowerEmbOver_localBraceOver`).

## Main declarations

* `Bundle.restrictIncl`, `Bundle.isLowerEmb_restrictIncl`.
* **`STower.isLowerEmbOver_localBraceOver`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (p : Bundle E F) (x : F)

/-- **The inclusion of the restriction** of a bundle to a principal down-set. -/
def restrictIncl : HomOver (p.restrict x) p (OrderHom.iicVal (p.proj x)) :=
  ⟨OrderHom.iicVal x, fun _ => rfl, fun _ _ _ h => h⟩

/-- The inclusion of the restriction is a lower embedding. -/
theorem isLowerEmb_restrictIncl : (p.restrictIncl x).IsLowerEmb where
  le_of_le _ _ h := h
  isLowerSet := by
    rintro _ b hb ⟨a, rfl⟩
    exact ⟨⟨b, hb.trans a.2⟩, rfl⟩
  dim_eq _ := rfl

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **Local braces are lower sub-towers**: the inclusion of the local brace of `x` is a lower
embedding over the inclusion of the principal down-set of the base. -/
theorem isLowerEmbOver_localBraceOver : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F)
    (b : B) (hb : T.proj x = b),
    (T.localBraceOver x b hb).IsLowerEmbOver T (OrderHom.iicVal b) (OrderHom.iicVal x)
  | 0, _, base, x, _, rfl => by
    refine ⟨rfl, fun _ _ h => h, ?_⟩
    rintro _ c hc ⟨a, rfl⟩
    exact ⟨⟨c, hc.trans a.2⟩, rfl⟩
  | _ + 1, _, snoc T p, x, b, hb =>
    ⟨OrderHom.iicVal (p.proj x), isLowerEmbOver_localBraceOver T (p.proj x) b hb,
      p.restrictIncl x, rfl, p.isLowerEmb_restrictIncl x⟩

end STower

end FCT.Truss
