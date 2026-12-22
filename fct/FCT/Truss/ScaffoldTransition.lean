module

public import FCT.Truss.Scaffold

/-!
# Transition of sections to faces of the base simplex

For a 1-truss bundle `p` over the simplex `[m]` and a monotone map `G : [l] → [m]` (a face of the
simplex when `G` is injective), the bundle `p.restrictBase G` over `[l]` has fibre over `i` the
fibre of `p` over `G i`.  A section of `p` restricts to a section of `p.restrictBase G`, monotonically
for the scaffold order, and the restriction of the bottom (top) section is the bottom (top)
section: **the transition functors preserve endpoints** (Dorn–Douglas, *Framed combinatorial
topology*, Obs 2.2.38 (2) and Constr 2.2.37, on sections; `docs/ReferenceResults.md` row
`BU10`).

## Main declarations

* `Bundle.restrictBase p G`, the bundle over `[l]` (the pullback of `p` along `G`, stated here for
  a total poset in any universe).
* `Bundle.Section.restrict`, `Section.restrict_fLE` (monotone for the scaffold order).
* **`Bundle.restrict_botSection`**, **`Bundle.restrict_topSection`**.
-/

@[expose] public section

namespace FCT.Truss

open Finset

universe u

namespace Bundle

variable {m l : ℕ} {E : Type u} [PartialOrder E] (p : Bundle (Fin (m + 1)) E)
  (G : Fin (l + 1) →o Fin (m + 1))

/-- The total poset of the restriction: pairs `(i, e)` with `G i = p e`. -/
abbrev RestrictTotal : Type u := {z : Fin (l + 1) × E // G z.1 = p.proj z.2}

/-- The fibre of the restriction over `i` is the fibre of `p` over `G i`. -/
def restrictFibreIso (i : Fin (l + 1)) :
    {z : RestrictTotal p G // z.1.1 = i} ≃o {e : E // p.proj e = G i} where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg G z.2)⟩
  invFun a := ⟨⟨(i, a.1), a.2.symm⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨y, e⟩, h⟩, rfl⟩ ⟨⟨⟨y', e'⟩, h'⟩, hy⟩
    obtain rfl : y' = y := hy
    exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩

/-- **The restriction of a bundle over `[m]` along `G : [l] → [m]`.** -/
def restrictBase : Bundle (Fin (l + 1)) (RestrictTotal p G) where
  proj := ⟨fun z => z.1.1, fun _ _ h => h.1⟩
  fibre i := (p.fibre (G i)).ofOrderIso (restrictFibreIso p G i)
  arrow {i j} h := by
    refine ((p.arrow (G.monotone h)).comap (restrictFibreIso p G i)
      (restrictFibreIso p G j)).congr ?_
    rintro ⟨⟨⟨_, a⟩, ha⟩, rfl⟩ ⟨⟨⟨_, b⟩, hb⟩, rfl⟩
    exact ⟨fun r => ⟨h, r⟩, fun r => r.2⟩

variable {p G}

/-- The restriction of a section to the face `G`. -/
def Section.restrict (K : p.Section) : (p.restrictBase G).Section where
  val i := ⟨(i, K.val (G i)), (K.proj_val (G i)).symm⟩
  proj_val _ := rfl
  mono _ _ h := ⟨h, K.mono (G.monotone h)⟩

lemma Section.restrict_pt (K : p.Section) (i : Fin (l + 1)) :
    restrictFibreIso p G i ((K.restrict (G := G)).pt i) = K.pt (G i) := rfl

/-- Restriction is monotone for the scaffold order (the pointwise frame order). -/
theorem Section.restrict_fLE {K K' : p.Section} (h : K.FLE K') :
    (K.restrict (G := G)).FLE (K'.restrict (G := G)) := fun i => h (G i)

/-- A section whose points are frame-first is the bottom section. -/
lemma Section.eq_botSection {K : p.Section} (h : ∀ i t, (p.fibre i).FLE (K.pt i) t) :
    K = p.botSection :=
  eq_botSection_of_norm_eq_zero (sum_eq_zero fun i _ => OneTrussStr.hght_eq_zero (h i))

/-- A section whose points are frame-last is the top section. -/
lemma Section.eq_topSection {K : p.Section} (h : ∀ i t, (p.fibre i).FLE t (K.pt i)) :
    K = p.topSection :=
  norm_injective (le_antisymm (norm_le_topSection K)
    (norm_le_norm_of_fLE fun i => h i _))

/-- **Transition preserves the bottom section** (DD Obs 2.2.38 (2)). -/
theorem restrict_botSection :
    (p.botSection.restrict (G := G)) = (p.restrictBase G).botSection :=
  Section.eq_botSection fun i t => by
    change (p.fibre (G i)).FLE (p.botSection.pt (G i)) (restrictFibreIso p G i t)
    exact (p.fibre (G i)).exists_fMin.choose_spec _

/-- **Transition preserves the top section** (DD Obs 2.2.38 (2)). -/
theorem restrict_topSection :
    (p.topSection.restrict (G := G)) = (p.restrictBase G).topSection :=
  Section.eq_topSection fun i t => by
    change (p.fibre (G i)).FLE (restrictFibreIso p G i t) (p.topSection.pt (G i))
    exact (p.fibre (G i)).exists_fMax.choose_spec _

end Bundle

end FCT.Truss
