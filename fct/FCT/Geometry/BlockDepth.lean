module

public import FCT.Geometry.Blocks
public import FCT.Geometry.ClosedBundle
public import FCT.Truss.CoarseningTermination

/-!
# The depth of an element of a closed tower

In a 1-truss bundle with closed fibres, singular elements are only below singular elements, and
the depth (`Order.coheight`) of an element is the depth of its projection plus its dimension
(**`Bundle.coheight_eq`**).  Iterating along a fibrewise closed tower, the depth of an element is
the depth of its image in the base plus the total dimension of its dimension signature
(**`STower.coheight_eq`**).  For a block over a one-point base this is DD Obs 2.3.78: the depth
`m` of an `m`-block is the number of levels at which the initial element is regular
(**`STower.IsMBlock.eq_totalDim`**).

## Main declarations

* **`Bundle.coheight_eq`**, **`STower.coheight_eq`**, **`STower.IsMBlock.eq_totalDim`**.

The proof is a downward well-founded induction on the finite total poset, through
`Order.coheight_eq_iSup_gt_coheight`: the upper bound by the two kinds of covers (a fibre step from
a regular to a singular element, or a strict step in the base), the lower bound by singular lifts
(`Bundle.existsUnique_sing_lift`) and the singular frame neighbours of a regular element.
-/

@[expose] public section

namespace FCT.Truss

universe u

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

/-- A strict relation inside a fibre goes from a regular to a singular element. -/
lemma dim_of_lt_of_proj_eq {x e : E} (h : x < e) (hp : p.proj x = p.proj e) :
    p.dim x = 1 ∧ p.dim e = 0 := by
  have h' : (⟨x, hp⟩ : {a : E // p.proj a = p.proj e}) < ⟨e, rfl⟩ := h
  have := (p.fibre (p.proj e)).dim_of_lt h'
  exact ⟨(p.dim_coe_fibre ⟨x, hp⟩).trans this.1, (p.dim_coe_fibre ⟨e, rfl⟩).trans this.2⟩

/-- A strict relation out of a singular element moves strictly in the base. -/
lemma proj_lt_of_lt {x e : E} (hx : p.dim x = 0) (h : x < e) : p.proj x < p.proj e :=
  lt_of_le_of_ne (p.proj.monotone h.le) fun hp => by
    have := (p.dim_of_lt_of_proj_eq h hp).1
    rw [hx] at this
    exact absurd this (by decide)

/-- A regular element of a closed fibre is below a singular element of the same fibre. -/
lemma exists_sing_gt (hp : ∀ y, (p.fibre y).IsClosed) {x : E} (hx : p.dim x = 1) :
    ∃ e, x < e ∧ p.proj e = p.proj x ∧ p.dim e = 0 := by
  let X := p.fibre (p.proj x)
  have hx' : X.dim ⟨x, rfl⟩ = 1 := (p.dim_coe_fibre ⟨x, rfl⟩).symm.trans hx
  obtain ⟨-, ⟨b', hb'⟩⟩ := hp _ _ hx'
  obtain ⟨c', hc', -⟩ := X.exists_fCov_of_fLT hb'
  have h₂ : (⟨x, rfl⟩ : {a // p.proj a = p.proj x}) < c' :=
    OneTrussStr.lt_of_fAdj_of_dim_eq_one (Or.inl hc') hx'
  exact ⟨c'.1, h₂, c'.2, (p.dim_coe_fibre c').trans (X.dim_of_lt h₂).2⟩

/-- **The depth of an element of a closed-fibre bundle** is the depth of its projection plus its
dimension. -/
theorem coheight_eq [Finite E] (hp : ∀ y, (p.fibre y).IsClosed) (x : E) :
    Order.coheight x = Order.coheight (p.proj x) + ((p.dim x : ℕ) : ℕ∞) := by
  induction x using WellFoundedGT.induction with
  | _ x ih =>
  rw [Order.coheight_eq_iSup_gt_coheight x]
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim x) with hx | hx
  · rw [hx]
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero]
    refine le_antisymm (iSup₂_le fun e hxe => ?_) ?_
    · rw [ih e hxe, p.dim_eq_zero_of_le hp hx hxe.le]
      simpa using Order.coheight_add_one_le (p.proj_lt_of_lt hx hxe)
    · rw [Order.coheight_eq_iSup_gt_coheight (p.proj x)]
      refine iSup₂_le fun y hy => ?_
      obtain ⟨e, ⟨he, hd, hle⟩, -⟩ := p.existsUnique_sing_lift hx hy.le
      have hxe : x < e := lt_of_le_of_ne hle fun h => by subst h; exact lt_irrefl _ (he ▸ hy)
      refine le_iSup₂_of_le e hxe ?_
      rw [ih e hxe, hd, he]
      simp
  · rw [hx]
    simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
    refine le_antisymm (iSup₂_le fun e hxe => ?_) ?_
    · rw [ih e hxe]
      by_cases hpe : p.proj x = p.proj e
      · rw [← hpe, (p.dim_of_lt_of_proj_eq hxe hpe).2]
        simp
      · have hlt : p.proj x < p.proj e := lt_of_le_of_ne (p.proj.monotone hxe.le) hpe
        have h₁ := Order.coheight_add_one_le hlt
        have h₂ : ((p.dim e : ℕ) : ℕ∞) ≤ 1 := by
          have := (p.dim e).isLt
          exact_mod_cast Nat.lt_succ_iff.1 this
        calc Order.coheight (p.proj e) + ((p.dim e : ℕ) : ℕ∞) + 1
            ≤ Order.coheight (p.proj e) + 1 + 1 := by gcongr
          _ ≤ Order.coheight (p.proj x) + 1 := by gcongr
    · obtain ⟨e, hxe, he, hd⟩ := p.exists_sing_gt hp hx
      refine le_iSup₂_of_le e hxe ?_
      rw [ih e hxe, he, hd]
      simp

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **The depth of an element of a fibrewise closed tower** is the depth of its image in the base
plus the total dimension of its dimension signature. -/
theorem coheight_eq [Finite B] : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) →
    T.IsFibClosed → ∀ x : F,
    Order.coheight x = Order.coheight (T.proj x) + (totalDim (T.dimSig x) : ℕ∞)
  | _, _, base, _, x => by simp [totalDim]
  | _, _, snoc T p, hT, x => by
    have := finite_top (snoc T p)
    rw [p.coheight_eq hT.2 x, coheight_eq T hT.1 (p.proj x), dimSig_snoc]
    simp only [totalDim, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add,
      add_assoc]
    rfl

/-- **The depth of a block is the sum of the dimensions of its initial element** (DD
Obs 2.3.78): over a one-point base, an `m`-block has `m` equal to the number of levels at which
the projection of its initial element is regular. -/
theorem IsMBlock.eq_totalDim [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}
    {T : STower B n F} {m : ℕ} (h : T.IsMBlock m) {x : F} (hx : ∀ y, x ≤ y) :
    m = totalDim (T.dimSig x) := by
  obtain ⟨hT, x₀, hx₀, hm⟩ := h
  have e : x₀ = x := le_antisymm (hx₀ x) (hx x₀)
  subst e
  have hB : Order.coheight (T.proj x₀) = 0 :=
    Order.coheight_eq_zero.2 fun b _ => (Subsingleton.elim _ _ : b = _).le
  have := coheight_eq T hT x₀
  rw [hm, hB, zero_add] at this
  exact_mod_cast this

end STower

end FCT.Truss
