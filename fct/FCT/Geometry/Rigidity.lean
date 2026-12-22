module

public import FCT.Truss.Endpoints
public import FCT.Geometry.IntervalCompletion

/-!
# Rigidity of natural transformations between 1-truss maps

A natural transformation between two 1-truss maps `F G : X → Y`, read as functors of face
posets, is a pointwise inequality `F a ≤ G a`.  DD Lemma 2.3.72: in the following cases it is an
identity, that is `F = G`.

* **`Hom.eq_of_le_of_isOpen`**: `X` open, `F` and `G` regular (only `G` is used).
* **`Hom.eq_of_le_of_isClosed`**: `X` closed, `F` and `G` singular (only `F` is used).
* `Hom.eq_of_le_of_isBalanced`: `F` and `G` balanced (only `F` singular and `G` regular are used).

The proofs follow DD: the values on one kind of element agree because there are no arrows
between them, and the values on the other kind are pinned by their two frame neighbours.
-/

@[expose] public section

namespace FCT.Truss

universe u v

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {S : Type v} [PartialOrder S]
  {X : OneTrussStr T} {Y : OneTrussStr S}

lemma dim_eq_one_of_fAdj_of_dim_eq_zero {a b : T} (h : X.FAdj a b) (hb : X.dim b = 0) :
    X.dim a = 1 :=
  dim_eq_one_of_ne_zero fun ha => X.dim_ne_of_fAdj h (ha.trans hb.symm)

lemma dim_eq_zero_of_fAdj_of_dim_eq_one {a b : T} (h : X.FAdj a b) (hb : X.dim b = 1) :
    X.dim a = 0 := by
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · exact ha
  · exact absurd (ha.trans hb.symm) (X.dim_ne_of_fAdj h)

namespace Hom

/-- **Rigidity, open case** (DD Lemma 2.3.72): between regular maps out of an open 1-truss, every
natural transformation is an identity. -/
theorem eq_of_le_of_isOpen (hX : X.IsOpen) {F G : Hom X Y} (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  have hreg : ∀ a, X.dim a = 1 → F.toFun a = G.toFun a := fun a ha =>
    Y.eq_of_le_of_dim_eq_one (h a) (hG a ha)
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hX b hb
    obtain ⟨a₁, ha₁, -⟩ := X.exists_fCov_of_fLT' hc
    obtain ⟨a₂, ha₂, -⟩ := X.exists_fCov_of_fLT hd
    have d₁ := dim_eq_one_of_fAdj_of_dim_eq_zero (Or.inl ha₁) hb
    have d₂ := dim_eq_one_of_fAdj_of_dim_eq_zero (Or.inr ha₂) hb
    have l₁ : a₁ < b := X.lt_of_fAdj_of_dim_eq_one (Or.inl ha₁) d₁
    have l₂ : a₂ < b := X.lt_of_fAdj_of_dim_eq_one (Or.inr ha₂) d₂
    by_contra hne
    have hFb := (Y.dim_of_lt (lt_of_le_of_ne (h b) hne)).1
    have e₁ := Y.eq_of_le_of_dim_eq_one (F.face_mono l₁.le) hFb
    have e₂ := Y.eq_of_le_of_dim_eq_one (F.face_mono l₂.le) hFb
    have f₁ := G.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov ha₁))
    have f₂ := G.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov ha₂))
    rw [← hreg a₁ d₁, e₁] at f₁
    rw [← hreg a₂ d₂, e₂] at f₂
    exact hne (Y.fLE_antisymm' f₁ f₂)
  · exact hreg b hb

/-- **Rigidity, closed case** (DD Lemma 2.3.72): between singular maps out of a closed 1-truss,
every natural transformation is an identity. -/
theorem eq_of_le_of_isClosed (hX : X.IsClosed) {F G : Hom X Y} (hF : F.IsSingular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  have hsing : ∀ a, X.dim a = 0 → F.toFun a = G.toFun a := fun a ha =>
    Y.eq_of_le_of_dim_eq_zero (h a) (hF a ha)
  funext b
  rcases fin2_eq_zero_or_one (X.dim b) with hb | hb
  · exact hsing b hb
  · obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hX b hb
    obtain ⟨s₁, hs₁, -⟩ := X.exists_fCov_of_fLT' hc
    obtain ⟨s₂, hs₂, -⟩ := X.exists_fCov_of_fLT hd
    have d₁ := dim_eq_zero_of_fAdj_of_dim_eq_one (Or.inl hs₁) hb
    have d₂ := dim_eq_zero_of_fAdj_of_dim_eq_one (Or.inr hs₂) hb
    have l₁ : b < s₁ := X.lt_of_fAdj_of_dim_eq_one (Or.inr hs₁) hb
    have l₂ : b < s₂ := X.lt_of_fAdj_of_dim_eq_one (Or.inl hs₂) hb
    by_contra hne
    have hGb := (Y.dim_of_lt (lt_of_le_of_ne (h b) hne)).2
    have e₁ := Y.eq_of_le_of_dim_eq_zero (G.face_mono l₁.le) hGb
    have e₂ := Y.eq_of_le_of_dim_eq_zero (G.face_mono l₂.le) hGb
    have f₁ := F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hs₁))
    have f₂ := F.frame_mono (X.fLE_of_fLT (X.fLT_of_fCov hs₂))
    rw [hsing s₁ d₁, ← e₁] at f₁
    rw [hsing s₂ d₂, ← e₂] at f₂
    exact hne (Y.fLE_antisymm' f₂ f₁)

/-- **Rigidity, balanced case** (DD Lemma 2.3.72). -/
theorem eq_of_le_of_isBalanced {F G : Hom X Y} (hF : F.IsSingular) (hG : G.IsRegular)
    (h : ∀ a, F.toFun a ≤ G.toFun a) : F.toFun = G.toFun := by
  funext a
  rcases fin2_eq_zero_or_one (X.dim a) with ha | ha
  · exact Y.eq_of_le_of_dim_eq_zero (h a) (hF a ha)
  · exact Y.eq_of_le_of_dim_eq_one (h a) (hG a ha)

end Hom

end OneTrussStr

end FCT.Truss
