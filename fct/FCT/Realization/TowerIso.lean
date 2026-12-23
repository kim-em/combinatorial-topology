module

public import FCT.Truss.Tower

/-!
# Isomorphisms of truss towers

An **isomorphism of 1-truss bundles over an isomorphism of bases** `α : B ≃o B'` is an order
isomorphism of total posets over `α` preserving the frame order of each fibre and dimensions
(`FCT.Truss.Bundle.IsoOver`); an **isomorphism of towers** over `α` is one at the bottom stage
together with an isomorphism of the upper towers over it (`FCT.Truss.Tower.Iso`).  These state the
comparison of the entrance path truss with towers of trusses (FCT/Realization/CMsh.lean,
FCT/Realization/Pullback.lean; `docs/ReferenceResults.md` row DD6).
-/

@[expose] public section

namespace FCT.Truss

universe u u'

namespace Bundle

variable {B E : Type u} [PartialOrder B] [PartialOrder E] {B' E' : Type u'} [PartialOrder B']
  [PartialOrder E']

/-- An **isomorphism of 1-truss bundles** over an isomorphism of bases: an order isomorphism of
total posets over it, preserving the frame order in each fibre and dimensions. -/
structure IsoOver (p : Bundle B E) (p' : Bundle B' E') (α : B ≃o B') where
  /-- The isomorphism of total posets. -/
  toOrderIso : E ≃o E'
  proj_apply : ∀ e, p'.proj (toOrderIso e) = α (p.proj e)
  frame_iff : ∀ {b : B} (s t : {e : E // p.proj e = b}),
    (p'.fibre (α b)).FLE ⟨toOrderIso s.1, by rw [proj_apply, s.2]⟩
      ⟨toOrderIso t.1, by rw [proj_apply, t.2]⟩ ↔ (p.fibre b).FLE s t
  dim_eq : ∀ e, p'.dim (toOrderIso e) = p.dim e

end Bundle

/-- An **isomorphism of towers** over an isomorphism of bases: an isomorphism of the bottom
bundles over it, and an isomorphism of the upper towers over that. -/
def Tower.Iso : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → Tower n B → Tower n B' →
    (B ≃o B') → Type (max u u')
  | 0, _, _, _, _, _ => PUnit
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, α => Σ c : p.IsoOver p' α, Tower.Iso t t' c.toOrderIso

end FCT.Truss
