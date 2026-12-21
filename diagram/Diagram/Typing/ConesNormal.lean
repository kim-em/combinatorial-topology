module

public import Diagram.Typing.Typed

/-!
# Diagram.Typing.ConesNormal — atomic cones that are their own normal forms

`ConesNormal P`: every atomic cone of `P` is checked against the full signature, decodes, and
is its own normal form. A presentation whose generator boundaries contain weak units has
atomic cones that are not normal; a typed point then matches the normal form of the cone, not
the cone itself. `conesNormal?` decides the condition (`conesNormal?_sound`), with the fast
decoder and normaliser, so the kernel can evaluate it on concrete presentations.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal

/-- **Atomic cones are normal**: checked, decodable, and their own normal forms. -/
def ConesNormal (P : CheckedPres) : Prop :=
  ∀ (g : Gen) (n : Nat) (cg : Diag n), coneOf P g = some ⟨n, cg⟩ →
    cg.check P.sig = .ok () ∧ ∃ G, decD P.sig n cg = some G ∧ nf P.sig n G = G

/-- One cone is checked and normal. -/
def coneNormal? (sig : Signature) : Option (Σ n, Diag n) → Bool
  | some ⟨n, cg⟩ => isOk (cg.check sig) && match decDF sig n cg with
    | some G => (eqOpsF sig n).eqO (nfF sig n G) G
    | none => false
  | none => true

/-- **The decision procedure for `ConesNormal`.** -/
def conesNormal? (P : CheckedPres) : Bool := P.cones.all (coneNormal? P.sig)

theorem conesNormal?_sound {P : CheckedPres} (h : conesNormal? P = true) : ConesNormal P := by
  intro g n cg hc
  unfold coneOf at hc
  split at hc
  · rename_i c hgc
    split at hc
    · obtain rfl := Option.some.inj hc
      have hmem : some ⟨n, cg⟩ ∈ P.cones := List.mem_of_getElem? hgc
      have := List.all_eq_true.mp h _ hmem
      simp only [coneNormal?, Bool.and_eq_true, decDF_eq, eqOpsF_eq, nfF_eq] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨?_, ?_⟩
      · revert h1; cases cg.check P.sig <;> simp [isOk]
      · revert h2
        rcases decD P.sig n cg with _ | G
        · simp
        · intro h2
          exact ⟨G, rfl, ((eqOps_sound P.sig n).1 _ _).mp h2⟩
    · cases hc
  · cases hc

end Diagram.Typing
