module

public import Diagram.Typing.PointDec

/-!
# Diagram.Typing.Degen — local typing is invariant under degeneracies

The permitted degeneracies are N3's: `((labOps sig).iter n).Deg`. They insert identity levels
(weak units) at every depth, since the units of the rigid label level are identities.

* `labOps_correct`, `labOps_units`: N3's correctness and trivial units for the label level.
* `nf_deg`: the normal form is invariant under a degeneracy, `nf (tgt δ) = nf (src δ)`.
* `sidesD`, `LocalTypedD`: the typing predicate on a dense diagram, and `localTyped_iff_D`:
  for a code that decodes to `D`, `LocalTyped P m d ↔ LocalTypedD P m D`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-! ## The normal form is invariant under degeneracies -/

theorem labOps_isId (f : (labLevel sig).Mor) (hf : (labLevel sig).MorOK f) :
    decide ((f : LMor).1 = (f : LMor).2.2) = true ↔ f = (labLevel sig).id ((labLevel sig).src f) := by
  obtain ⟨a, l, b⟩ := f
  simp only [decide_eq_true_eq]
  constructor
  · rintro rfl
    have : l = none := ((morOK_id (sig := sig) (f := (a, l, a)) rfl).mp hf).1
    subst this; rfl
  · intro h; cases h; rfl

theorem labOps_correct (hL : LabelLawful sig) (n : Nat) : ((labOps sig).iter n).Correct :=
  NormOps.Correct.iter (lawful_labLevel hL)
    (NormOps.rigidBase_correct (lawful_labLevel hL) _ labOps_isId) n

theorem labOps_units (hL : LabelLawful sig) (n : Nat) : ((labOps sig).iter n).UnitsTrivial :=
  NormOps.UnitsTrivial.iter (lawful_labLevel hL)
    (rigidBase_units _ labOps_isId) n

/-- **The normal form is invariant under a degeneracy.** -/
theorem nf_deg (hL : LabelLawful sig) (n : Nat) {δ : (LL sig n).Mor}
    (hδ : ((labOps sig).iter n).Deg δ) :
    nf sig n ((LL sig n).tgt δ) = nf sig n ((LL sig n).src δ) := by
  have hLL := (lawful_labLevel hL).iter n
  have hO := labOps_correct hL n
  have e := norm_comp_deg_eq hLL hO (labOps_units hL n) hδ (S₀ := []) (by intro f hf; cases hf)
  simp only [List.map_nil] at e
  have hN : (LL sig n).ObjOK ((LL sig n).src δ) := hLL.src_ok _ (hO.deg_ok _ hδ)
  unfold nf
  rw [e, hLL.src_comp _ _ (hO.norm_tgt _ _ hN (by intro f hf; cases hf))]

/-- Normal forms agree along a zigzag of degeneracies: the relation they generate. -/
theorem nf_deg' (hL : LabelLawful sig) (n : Nat) {δ : (LL sig n).Mor}
    (hδ : ((labOps sig).iter n).Deg δ) {X Y : (LL sig n).Obj} (hX : (LL sig n).src δ = X)
    (hY : (LL sig n).tgt δ = Y) : nf sig n X = nf sig n Y := by
  subst hX hY; exact (nf_deg hL n hδ).symm

/-! ## The predicate on dense diagrams -/

/-- The two sides compared at a point of a dense diagram. -/
def sidesD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) :
    Option ((LL P.sig m).Obj × (LL P.sig m).Obj) := do
  let c ← labD P.sig m D p
  let ⟨k, cg⟩ ← coneOf P c.gen
  let G ← decD P.sig k cg
  let G' ← idTo P.sig k m G
  let e ← (NbOps.iter (labLevel P.sig) m).nbhd D p
  let N ← (NbOps.iter (labLevel P.sig) m).restrict D e
  pure (N, G')

/-- The local typing condition at a point of a dense diagram. -/
def PointTypedD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) (p : List Height) : Prop :=
  (∃ c, labD P.sig m D p = some c ∧ c.ori = .pos) ∧
  ∃ N G, sidesD P m D p = some (N, G) ∧ nf P.sig m N = nf P.sig m G

/-- Local typing of a dense diagram: every point of `𝒢ᵐ(D)` is typed. -/
def LocalTypedD (P : CheckedPres) (m : Nat) (D : (LL P.sig m).Obj) : Prop :=
  ∀ p, (PtOps.iter (labLevel P.sig) m).le D p p → PointTypedD P m D p

theorem sides_eq_sidesD (P : CheckedPres) (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) (p : List Height) : sides P m d p = sidesD P m D p := by
  unfold sides sidesD
  rw [labelAt_eq_labD m hD, hD]
  rfl

/-- **The code predicate is the dense predicate of the decoding.** -/
theorem localTyped_iff_D (P : CheckedPres) (m : Nat) {d : Diag m} {D : (LL P.sig m).Obj}
    (hD : decD P.sig m d = some D) : LocalTyped P m d ↔ LocalTypedD P m D := by
  rw [localTyped_iff_dense P m hD]
  unfold LocalTypedD PointTypedD
  simp only [sides_eq_sidesD P m hD]

end Diagram.Typing
