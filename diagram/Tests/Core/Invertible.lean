import Diagram.Typing.Orient
import Diagram.Tactic.Internal

/-! # K0 invertible generators (decision 13): kernel examples and axiom audit

`Diag.check` admits the inverse cone, `α ; α⁻¹` and the bubble of `α` exactly when `α` is
declared invertible, and rejects them for a directed `α` (`ErrorKind.orientation`).  Typed checking
with the signature's own invertible set (`LocalTypedP`) accepts them likewise.  Everything is
decided by the kernel (`decide +kernel`, no `native_decide`). -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K0InvertibleTest

diagram_signature WalkI where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

diagram_signature WalkD where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

/-- `α`, the fifth declaration. -/
def α : Gen := ⟨4, 2⟩

/-- The atomic cone of `α`. -/
def cone (P : CheckedPres) : Diag 2 := match coneOf P α with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

/-- `α⁻¹ : g ⇒ f`. -/
def inv (P : CheckedPres) : Except CoreError (Diag 2) := invD P.sig (cone P)

/-- `α ; α⁻¹`. -/
def loop (P : CheckedPres) : Except CoreError (Diag 2) := do
  let ci ← inv P
  pure (Diag.mk (show DiagN (Diag 1) (Rew 1) from cone P).source
    ((show DiagN (Diag 1) (Rew 1) from cone P).cospans ++
      (show DiagN (Diag 1) (Rew 1) from ci).cospans))

/-- The bubble of `α`, from the identity on `f` to `α ; α⁻¹`. -/
def bub (P : CheckedPres) : Except CoreError (Diag 3) := bubble P.sig (cone P)

/-- The result of checking a computed code. -/
def chk (P : CheckedPres) {n : Nat} (d : Except CoreError (Diag n)) : Except CoreError Unit :=
  d.bind (·.check P.sig)

/-! ## `Diag.check` -/

example : (cone WalkI).check WalkI.sig = .ok () := by decide +kernel
example : chk WalkI (inv WalkI) = .ok () := by decide +kernel
example : chk WalkI (loop WalkI) = .ok () := by decide +kernel
example : chk WalkI (bub WalkI) = .ok () := by decide +kernel

/-- For a directed `α` the cone checks and its inverse, `α ; α⁻¹` and the bubble do not. -/
example : (cone WalkD).check WalkD.sig = .ok () := by decide +kernel
example : errKind? (chk WalkD (inv WalkD)) = some (.orientation α .neg) := by decide +kernel
example : errKind? (chk WalkD (loop WalkD)) = some (.orientation α .neg) := by decide +kernel
example : errKind? (chk WalkD (bub WalkD)) = some (.orientation α .zero) := by decide +kernel

/-! ## Level zero -/

/-- The cancellation step `α → α⁰` checks when `α` is invertible, and not otherwise. -/
example : (ops0 WalkI.sig).checkR (.step ⟨α, .pos⟩ ⟨α, .zero⟩ none) ⟨α, .pos⟩ = .ok ⟨α, .zero⟩ := by
  decide +kernel
example : errKind? ((ops0 WalkD.sig).checkR (.step ⟨α, .pos⟩ ⟨α, .zero⟩ none) ⟨α, .pos⟩) =
    some (.orientation α .zero) := by decide +kernel
/-- A cancellation step joins any two orientations (homotopy-rs `colimit_base`'s legs), and
only unlabelled; it never keeps the orientation. -/
example : (ops0 WalkI.sig).checkR (.step ⟨α, .neg⟩ ⟨α, .pos⟩ none) ⟨α, .neg⟩ = .ok ⟨α, .pos⟩ := by
  decide +kernel
example : (ops0 WalkI.sig).checkR (.step ⟨α, .zero⟩ ⟨α, .neg⟩ none) ⟨α, .zero⟩ = .ok ⟨α, .neg⟩ := by
  decide +kernel
example : errKind? ((ops0 WalkI.sig).checkR (.step ⟨α, .pos⟩ ⟨α, .pos⟩ none) ⟨α, .pos⟩) =
    some (.dimensionOrder α α) := by decide +kernel
/-- Two cancellation steps back to the start compose to the identity, through another
orientation to a cancellation step (the row `⟨none, α, none, α, none⟩`). -/
example : (ops0 WalkI.sig).comp ⟨α, .pos⟩ (.step ⟨α, .pos⟩ ⟨α, .neg⟩ none)
    (.step ⟨α, .neg⟩ ⟨α, .pos⟩ none) = .ok .id := by decide +kernel
example : (ops0 WalkI.sig).comp ⟨α, .neg⟩ (.step ⟨α, .neg⟩ ⟨α, .zero⟩ none)
    (.step ⟨α, .zero⟩ ⟨α, .pos⟩ none) = .ok (.step ⟨α, .neg⟩ ⟨α, .pos⟩ none) := by decide +kernel
/-- Points: `α⁻` is a point of `WalkI` only. -/
example : (ops0 WalkI.sig).checkD ⟨α, .neg⟩ = .ok () := by decide +kernel
example : errKind? ((ops0 WalkD.sig).checkD ⟨α, .neg⟩) = some (.orientation α .neg) := by
  decide +kernel
example : directed WalkD.sig = true ∧ directed WalkI.sig = false := by decide +kernel
/-- The label table of `WalkI` is lawful: the cancellation steps between all three orientations
of `α` are neutral for it (`LabelLawful.neutralL`, `neutralR`). -/
example : labelLawful? WalkI.sig = true := by decide +kernel

/-! ## Typed checking with the signature's invertible generators -/

/-- The bubble, decoded. -/
def bubD (P : CheckedPres) : Diag 3 := match bub P with
  | .ok d => d
  | .error _ => Diag.identity (cone P)

/-- `α⁻¹`, decoded. -/
def invC (P : CheckedPres) : Diag 2 := match inv P with
  | .ok d => d
  | .error _ => cone P

example : LocalTypedP WalkI 2 (invC WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (bubD WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : ¬ LocalTypedP WalkD 3 (bubD WalkD) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : LocalTypedP WalkD 2 (cone WalkD) ↔ LocalTyped WalkD 2 (cone WalkD) :=
  localTypedP_directed (by decide +kernel)

/-! ## Axiom audit -/

/-- info: 'Diagram.Core.checkR_step_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkR_step_iff'

/-- info: 'Diagram.Core.comp_checkR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comp_checkR

/-- info: 'Diagram.Typing.stepOK_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepOK_back

/-- info: 'Diagram.Core.isCancel_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms isCancel_inj

/-- info: 'Diagram.Typing.localTypedP_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedP_directed

end K0InvertibleTest
