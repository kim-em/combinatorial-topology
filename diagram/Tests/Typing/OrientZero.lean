import Diagram.Typing.Orient
import Diagram.Typing.OrientAgree
import Diagram.Tactic.Internal

/-! # K2 zero-oriented points: the references `zeroRefs`

A zero point of an invertible `α` is typed against any of three references (`zeroRefs`):
- the bubble of `α`;
- the inverse bubble, i.e. the cancellation `α ; α⁻¹ ⇒ id`;
- the zero cone `s → α⁰ ← s` in `α`'s own dimension, i.e. `α ; α⁻¹` contracted onto `α⁰`.

Each shape checks and is `LocalTypedP`-typed. A zero point of a directed `α` is rejected both
by `Diag.check` and by typing. Everything is decided by the kernel. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2OrientZeroTest

diagram_signature WalkI where
  object A B
  arrow f g : A -> B
  invertible cell alpha : f => g

diagram_signature WalkD where
  object A B
  arrow f g : A -> B
  cell alpha : f => g

def α : Gen := ⟨4, 2⟩

def cone (P : CheckedPres) : Diag 2 := match coneOf P α with
  | some ⟨2, c⟩ => c
  | _ => Diag.identity (Diag.identity (Diag.point ⟨⟨0, 0⟩, .pos⟩))

/-- The bubble of `α`. -/
def bub (P : CheckedPres) : Diag 3 := match bubble P.sig (cone P) with
  | .ok d => d
  | .error _ => Diag.identity (cone P)

/-- The inverse bubble: `α ; α⁻¹ ⇒ id f`. -/
def invBub (P : CheckedPres) : Diag 3 := match invD P.sig (bub P) with
  | .ok d => d
  | .error _ => Diag.identity (cone P)

/-- The `k`-th half of the bubble, or its inverse. -/
def half (P : CheckedPres) (k : Nat) (inv : Bool) : Diag 3 :=
  match (bubbleHalves P.sig (bub P))[k]? with
  | some h => if inv then (match invD P.sig h with | .ok d => d | .error _ => h) else h
  | none => Diag.identity (cone P)

/-- The zero cone `f → α⁰ ← f`. -/
def zc (P : CheckedPres) : Diag 2 := match zeroCone (cone P) with
  | some d => d
  | none => cone P

example : (bub WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (invBub WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (zc WalkI).check WalkI.sig = .ok () := by decide +kernel

example : LocalTypedP WalkI 3 (bub WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (invBub WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 2 (zc WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)

/-- The halves `id ⇛ α⁰`, `α;α⁻¹ ⇛ α⁰` and their inverses are checked and typed. -/
example : (bubbleHalves WalkI.sig (bub WalkI)).length = 2 := by decide +kernel
example : (half WalkI 0 false).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 1 false).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 0 true).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 1 true).check WalkI.sig = .ok () := by decide +kernel
example : LocalTypedP WalkI 3 (half WalkI 0 false) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (half WalkI 1 false) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (half WalkI 0 true) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (half WalkI 1 true) := (checkLocalP_iff _ _ _).mp (by decide +kernel)

/-- The zero cone has its zero point at the centre. -/
example : labelAt WalkI.sig 2 (zc WalkI) [.singular 0, .singular 0] = some ⟨α, .zero⟩ := by
  decide +kernel

/-! ## Directed: zero points are rejected -/

example : errKind? ((zc WalkD).check WalkD.sig) = some (.orientation α .zero) := by decide +kernel
example : ¬ LocalTypedP WalkD 2 (zc WalkD) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkD 3 (invBub WalkD) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)

end K2OrientZeroTest

/-- info: 'Diagram.Typing.checkLocalI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkLocalI_iff

/-- info: 'Diagram.Typing.localTypedI_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedI_false

/-- info: 'Diagram.Typing.localTypedP_of_localTypedI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedP_of_localTypedI

/-- info: 'Diagram.Typing.localTypedI_of_localTypedP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localTypedI_of_localTypedP
