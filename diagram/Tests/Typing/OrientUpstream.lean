import Diagram.Typing.Orient
import Diagram.Typing.OrientAgree
import Diagram.Tactic.Internal

/-! # K2 zero-oriented points, mirrored against homotopy-rs

The references of a zero point (`zeroRefs`) are homotopy-rs's accepted shapes. Each shape below
was run through homotopy-core's `typecheck` (recursive, `Mode::default()`) on the same signature
(`α : f ⇒ g` invertible); see `wt/briefs/K2-zero-B.md` §1. Every shape is `Diag.check`-ed.

* Accepted upstream, and `LocalTypedP` here: the cone `α`, its inverse; `α⁰ : f → α⁰ ← g` and its
  inverse; the bubble of `α` and of `α⁻¹`, and their inverses (the cancellations).
* Rejected upstream, and not `LocalTypedP` here: the zero cone `f → α⁰ ← f` and the four halves of
  the bubble (`id ⇛ α⁰`, `α;α⁻¹ ⇛ α⁰` and their inverses), whose regular slice is the zero cone.
* Accepted upstream but outside K0: the bubble of `α⁰` (its directed identity would be a step
  `α⁰ → α⁰`, which `Diag.check` rejects). Upstream's contraction of `α;α⁻¹` goes to `id f`, which is
  the inverse bubble's shape.

Everything is decided by the kernel. -/

open Diagram.Internal Diagram.Typing Diagram.Core

namespace K2OrientUpstreamTest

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

def orId {n : Nat} (x : Except CoreError (Diag (n + 1))) (d : Diag (n + 1)) :
    Diag (n + 1) := match x with
  | .ok y => y
  | .error _ => d

/-- The inverse cone `α⁻¹`. -/
def icone (P : CheckedPres) : Diag 2 := orId (invD P.sig (cone P)) (cone P)
/-- `α⁰ : f → α⁰ ← g`. -/
def za (P : CheckedPres) : Diag 2 := match zeroOri (cone P) with
  | some d => d
  | none => cone P
/-- `g → α⁰ ← f`. -/
def zaInv (P : CheckedPres) : Diag 2 := orId (invD P.sig (za P)) (cone P)
/-- The bubble of `α`, and of `α⁻¹`. -/
def bub (P : CheckedPres) : Diag 3 := orId (bubble P.sig (cone P)) (Diag.identity (cone P))
def bubI (P : CheckedPres) : Diag 3 := orId (bubble P.sig (icone P)) (Diag.identity (cone P))
/-- Their inverses: `α ; α⁻¹ ⇛ id f` and `α⁻¹ ; α ⇛ id g`. -/
def invBub (P : CheckedPres) : Diag 3 := orId (invD P.sig (bub P)) (Diag.identity (cone P))
def invBubI (P : CheckedPres) : Diag 3 := orId (invD P.sig (bubI P)) (Diag.identity (cone P))
/-- The zero cone `f → α⁰ ← f`. -/
def zc (P : CheckedPres) : Diag 2 := match zeroCone (cone P) with
  | some d => d
  | none => cone P
/-- The `k`-th half of the bubble, or its inverse. -/
def half (P : CheckedPres) (k : Nat) (inv : Bool) : Diag 3 :=
  match (bubbleHalves P.sig (bub P))[k]? with
  | some h => if inv then orId (invD P.sig h) h else h
  | none => Diag.identity (cone P)

/-! ## Accepted upstream: checked and typed -/

example : (za WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (zaInv WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (bub WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (bubI WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (invBub WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (invBubI WalkI).check WalkI.sig = .ok () := by decide +kernel

example : labelAt WalkI.sig 2 (za WalkI) [.singular 0, .singular 0] = some ⟨α, .zero⟩ := by
  decide +kernel
example : LocalTypedP WalkI 2 (cone WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 2 (icone WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 2 (za WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 2 (zaInv WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (bub WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (bubI WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (invBub WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)
example : LocalTypedP WalkI 3 (invBubI WalkI) := (checkLocalP_iff _ _ _).mp (by decide +kernel)

/-! ## Rejected upstream: checked, not typed -/

example : (zc WalkI).check WalkI.sig = .ok () := by decide +kernel
example : (bubbleHalves WalkI.sig (bub WalkI)).length = 2 := by decide +kernel
example : (half WalkI 0 false).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 1 false).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 0 true).check WalkI.sig = .ok () := by decide +kernel
example : (half WalkI 1 true).check WalkI.sig = .ok () := by decide +kernel

example : labelAt WalkI.sig 2 (zc WalkI) [.singular 0, .singular 0] = some ⟨α, .zero⟩ := by
  decide +kernel
example : ¬ LocalTypedP WalkI 2 (zc WalkI) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkI 3 (half WalkI 0 false) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkI 3 (half WalkI 1 false) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkI 3 (half WalkI 0 true) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkI 3 (half WalkI 1 true) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)

/-! ## Accepted upstream, outside K0: the bubble of `α⁰` -/

example : (bubble WalkI.sig (za WalkI)).isOk = true := by decide +kernel
example : ((bubble WalkI.sig (za WalkI)).toOption.map (·.check WalkI.sig |>.isOk)) = some false := by
  decide +kernel

/-! ## Directed: zero points are rejected -/

example : errKind? ((zc WalkD).check WalkD.sig) = some (.orientation α .zero) := by decide +kernel
example : ¬ LocalTypedP WalkD 2 (zc WalkD) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)
example : ¬ LocalTypedP WalkD 3 (invBub WalkD) := fun h =>
  absurd ((checkLocalP_iff _ _ _).mpr h) (by decide +kernel)

end K2OrientUpstreamTest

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
