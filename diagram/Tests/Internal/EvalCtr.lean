import Diagram.Internal.Eval.Ctr
import Diagram.Internal.Contract
import Tests.Internal.EckmannHilton

/-!
# Contractions of two events into one height (K1-eval)

* **Codes.** The contraction code `Ctr.code` is homotopy.io's: for the scalars of `EH` it is the
  hand-written `contract` of `Tests/Internal/EckmannHilton.lean`, in both orders, and on beads
  and on a generator with a two-letter source it is the output of K4's `contractBase`.
* **Typing.** On the heights of `a ; b`, the contraction with the left event first is typed and
  gives the side-by-side height; its heights code the slice `side`.
* **Values.** In any Gray category, the scalars of `EH` give a contraction value: an invertible
  3-cell from `a ; b` to the canonical order of the merged height (the interchanger).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval Diagram.Internal.Contract CategoryTheory
open K1EckmannHiltonTest

namespace K1EvalCtrTest

/-! ## Codes -/

/-- `a` then `b`, contracted: the hand-written `contract true`. -/
example : Ctr.code EH ⟨0, (0, 1), (0, 2), true⟩ = some (contract true) := by decide +kernel

/-- `b` then `a`, contracted: the hand-written `contract false`. -/
example : Ctr.code EH ⟨0, (0, 1), (0, 2), false⟩ = some (contract false) := by decide +kernel

/-- The interchange contraction of `EH` is the contraction code at height `0`. -/
example : (interchange.cospans.map (·.fwd)) = [contract true] := by decide +kernel

diagram_signature Beads where
  object x
  arrow a b : x -> x
  cell α : a => a
  cell β : b => b
  cell γ : a b => b

/-- `α` then `β` on `a b`, and the other order. -/
def beadsL : Diag 2 := diagram% Beads ((α b) ; (a β))
def beadsR : Diag 2 := diagram% Beads ((a β) ; (α b))

/-- `γ` on `a b a b` at `0` then at `1`, and `γ` at `2` then at `0`. -/
def gammaL : Diag 2 := diagram% Beads ((γ a b) ; (b γ))
def gammaR : Diag 2 := diagram% Beads ((a b γ) ; (γ b))

#guard (contractBase Beads.sig beadsL 0 2).toOption == (Ctr.code Beads ⟨0, (0, 3), (1, 4), true⟩)
#guard (contractBase Beads.sig beadsR 0 2).toOption == (Ctr.code Beads ⟨0, (0, 3), (1, 4), false⟩)
#guard (contractBase Beads.sig gammaL 0 2).toOption == (Ctr.code Beads ⟨0, (0, 5), (2, 5), true⟩)
#guard (contractBase Beads.sig gammaR 0 2).toOption == (Ctr.code Beads ⟨0, (0, 5), (2, 5), false⟩)

/-! ## Typing -/

/-- The contraction of `a ; b`, left event first. -/
def cab : Ctr := ⟨0, (0, 1), (0, 2), true⟩

example : cab.OK EH 0 0 [] [[(0, 1)], [(0, 2)]] := by decide +kernel
example : cab.apply [[(0, 1)], [(0, 2)]] = [[(0, 1), (0, 2)]] := by decide +kernel

/-- The merged heights code the side-by-side slice. -/
example : heightsCode EH [[(0, 1), (0, 2)]] = some side.cospans := by decide +kernel

/-- The heights of `a ; b` code it. -/
example : heightsCode EH [[(0, 1)], [(0, 2)]] = some ab.cospans := by decide +kernel

/-- The left event first on `b ; a` is not typed: the heights there are `[b]`, `[a]`. -/
example : ¬ cab.OK EH 0 0 [] [[(0, 2)], [(0, 1)]] := by decide +kernel

/-- On `γ` twice, the contraction is typed and the merged height is the canonical order. -/
example : Ctr.OK Beads ⟨0, (0, 5), (2, 5), true⟩ 0 0 (diagram% Beads (a b a b)).cospans
    [[(0, 5)], [(1, 5)]] := by decide +kernel

/-! ## Values in a Gray category -/

universe w₃ w₂ v u

variable {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (o : B)
  (α β : 𝟙 o ⟶ 𝟙 o)

theorem eh_bd2 {i : Nat} {s t : Diag 1} (h : bd2 EH .cell i = some (s, t)) :
    s = idx ∧ t = idx := by
  rcases i with _ | _ | _ | i
  · simp [show bd2 EH .cell 0 = none from by decide] at h
  · rw [show bd2 EH .cell 1 = some (idx, idx) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  · rw [show bd2 EH .cell 2 = some (idx, idx) from by decide] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  · rw [bd2_none EH (by show 3 ≤ _; omega)] at h; exact absurd h (by simp)

/-- The point and no 1-generators. -/
def G1 : Gens1 EH B where
  obj _ := o
  hom _ _ _ _ := 𝟙 o

omit [GrayCategory B] in
theorem G1_nil {a b : Nat} (s : Diag 1) (hs : wEnd EH a s.cospans = some b) (h : s = idx) :
    (G1 o).evalW a s.cospans b hs = 𝟙 o := by
  subst h
  obtain rfl : b = a := Option.some.inj hs.symm
  rfl

/-- The scalars `a ↦ α` and `b ↦ β` in a Gray category. -/
def G2 : Gens2G EH B where
  toGens1 := G1 o
  hom2 i s t hst _ _ _ hs ht :=
    eqToHom (G1_nil o s hs (eh_bd2 hst).1) ≫ (match i with | 1 => α | _ => β) ≫
      eqToHom (G1_nil o t ht (eh_bd2 hst).2).symm

/-- The value of the contraction of `a ; b`: an invertible 3-cell from `a` then `b` to the
canonical order `b` then `a` of the merged height. -/
noncomputable example :
    (G2 o α β).evalSeqTo 0 0 [] [] [(0, 1), (0, 2)] (by decide) rfl ≅
      (G2 o α β).evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  (G2 o α β).ctrIso (c := cab) (hs := [[(0, 1)], [(0, 2)]]) (by decide +kernel) rfl

/-- The right event first: the value is an identity, between equal event lists. -/
noncomputable example :
    (G2 o α β).evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl ≅
      (G2 o α β).evalSeqTo 0 0 [] [] [(0, 2), (0, 1)] (by decide) rfl :=
  (G2 o α β).ctrIso (c := ⟨0, (0, 1), (0, 2), false⟩) (hs := [[(0, 2)], [(0, 1)]])
    (by decide +kernel) rfl

end K1EvalCtrTest
