module

public import Diagram.Theory.Normalize.ZTower

/-!
# Diagram.Theory.Normalize.ZDiagram — the normal form of dense `n`-diagrams

A dense `(n + 1)`-diagram labelled in `L` is a zigzag `X : Zigzag (L.iter n)`, an object of
`L.iter (n + 1)`.  It is the same as a dense tower of height `n + 1` over the point:
`ZBundle.ofZigzag X` has the single fibre `X` and no arrows (`ZBundle.pointEquiv`), and
validity agrees (`ofZigzag_ok_iff`).

* `normalizeZ n X hX`: the **top-first strict normal form** of a valid dense
  `(n + 1)`-diagram, the fibre of `NF n` over the point.
* `normalizeZ_ok`: it is valid.
* **`isTop_normalizeZC`**: over a lawful level, the normaliser is terminal among all tower
  coarsenings of the diagram, and it is the only terminal one (`isTop_iff_eq_normalizeZC`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open scoped Diagram.Theory.Normalize.IterDec

open Diagram.Theory.Shape Relative

variable {L M : Level}

namespace ZBundle

/-- A zigzag as a dense bundle over the point. -/
def ofZigzag (X : Zigzag M) : ZBundle Graph.point M := ⟨fun _ => X, Fin.elim0⟩

/-- Dense bundles over the point are zigzags. -/
def pointEquiv : ZBundle Graph.point M ≃ Zigzag M where
  toFun E := E.fib 0
  invFun := ofZigzag
  left_inv E := by
    obtain ⟨f, m⟩ := E
    show (⟨fun _ => f 0, Fin.elim0⟩ : ZBundle Graph.point M) = ⟨f, m⟩
    congr 1
    · funext x; exact congrArg f (Subsingleton.elim _ _)
    · funext a; exact a.elim0
  right_inv _ := rfl

theorem ofZigzag_ok_iff (X : Zigzag M) : (ofZigzag X).OK ↔ X.OK :=
  ⟨fun h => h.fib_ok 0, fun h => ⟨fun _ => h, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩

end ZBundle

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- **The top-first strict normal form** of a valid dense `(n + 1)`-diagram. -/
def normalizeZ (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK) : Zigzag (L.iter n) :=
  (NF n (ZBundle.ofZigzag X) ((ZBundle.ofZigzag_ok_iff X).2 hX)).fib 0

/-- The normaliser of a dense `(n + 1)`-diagram, as a tower coarsening. -/
def normalizeZC (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK) :
    TC n (ZBundle.ofZigzag X) ((ZBundle.ofZigzag_ok_iff X).2 hX) :=
  TC.N n _ _

theorem normalizeZ_eq (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK) :
    normalizeZ n X hX = (TC.target (normalizeZC n X hX)).fib 0 := rfl

variable (hL : Lawful L)
include hL

/-- **The normal form is valid.** -/
theorem normalizeZ_ok (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK) : (normalizeZ n X hX).OK :=
  (NF_ok hL n _ _).fib_ok 0

/-- **Terminality**: over a lawful level, the normaliser of a valid dense `(n + 1)`-diagram
is terminal among all its tower coarsenings. -/
theorem isTop_normalizeZC (n : ℕ) (X : Zigzag (L.iter n)) (hX : X.OK) :
    IsTop (normalizeZC n X hX) := TC.isTop_N hL n _ _

theorem isTop_iff_eq_normalizeZC {n : ℕ} {X : Zigzag (L.iter n)} {hX : X.OK}
    (R : TC n (ZBundle.ofZigzag X) ((ZBundle.ofZigzag_ok_iff X).2 hX)) :
    IsTop R ↔ R = normalizeZC n X hX := TC.isTop_iff_eq_N hL R

/-- Normalising the target of any tower coarsening gives the same normal form. -/
theorem normalizeZ_target {n : ℕ} {X : Zigzag (L.iter n)} {hX : X.OK}
    (R : TC n (ZBundle.ofZigzag X) ((ZBundle.ofZigzag_ok_iff X).2 hX)) :
    NF n (TC.target R) (TC.target_ok' hL _ R) = ZBundle.ofZigzag (normalizeZ n X hX) := by
  rw [NF_target hL]
  exact (ZBundle.pointEquiv.left_inv _).symm

end

end Diagram.Theory.Normalize
