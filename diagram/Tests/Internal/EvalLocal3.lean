import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# A 3-generator whose boundary has a height of several events

`Th` declares a 3-generator `θ : α ⊗ α ⇛ id`, whose source is one height holding the two beads
`α` on `a a` side by side (what contraction produces). Its declared boundary reads into heights
(`bd3Ev?`, by `resolveH`): the source is the one height `[α, α]`, applied right to left as an
event list, and the target has no heights. So `θ` has a value in every `Gens3`, between the
values of these event lists, and every model in a strict 2-category makes the height the
identity. `θ` fails `Bd3Single`, the support boundary of the merge cones (`Eval.CtrG`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory

namespace K1EvalLocal3Test

universe w₃ w₂ v u

diagram_signature Bd where
  object x
  arrow a : x -> x
  cell α : a => a

/-- The two beads at one height. -/
def ctr : Diag 2 := Diag.mk (diagram% Bd (a a)) ((heightsCode Bd [[(0, 2), (1, 2)]]).getD [])

/-- The identity on `a a`. -/
def idaa : Diag 2 := Diag.mk (diagram% Bd (a a)) []

/-- The presentation of `Bd` with the 3-generator `θ : ctr ⇛ idaa`. -/
def thPres : Presentation :=
  ⟨Bd.pres.gens ++ [{ name := "θ", kind := .cell, bdry := some ⟨2, ctr, idaa⟩ }]⟩

/-- `Bd` with the 3-generator `θ : ctr ⇛ idaa`, compiled. -/
def Th : CheckedPres where
  pres := thPres
  sig := match thPres.compile with | .ok c => c.sig | .error _ => Bd.sig
  cones := match thPres.compile with | .ok c => c.diags | .error _ => []
  valid := by decide +kernel

/-- The boundary of `θ` reads, with one height of two events in its source. -/
example : (bd3Ev? Th 3).map (·.hs) = some [[(0, 2), (1, 2)]] := by decide +kernel
example : (bd3Ev? Th 3).map (·.hs') = some [] := by decide +kernel
example : (bd3Ev? Th 3).map (·.es) = some [(1, 2), (0, 2)] := by decide +kernel
example : (bd3Ev? Th 3).map (fun d => (d.a, d.b, d.w.length)) = some (0, 0, 2) := by decide +kernel

theorem hθ : (bd3Ev? Th 3).isSome := by decide +kernel

/-- The boundary of `θ`. -/
def dθ : Bd3 Th := (bd3Ev? Th 3).get hθ

theorem hdθ : bd3Ev? Th 3 = some dθ := (Option.some_get hθ).symm

/-- `θ` is outside the support boundary of the merge cones. -/
example : bd3SingleB Th = false := by decide +kernel
example : ¬ dθ.Single := by decide +kernel

/-- **The value of `θ` in a Gray category**: a 3-cell from the height of the two beads (the
right bead, then the left) to the identity on `a a`. -/
noncomputable example {B : Type u} [Category.{v} B] [GrayCategory.{w₃, w₂, v} B] (G : Gens3 Th B) :
    G.evalSeqTo dθ.a dθ.b dθ.w _ dθ.es dθ.ok rfl ⟶
      G.evalSeqTo dθ.a dθ.b dθ.w _ dθ.es' dθ.ok' dθ.tgt :=
  G.hom3 3 dθ hdθ

/-- A model in a strict 2-category gives a model in its Gray category: the value of `θ` is the
obligation that the height of the two beads is the identity (`Model2.eq3`). -/
noncomputable example {B : Type u} [Bicategory.{w₂, v} B] [Bicategory.Strict B] (M : Model2 Th B) :
    Model3 Th (StrictGray B) := M.toModel3

end K1EvalLocal3Test
