module

public import Diagram.Theory.Normalize.Bundle

/-!
# Diagram.Theory.Normalize.Tower — the two-stage normaliser of height-2 towers

PLAN §7.2 N2 for towers, first recursion step: "normalise the top bundle over its
base, reclassify it as labels on the lower tower, recurse there".

A **height-2 open tower over a point** (`Tower2`), in singular-function form: an
open base interval with `K` singulars; over each base element `p : Pos K` an open
fibre of length `len p` with strict labels `X p`; for each base incidence
`a : r → s` (generic regular to special singular; arrow `2J` is `r_J → s_J`,
arrow `2J+1` is `r_{J+1} → s_J`) the singular function of its bordism.

* **Stage 1** (top bundle over the fixed base): `normalizeB`, terminal by
  `normalizeB_universal`.
* **Reclassification**: the coarse top bundle becomes a labelling of the base
  interval in the level `BL L` (Wei's `B(C) = LabOneTruss C`): an element is
  labelled by its coarse fibre, an incidence by the coarse singular function
  (`reclass`).  An incidence label is an identity of `BL L` iff its two fibres
  agree and the singular function is the identity (`reclass_triv_iff`).
* **Stage 2** (the base, labels in `BL L`): single-interval `normalize`, terminal
  by `normalize_universal`.

`normalize2` composes the two stages.  Each stage is certified terminal for its
own class of coarsenings.  `Diagram.Theory.Normalize.TowerReflection` proves the
composite terminal among all tower coarsenings (`normalize2_isTop`), by the Galois
insertion of Transfer Prop. 2.44 (`towerGI`) and `Diagram.Theory.Reflection`.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {L : Level}

/-- Source of a base incidence: `2J ↦ r_J`, `2J+1 ↦ r_{J+1}`. -/
def arrSrc {K : ℕ} (a : Fin (2 * K)) : Pos K := ⟨2 * ((a.val + 1) / 2), by omega⟩

/-- Target of a base incidence: `2J, 2J+1 ↦ s_J`. -/
def arrTgt {K : ℕ} (a : Fin (2 * K)) : Pos K := ⟨2 * (a.val / 2) + 1, by omega⟩

/-- A height-2 open tower over a point, in singular-function form. -/
structure Tower2 (L : Level) where
  K : ℕ
  len : Pos K → ℕ
  sing : (a : Fin (2 * K)) → Fin (len (arrSrc a)) → Fin (len (arrTgt a))
  X : ∀ p, LInt L (len p)

/-- The top bundle over the base interval. -/
def Tower2.bundle (T : Tower2 L) : OBundle where
  n := 2 * T.K + 1
  len := T.len
  na := 2 * T.K
  src := arrSrc
  tgt := arrTgt
  sing := T.sing

/-! ## The classifying level `B(L)` -/

/-- Objects of `B(L)`: labelled intervals of any length. -/
abbrev BObj (L : Level) : Type := Σ k, LInt L k

/-- The level of `L`-labelled open intervals and singular functions (thin in the
cross-fibre labels). A morphism is `(source, target, singular function values)`. -/
abbrev BL (L : Level) : Level where
  Obj := BObj L
  Mor := BObj L × BObj L × List ℕ
  src f := f.1
  tgt f := f.2.1
  id x := (x, x, List.range x.1)
  comp f g := (f.1, g.2.1, f.2.2.map fun i => g.2.2.getD i 0)
  ObjOK _ := True
  MorOK _ := True

variable [DecidableEq L.Obj] [DecidableEq L.Mor]

instance : DecidableEq (BL L).Obj := inferInstanceAs (DecidableEq (Σ k, LInt L k))
instance : DecidableEq (BL L).Mor := inferInstanceAs (DecidableEq (BObj L × BObj L × List ℕ))

/-- The coarse fibre over a base element, as a `B(L)` object. -/
def fibObj {T : Tower2 L} (c : BCoarsening T.bundle T.X) (p : Pos T.K) : (BL L).Obj :=
  ⟨(c.fib p).m, (c.fib p).tgt⟩

/-- The coarse singular function of an incidence, as a list of values. -/
def singList {T : Tower2 L} (c : BCoarsening T.bundle T.X) (a : Fin (2 * T.K)) : List ℕ :=
  (List.finRange (c.fib (T.bundle.src a)).m).map fun j => (c.coarseSing a j).val

/-- **Reclassification**: the coarse top bundle as a `B(L)`-labelling of the base. -/
def reclass {T : Tower2 L} (c : BCoarsening T.bundle T.X) : LInt (BL L) T.K where
  obj p := fibObj c p
  fwd J := (fibObj c (arrSrc ⟨2 * J.val, by omega⟩), fibObj c (arrTgt ⟨2 * J.val, by omega⟩),
    singList c ⟨2 * J.val, by omega⟩)
  bwd J := (fibObj c (arrSrc ⟨2 * J.val + 1, by omega⟩), fibObj c (arrTgt ⟨2 * J.val + 1, by omega⟩),
    singList c ⟨2 * J.val + 1, by omega⟩)

theorem arrSrc_fwd {K : ℕ} (J : Fin K) : arrSrc (⟨2 * J.val, by omega⟩ : Fin (2 * K)) = rPos J.castSucc :=
  Fin.ext (by simp only [arrSrc, rPos_val, Fin.val_castSucc]; omega)

theorem arrSrc_bwd {K : ℕ} (J : Fin K) :
    arrSrc (⟨2 * J.val + 1, by omega⟩ : Fin (2 * K)) = rPos J.succ :=
  Fin.ext (by simp only [arrSrc, rPos_val, Fin.val_succ]; omega)

theorem arrTgt_fwd {K : ℕ} (J : Fin K) : arrTgt (⟨2 * J.val, by omega⟩ : Fin (2 * K)) = sPos J :=
  Fin.ext (by simp only [arrTgt, sPos_val]; omega)

theorem arrTgt_bwd {K : ℕ} (J : Fin K) : arrTgt (⟨2 * J.val + 1, by omega⟩ : Fin (2 * K)) = sPos J :=
  Fin.ext (by simp only [arrTgt, sPos_val]; omega)

omit [DecidableEq L.Obj] [DecidableEq L.Mor] in
/-- A base singular is trivially labelled in `B(L)` iff the three coarse fibres
agree and both coarse singular functions are identities. -/
theorem reclass_triv_iff {T : Tower2 L} (c : BCoarsening T.bundle T.X) (J : Fin T.K) :
    (reclass c).Triv J ↔
      fibObj c (rPos J.castSucc) = fibObj c (sPos J) ∧ fibObj c (rPos J.succ) = fibObj c (sPos J) ∧
        singList c ⟨2 * J.val, by omega⟩ = List.range (fibObj c (sPos J)).1 ∧
        singList c ⟨2 * J.val + 1, by omega⟩ = List.range (fibObj c (sPos J)).1 := by
  have e1 : (reclass c).fwd J =
      (fibObj c (rPos J.castSucc), fibObj c (sPos J), singList c ⟨2 * J.val, by omega⟩) := by
    simp only [reclass, arrSrc_fwd, arrTgt_fwd]
  have e2 : (reclass c).bwd J =
      (fibObj c (rPos J.succ), fibObj c (sPos J), singList c ⟨2 * J.val + 1, by omega⟩) := by
    simp only [reclass, arrSrc_bwd, arrTgt_bwd]
  have eid : ∀ x : (BL L).Obj, (BL L).id x = (x, x, List.range x.1) := fun _ => rfl
  have eo : ∀ p, (reclass c).obj p = fibObj c p := fun _ => rfl
  unfold Triv
  rw [e1, e2, eo, eo, eo, eid]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, ⟨-, -, h3⟩, ⟨-, -, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; simp only [h1, h2, h3, h4, and_self]

/-- Stage 1: the top bundle over the fixed base. -/
def Tower2.stage1 (T : Tower2 L) : BCoarsening T.bundle T.X := normalizeB T.bundle T.X

/-- **The two-stage normaliser**: stage 1, reclassify, stage 2 on the base. -/
def normalize2 (T : Tower2 L) : LCoarsening (reclass T.stage1) := normalize (reclass T.stage1)

theorem Tower2.stage1_universal (T : Tower2 L) : T.stage1.IsTerminal := normalizeB_universal _ _

theorem normalize2_universal (T : Tower2 L) : (normalize2 T).IsTerminal := normalize_universal _

/-- The normal form, as a `K0` zigzag of `B(L)` objects (a 2-diagram whose cross
labels are singular functions). -/
def nf2 (T : Tower2 L) : Zigzag (BL L) := (normalize2 T).tgt.toZigzag

end Diagram.Theory.Normalize
