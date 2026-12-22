module

public import FCT.Truss.DenseTowerComparisonTriv

/-!
# Splitting outgoing coarsenings in cons form (B4, PR 6 of `wt/briefs/N-fct-tower.md`)

Diagram's tower coarsenings of height `n + 2` are pairs: a tower coarsening of the unfolding,
then a coarsening of the first bundle reclassified by its target
(`Diagram.Theory.Normalize.TC`).  On the FCT side, `STower.isCoarsening_cons_iff_pull` splits a
coarsening of a cons tower in the same way.  This file packages the split for outgoing labelled
coarsenings.

* `LSTower.first A`, `LSTower.upper A`: the first bundle of `A`, and the upper labelled tower
  over its total poset (`STower.uncons`, which keeps the top total poset and the labels).
* `LSTower.pullUp D g`: the upper tower of `D` pulled back along `g`.
* **`LSTower.Out.Split R`**: a first-level coarsening `c` of the first bundles, and a fixed-base
  labelled coarsening of the upper tower of `A` into the upper tower of the target pulled back
  along `c`, whose composite with the pullback projection is `R`.  `Out.Split.up` is the upper
  part as an outgoing coarsening of `upper A`.  Every outgoing coarsening has a split
  (`Out.nonempty_split`).
* `Out.join`: conversely a first-level coarsening and a coarsening of the upper tower into the
  pullback give an outgoing coarsening, with a split (`Out.joinSplit`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C] {n : ℕ}

/-- The first bundle of a labelled tower. -/
abbrev first (A : LSTower B (n + 2) C) : Bundle B A.tower.uncons.1 := A.tower.uncons.2.1

/-- The upper labelled tower, over the total poset of the first bundle. -/
abbrev upper (A : LSTower B (n + 2) C) : LSTower A.tower.uncons.1 (n + 1) C :=
  ⟨A.top, A.tower.uncons.2.2, A.label⟩

/-- The upper tower of `D`, pulled back along `g`. -/
abbrev pullUp (D : LSTower B (n + 2) C) {E : PartOrd.{u}} (g : E →o D.tower.uncons.1) :
    LSTower E (n + 1) C :=
  ⟨_, D.tower.uncons.2.2.pull g, (STower.pullMap D.tower.uncons.2.2 g).monotone.functor ⋙ D.label⟩

lemma isCoarsening_iff_cons {F F' : PartOrd.{u}} {T : STower B (n + 2) F} {T' : STower B (n + 2) F'}
    {f : F →o F'} : T.IsCoarsening T' f ↔
      (STower.cons T.uncons.2.1 T.uncons.2.2).IsCoarsening
        (STower.cons T'.uncons.2.1 T'.uncons.2.2) f := by
  rw [STower.cons_uncons, STower.cons_uncons]

variable {A : LSTower B (n + 2) C}

/-- **A split of an outgoing coarsening** in cons form. -/
structure Out.Split (R : Out A) where
  /-- The first-level coarsening. -/
  c : Bundle.Hom A.first R.tgt.first
  hc : c.IsCoarsening
  /-- The upper part: a coarsening into the pullback. -/
  f₁ : A.top →o (pullUp R.tgt c.toFun).top
  hf₁ : A.tower.uncons.2.2.IsCoarsening (pullUp R.tgt c.toFun).tower f₁
  comp : (STower.pullMap R.tgt.tower.uncons.2.2 c.toFun).comp f₁ = R.map.toFun

lemma Out.nonempty_split (R : Out A) : Nonempty (Out.Split R) := by
  obtain ⟨c, hc, f₁, hf₁, he⟩ :=
    STower.isCoarsening_cons_iff_pull.1 (isCoarsening_iff_cons.1 R.map.isCoarsening)
  exact ⟨⟨c, hc, f₁, hf₁, he⟩⟩

lemma functor_comp' {X Y Z : Type u} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    (f : X →o Y) (g : Y →o Z) :
    (g.comp f).monotone.functor = f.monotone.functor ⋙ g.monotone.functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- The upper part of a split, an outgoing coarsening of the upper tower. -/
def Out.Split.up {R : Out A} (s : Out.Split R) : Out A.upper where
  tgt := pullUp R.tgt s.c.toFun
  map :=
    { toFun := s.f₁
      isCoarsening := s.hf₁
      label := by
        rw [← Functor.assoc, ← functor_comp', s.comp]
        exact R.map.label }

@[simp] lemma Out.Split.up_tgt {R : Out A} (s : Out.Split R) :
    s.up.tgt = pullUp R.tgt s.c.toFun := rfl

@[simp] lemma Out.Split.up_toFun {R : Out A} (s : Out.Split R) (e : A.top) :
    s.up.map.toFun e = s.f₁ e := rfl

/-- **Joining** a first-level coarsening `c` and a coarsening of the upper tower into the
pullback along `c` to an outgoing coarsening. -/
def Out.join (D : LSTower B (n + 2) C) (c : Bundle.Hom A.first D.first) (hc : c.IsCoarsening)
    (h : Coarsening A.upper (pullUp D c.toFun)) : Out A where
  tgt := D
  map :=
    { toFun := (STower.pullMap D.tower.uncons.2.2 c.toFun).comp h.toFun
      isCoarsening := isCoarsening_iff_cons.2
        (STower.isCoarsening_cons_iff_pull.2 ⟨c, hc, h.toFun, h.isCoarsening, rfl⟩)
      label := by
        rw [functor_comp', Functor.assoc]
        exact h.label }

/-- The split of a join. -/
def Out.joinSplit (D : LSTower B (n + 2) C) (c : Bundle.Hom A.first D.first) (hc : c.IsCoarsening)
    (h : Coarsening A.upper (pullUp D c.toFun)) : Out.Split (Out.join D c hc h) :=
  ⟨c, hc, h.toFun, h.isCoarsening, rfl⟩

end LSTower

end FCT.Truss
