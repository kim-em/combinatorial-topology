module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Mathlib.Lean.Expr.Basic

/-!
# Reflecting a braided goal into Tau Ceti's free braided category (PLAN §8.2 C2)

`diagram_reflect` turns an equation `lhs = rhs` between morphisms of a braided monoidal category
`C` into the corresponding equation in `(sig C A).FreeBraided`, Tau Ceti's free braided monoidal
category on the *tautological signature* of `C`. The generating objects of that signature are the
objects of `C`, and its coupons are a set `A` of arrows of `C` between formal tensor words. The
original goal follows from the new one by `interp C A = FreeBraided.lift id _`, which is strict.
Every structural operation (`≫`, `◁`, `▷`, `⊗ₘ`, `α_`, `λ_`, `ρ_`, `β_`) of the free category maps
to the same operation of `C`, and each coupon maps to its arrow (`lift_map_*`). An opaque arrow of
the goal is interpreted by the original Lean term, as PLAN §8.2 C2 asks.

The transport is a composite of the congruence lemmas below, built by the reifier, so it works
inside a Lean `module` without the body of `FreeBraided.liftMap`.

There is no coherence theorem on the free side, so reflection does not decide the new goal:
neither Tau Ceti nor Mathlib proves that the free braided category is the braid groupoid
(R/DiagrammaticCoherence §§2–3). The point is that the free goal is an equation in a category
whose only equations are the braided axioms. Invariants of the free category, such as Tau Ceti's
`exponentSum`, therefore refute it soundly.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An arrow of `C` between the interpretations of two formal tensor words. -/
abbrev Arrow : Type (max u v) :=
  Σ X Y : FreeMonoidalCategory C, (projectObj id X ⟶ projectObj id Y)

/-- The tautological tensor signature of `C` on a set `A` of arrows: the generating objects are
the objects of `C`, and the coupons are the arrows in `A`, with their formal boundaries. -/
def sig (A : Set (Arrow C)) : TensorSignature.{u, max u v} where
  Obj := C
  Coupon := A
  src g := g.1.1
  tgt g := g.1.2.1

variable [BraidedCategory C] (A : Set (Arrow C))

/-- The interpretation of the free braided category on `sig C A` in `C`: each generating object
is itself, and each coupon is its arrow. -/
def interp : (sig C A).FreeBraided ⥤ C :=
  FreeBraided.lift (S := sig C A) id fun g => g.1.2.2

variable {C A}

/-! ## Congruence lemmas for the transport `(interp C A).map f' = f` -/

theorem map_comp {X Y Z : (sig C A).FreeBraided} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : (interp C A).obj X ⟶ (interp C A).obj Y} {b : (interp C A).obj Y ⟶ (interp C A).obj Z}
    (hf : (interp C A).map f = a) (hg : (interp C A).map g = b) :
    (interp C A).map (f ≫ g) = a ≫ b := by
  rw [Functor.map_comp, hf, hg]

theorem map_id (X : (sig C A).FreeBraided) : (interp C A).map (𝟙 X) = 𝟙 _ :=
  Functor.map_id _ _

theorem map_whiskerLeft (X : (sig C A).FreeBraided) {Y Z : (sig C A).FreeBraided} {f : Y ⟶ Z}
    {a : (interp C A).obj Y ⟶ (interp C A).obj Z} (hf : (interp C A).map f = a) :
    (interp C A).map (X ◁ f) = (interp C A).obj X ◁ a := by
  rw [← hf]; exact FreeBraided.lift_map_whiskerLeft _ _ X f

theorem map_whiskerRight {X Y : (sig C A).FreeBraided} {f : X ⟶ Y}
    {a : (interp C A).obj X ⟶ (interp C A).obj Y} (hf : (interp C A).map f = a)
    (Z : (sig C A).FreeBraided) :
    (interp C A).map (f ▷ Z) = a ▷ (interp C A).obj Z := by
  rw [← hf]; exact FreeBraided.lift_map_whiskerRight _ _ f Z

theorem map_tensorHom {W X Y Z : (sig C A).FreeBraided} {f : W ⟶ X} {g : Y ⟶ Z}
    {a : (interp C A).obj W ⟶ (interp C A).obj X} {b : (interp C A).obj Y ⟶ (interp C A).obj Z}
    (hf : (interp C A).map f = a) (hg : (interp C A).map g = b) :
    (interp C A).map (f ⊗ₘ g) = a ⊗ₘ b := by
  rw [← hf, ← hg]; exact FreeBraided.lift_map_tensorHom _ _ f g

theorem map_associator_hom (X Y Z : (sig C A).FreeBraided) :
    (interp C A).map (α_ X Y Z).hom =
      (α_ ((interp C A).obj X) ((interp C A).obj Y) ((interp C A).obj Z)).hom :=
  FreeBraided.lift_map_associator_hom _ _ X Y Z

theorem map_associator_inv (X Y Z : (sig C A).FreeBraided) :
    (interp C A).map (α_ X Y Z).inv =
      (α_ ((interp C A).obj X) ((interp C A).obj Y) ((interp C A).obj Z)).inv :=
  FreeBraided.lift_map_associator_inv _ _ X Y Z

theorem map_leftUnitor_hom (X : (sig C A).FreeBraided) :
    (interp C A).map (λ_ X).hom = (λ_ ((interp C A).obj X)).hom :=
  FreeBraided.lift_map_leftUnitor_hom _ _ X

theorem map_leftUnitor_inv (X : (sig C A).FreeBraided) :
    (interp C A).map (λ_ X).inv = (λ_ ((interp C A).obj X)).inv :=
  FreeBraided.lift_map_leftUnitor_inv _ _ X

theorem map_rightUnitor_hom (X : (sig C A).FreeBraided) :
    (interp C A).map (ρ_ X).hom = (ρ_ ((interp C A).obj X)).hom :=
  FreeBraided.lift_map_rightUnitor_hom _ _ X

theorem map_rightUnitor_inv (X : (sig C A).FreeBraided) :
    (interp C A).map (ρ_ X).inv = (ρ_ ((interp C A).obj X)).inv :=
  FreeBraided.lift_map_rightUnitor_inv _ _ X

theorem map_braiding_hom (X Y : (sig C A).FreeBraided) :
    (interp C A).map (β_ X Y).hom = (β_ ((interp C A).obj X) ((interp C A).obj Y)).hom :=
  FreeBraided.lift_map_braiding_hom _ _ X Y

theorem map_braiding_inv (X Y : (sig C A).FreeBraided) :
    (interp C A).map (β_ X Y).inv = (β_ ((interp C A).obj X) ((interp C A).obj Y)).inv :=
  FreeBraided.lift_map_braiding_inv _ _ X Y

theorem map_coupon (g : (sig C A).Coupon) :
    (interp C A).map (FreeBraided.coupon g) = g.1.2.2 :=
  FreeBraided.lift_map_coupon _ _ g

/-- The coupon of `sig C Set.univ` given by an arrow `f` between the words `X` and `Y`. -/
def univCoupon (X Y : FreeMonoidalCategory C) (f : projectObj id X ⟶ projectObj id Y) :
    (sig C (Set.univ : Set (Arrow C))).Coupon :=
  ⟨⟨X, Y, f⟩, Set.mem_univ _⟩

theorem map_univCoupon (X Y : FreeMonoidalCategory C) (f : projectObj id X ⟶ projectObj id Y) :
    (interp C Set.univ).map (FreeBraided.coupon (univCoupon X Y f)) = f :=
  FreeBraided.lift_map_coupon _ _ _

/-- The coupon of `sig C Set.univ` given by an arrow `f`, as a morphism between the given free
objects (so that its type shows its boundary). -/
def univHom (P Q : (sig C (Set.univ : Set (Arrow C))).FreeBraided)
    (f : projectObj (id : C → C) P.as ⟶ projectObj (id : C → C) Q.as) : P ⟶ Q :=
  FreeBraided.coupon (univCoupon (C := C) P.as Q.as f)

theorem map_univHom (P Q : (sig C (Set.univ : Set (Arrow C))).FreeBraided)
    (f : projectObj (id : C → C) P.as ⟶ projectObj (id : C → C) Q.as) : (interp C Set.univ).map (univHom P Q f) = f :=
  map_univCoupon (C := C) P.as Q.as f

/-- The transport: an equation of the free category gives the equation of `C`. -/
theorem of_free {X Y : (sig C A).FreeBraided} {f g : X ⟶ Y}
    {a b : (interp C A).obj X ⟶ (interp C A).obj Y}
    (ha : (interp C A).map f = a) (hb : (interp C A).map g = b) (h : f = g) : a = b := by
  rw [← ha, ← hb, h]

end Diagram.TauCeti.Reflect

end

/-! ## The reifier and `diagram_reflect` -/

public meta section

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

open Lean Meta Elab Tactic

/-- The context of one reflection: the category `C`, the signature `sig C Set.univ` and the
interpretation functor. -/
structure RCtx where
  C : Expr
  S : Expr
  /-- The free braided category `S.FreeBraided`. -/
  S' : Expr
  interp : Expr

/-- The object of the free braided category reading `X`: tensor products and units of `C` become
those of the free category, and any other object `X` becomes `FreeBraided.of X`. -/
partial def freeObj (K : RCtx) (X : Expr) : MetaM Expr := do
  let X ← instantiateMVars X
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then
    return ← mkAppM ``MonoidalCategoryStruct.tensorObj
      #[← freeObj K (X.getArg! 3), ← freeObj K (X.getArg! 4)]
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 then
    return ← mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[K.S', none, none]
  let X' ← whnfR X
  if X' != X then return ← freeObj K X'
  mkAppOptM ``FreeBraided.of #[K.S, X]

def homEnds (e : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``Quiver.Hom 4 do throwError "diagram_reflect: not a morphism{indentExpr e}"
  return (ty.getArg! 2, ty.getArg! 3)

/-- Rewrite lemmas `(builder …).hom = …` and `(builder …).inv = …` for isomorphism builders, by
the builder's name. (Rewriting, not unfolding: Mathlib does not expose all of their bodies.) -/
def isoLemmas : List (Name × Name × Name) :=
  [(``Iso.trans, ``Iso.trans_hom, ``Iso.trans_inv), (``Iso.symm, ``Iso.symm_hom, ``Iso.symm_inv),
   (``Iso.refl, ``Iso.refl_hom, ``Iso.refl_inv),
   (``whiskerLeftIso, ``whiskerLeftIso_hom, ``whiskerLeftIso_inv),
   (``whiskerRightIso, ``whiskerRightIso_hom, ``whiskerRightIso_inv),
   (``tensorIso, ``tensorIso_hom, ``tensorIso_inv)]

/-- Rewrite `e` once by the equation `lem` (left to right): the result and a proof of `e = e'`. -/
def rwWith? (lem : Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (args, _, ty) ← forallMetaTelescopeReducing (← inferType c)
  let some (_, l, r) := ty.eq? | return none
  unless ← isDefEq l e do return none
  let pf ← instantiateMVars (mkAppN c args)
  if pf.hasExprMVar then return none
  return some (← instantiateMVars r, pf)

/-- Morphisms unfolded to their definitions: `⊗≫` and the middle crossing `tensorμ`. -/
def unfoldHeads : List Name := [``monoidalComp, ``tensorμ, ``tensorδ]

/-- Unfold the head constant of `e` once and reduce projections of the result. -/
def unfoldOnce? (e : Expr) : MetaM (Option Expr) := do
  let some e' ← unfoldDefinition? e | return none
  return some (← whnfCore e')

/-- A free morphism `f'` and a proof of `(interp C Set.univ).map f' = e`. -/
partial def reify (K : RCtx) (e : Expr) : MetaM (Expr × Expr) := do
  let e ← instantiateMVars e
  let fn := e.getAppFn
  let n := fn.constName?.getD .anonymous
  let nargs := e.getAppNumArgs
  if n == ``CategoryStruct.comp && nargs == 7 then
    let (f, pf) ← reify K (e.getArg! 5)
    let (g, pg) ← reify K (e.getArg! 6)
    return (← mkAppM ``CategoryStruct.comp #[f, g], ← mkAppM ``map_comp #[pf, pg])
  if n == ``CategoryStruct.id && nargs == 3 then
    let X ← freeObj K (e.getArg! 2)
    return (← mkAppM ``CategoryStruct.id #[X], ← mkAppM ``map_id #[X])
  if n == ``MonoidalCategoryStruct.whiskerLeft && nargs == 7 then
    let X ← freeObj K (e.getArg! 3)
    let (f, pf) ← reify K (e.getArg! 6)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[X, f],
      ← mkAppM ``map_whiskerLeft #[X, pf])
  if n == ``MonoidalCategoryStruct.whiskerRight && nargs == 7 then
    let Z ← freeObj K (e.getArg! 6)
    let (f, pf) ← reify K (e.getArg! 5)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerRight #[f, Z],
      ← mkAppM ``map_whiskerRight #[pf, Z])
  if n == ``MonoidalCategoryStruct.tensorHom && nargs == 9 then
    let (f, pf) ← reify K (e.getArg! 7)
    let (g, pg) ← reify K (e.getArg! 8)
    return (← mkAppM ``MonoidalCategoryStruct.tensorHom #[f, g],
      ← mkAppM ``map_tensorHom #[pf, pg])
  if (n == ``Iso.hom || n == ``Iso.inv) && nargs == 5 then
    let hom := n == ``Iso.hom
    let i ← instantiateMVars (e.getArg! 4)
    let m := i.getAppFn.constName?.getD .anonymous
    let k := i.getAppNumArgs
    let struct (isoN : Name) (lemH lemI : Name) (objs : List Nat) : MetaM (Option (Expr × Expr)) := do
      let Xs ← objs.mapM fun j => freeObj K (i.getArg! j)
      let fi ← mkAppM isoN Xs.toArray
      let f ← mkAppM (if hom then ``Iso.hom else ``Iso.inv) #[fi]
      return some (f, ← mkAppM (if hom then lemH else lemI) Xs.toArray)
    let r? : Option (Expr × Expr) ←
      if m == ``MonoidalCategoryStruct.associator && k == 6 then
        struct ``MonoidalCategoryStruct.associator ``map_associator_hom ``map_associator_inv
          [3, 4, 5]
      else if m == ``MonoidalCategoryStruct.leftUnitor && k == 4 then
        struct ``MonoidalCategoryStruct.leftUnitor ``map_leftUnitor_hom ``map_leftUnitor_inv [3]
      else if m == ``MonoidalCategoryStruct.rightUnitor && k == 4 then
        struct ``MonoidalCategoryStruct.rightUnitor ``map_rightUnitor_hom ``map_rightUnitor_inv [3]
      else if m == ``BraidedCategory.braiding && k == 6 then
        struct ``BraidedCategory.braiding ``map_braiding_hom ``map_braiding_inv [4, 5]
      else pure none
    if let some r := r? then return r
    -- `⊗𝟙` and isomorphism builders: rewrite to components.
    let rw? : Option (Expr × Expr) ←
      if m == ``MonoidalCoherence.iso && k == 5 then do
        -- the `@[simps]` lemma of the instance, e.g. `MonoidalCoherence.assoc_iso`
        let some inst := (i.getArg! 4).getAppFn.constName? | pure none
        let some (i', h) ← rwWith? (inst.appendAfter "_iso") i | pure none
        let e' := mkApp e.appFn! i'
        pure (some (e', ← mkCongrArg e.appFn! h))
      else match isoLemmas.find? (·.1 == m) with
        | some (_, lh, li) => rwWith? (if hom then lh else li) e
        | none => pure none
    if let some (e', h) := rw? then
      let (f, pf) ← reify K e'
      return (f, ← mkEqTrans pf (← mkEqSymm h))
  if unfoldHeads.contains n then
    if let some e' ← unfoldOnce? e then return ← reify K e'
  -- An opaque arrow: a coupon, interpreted by the original term.
  let (P, Q) ← homEnds e
  let P' ← freeObj K P
  let Q' ← freeObj K Q
  return (← mkAppM ``univHom #[P', Q', e], ← mkAppM ``map_univHom #[P', Q', e])

/-- `n` at the universe levels `v` (morphisms) and `u` (objects), matched by parameter name. -/
def cstVU (n : Name) (v u : Level) : MetaM Expr := do
  let ci ← getConstInfo n
  let ls ← ci.levelParams.mapM fun p =>
    if p == `v then pure v else if p == `u then pure u
    else throwError "diagram_reflect: unexpected universe {p} of {n}"
  return mkConst n ls

/-- The reflection context of a morphism `e : X ⟶ Y` of a braided category. -/
def rctx (e : Expr) : MetaM RCtx := do
  let (X, _) ← homEnds e
  let C ← inferType X
  let .sort (.succ u) ← whnf (← inferType C) | throwError "diagram_reflect: universe of {C}"
  let .sort (.succ v) ← whnf (← inferType (← inferType e)) |
    throwError "diagram_reflect: universe of morphisms of {C}"
  let cat ← synthInstance (mkApp (mkConst ``Category [v, u]) C)
  let mon ← synthInstance (mkApp2 (mkConst ``MonoidalCategory [v, u]) C cat)
  let br ← synthInstance (mkApp3 (mkConst ``BraidedCategory [v, u]) C cat mon)
  let arrow := mkApp3 (← cstVU ``Arrow v u) C cat mon
  let A ← mkAppOptM ``Set.univ #[arrow]
  let S := mkApp4 (← cstVU ``sig v u) C cat mon A
  return { C, S, S' := ← mkAppM ``TensorSignature.FreeBraided #[S],
           interp := mkApp5 (← cstVU ``interp v u) C cat mon br A }

/-- `diagram_reflect` replaces a goal `lhs = rhs` between morphisms of a braided monoidal category
`C` by the same equation in Tau Ceti's free braided category `(sig C Set.univ).FreeBraided`.
Structural morphisms (`≫`, `◁`, `▷`, `⊗ₘ`, `⊗≫`, `tensorμ`, associators, unitors, braidings) are
read as such, and every other arrow becomes a coupon interpreted by itself. -/
elab "diagram_reflect" : tactic => liftMetaTactic fun g => do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some (_, lhs, rhs) := t.eq? | throwError "diagram_reflect: the goal is not an equation"
  let K ← rctx lhs
  let (f, pf) ← reify K lhs
  let (f', pf') ← reify K rhs
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq f f')
  let pr ← mkAppM ``of_free #[pf, pf', m]
  unless ← isDefEq (← inferType pr) t do
    throwError "diagram_reflect: the transport does not match the goal{indentExpr (← inferType pr)}"
  g.assign pr
  return [m.mvarId!]

end Diagram.TauCeti.Reflect
