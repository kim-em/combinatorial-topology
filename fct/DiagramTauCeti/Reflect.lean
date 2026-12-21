module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Mathlib.Lean.Expr.Basic

/-!
# Reflecting a braided goal into Tau Ceti's free braided category (PLAN §8.2 C2)

`diagram_reflect` turns an equation `lhs = rhs` between morphisms of a braided monoidal category
`C` into the corresponding equation in `(sig C id).FreeBraided`, Tau Ceti's free braided monoidal
category on the *tautological signature* of `C`. The generating objects of that signature are the
objects of `C`, and its coupons are a family `arr : ι → Arrow C` of arrows of `C` between formal
tensor words (all of them, `arr = id`, for reflection). The original goal follows from the new one
by `interp C arr = FreeBraided.lift id _`, which is strict.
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

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An arrow of `C` between the interpretations of two formal tensor words. -/
abbrev Arrow : Type (max u v) :=
  Σ X Y : FreeMonoidalCategory C, (projectObj id X ⟶ projectObj id Y)

/-- The tautological tensor signature of `C` on a family `arr` of arrows: the generating objects
are the objects of `C`, and the coupons are the indices of `arr`, with the formal boundaries of
their arrows. -/
def sig {ι : Type w} (arr : ι → Arrow C) : TensorSignature.{u, w} where
  Obj := C
  Coupon := ι
  src i := (arr i).1
  tgt i := (arr i).2.1

variable [BraidedCategory C] {ι : Type w} (arr : ι → Arrow C)

/-- The interpretation of the free braided category on `sig C arr` in `C`: each generating object
is itself, and each coupon is its arrow. -/
def interp : (sig C arr).FreeBraided ⥤ C :=
  FreeBraided.lift (S := sig C arr) id fun i => (arr i).2.2

variable {C arr}

/-! ## Congruence lemmas for the transport `(interp C arr).map f' = f` -/

theorem map_comp {X Y Z : (sig C arr).FreeBraided} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : (interp C arr).obj X ⟶ (interp C arr).obj Y} {b : (interp C arr).obj Y ⟶ (interp C arr).obj Z}
    (hf : (interp C arr).map f = a) (hg : (interp C arr).map g = b) :
    (interp C arr).map (f ≫ g) = a ≫ b := by
  rw [Functor.map_comp, hf, hg]

theorem map_id (X : (sig C arr).FreeBraided) : (interp C arr).map (𝟙 X) = 𝟙 _ :=
  Functor.map_id _ _

theorem map_whiskerLeft (X : (sig C arr).FreeBraided) {Y Z : (sig C arr).FreeBraided} {f : Y ⟶ Z}
    {a : (interp C arr).obj Y ⟶ (interp C arr).obj Z} (hf : (interp C arr).map f = a) :
    (interp C arr).map (X ◁ f) = (interp C arr).obj X ◁ a := by
  rw [← hf]; exact FreeBraided.lift_map_whiskerLeft _ _ X f

theorem map_whiskerRight {X Y : (sig C arr).FreeBraided} {f : X ⟶ Y}
    {a : (interp C arr).obj X ⟶ (interp C arr).obj Y} (hf : (interp C arr).map f = a)
    (Z : (sig C arr).FreeBraided) :
    (interp C arr).map (f ▷ Z) = a ▷ (interp C arr).obj Z := by
  rw [← hf]; exact FreeBraided.lift_map_whiskerRight _ _ f Z

theorem map_tensorHom {W X Y Z : (sig C arr).FreeBraided} {f : W ⟶ X} {g : Y ⟶ Z}
    {a : (interp C arr).obj W ⟶ (interp C arr).obj X} {b : (interp C arr).obj Y ⟶ (interp C arr).obj Z}
    (hf : (interp C arr).map f = a) (hg : (interp C arr).map g = b) :
    (interp C arr).map (f ⊗ₘ g) = a ⊗ₘ b := by
  rw [← hf, ← hg]; exact FreeBraided.lift_map_tensorHom _ _ f g

theorem map_associator_hom (X Y Z : (sig C arr).FreeBraided) :
    (interp C arr).map (α_ X Y Z).hom =
      (α_ ((interp C arr).obj X) ((interp C arr).obj Y) ((interp C arr).obj Z)).hom :=
  FreeBraided.lift_map_associator_hom _ _ X Y Z

theorem map_associator_inv (X Y Z : (sig C arr).FreeBraided) :
    (interp C arr).map (α_ X Y Z).inv =
      (α_ ((interp C arr).obj X) ((interp C arr).obj Y) ((interp C arr).obj Z)).inv :=
  FreeBraided.lift_map_associator_inv _ _ X Y Z

theorem map_leftUnitor_hom (X : (sig C arr).FreeBraided) :
    (interp C arr).map (λ_ X).hom = (λ_ ((interp C arr).obj X)).hom :=
  FreeBraided.lift_map_leftUnitor_hom _ _ X

theorem map_leftUnitor_inv (X : (sig C arr).FreeBraided) :
    (interp C arr).map (λ_ X).inv = (λ_ ((interp C arr).obj X)).inv :=
  FreeBraided.lift_map_leftUnitor_inv _ _ X

theorem map_rightUnitor_hom (X : (sig C arr).FreeBraided) :
    (interp C arr).map (ρ_ X).hom = (ρ_ ((interp C arr).obj X)).hom :=
  FreeBraided.lift_map_rightUnitor_hom _ _ X

theorem map_rightUnitor_inv (X : (sig C arr).FreeBraided) :
    (interp C arr).map (ρ_ X).inv = (ρ_ ((interp C arr).obj X)).inv :=
  FreeBraided.lift_map_rightUnitor_inv _ _ X

theorem map_braiding_hom (X Y : (sig C arr).FreeBraided) :
    (interp C arr).map (β_ X Y).hom = (β_ ((interp C arr).obj X) ((interp C arr).obj Y)).hom :=
  FreeBraided.lift_map_braiding_hom _ _ X Y

theorem map_braiding_inv (X Y : (sig C arr).FreeBraided) :
    (interp C arr).map (β_ X Y).inv = (β_ ((interp C arr).obj X) ((interp C arr).obj Y)).inv :=
  FreeBraided.lift_map_braiding_inv _ _ X Y

theorem map_coupon (i : ι) :
    (interp C arr).map (FreeBraided.coupon (S := sig C arr) i) = (arr i).2.2 :=
  FreeBraided.lift_map_coupon (S := sig C arr) _ _ i

/-- The coupon of `sig C id` given by an arrow `f`, as a morphism between the given free objects
(so that its type shows its boundary). -/
def univHom (P Q : (sig C (id : Arrow C → Arrow C)).FreeBraided)
    (f : projectObj (id : C → C) P.as ⟶ projectObj (id : C → C) Q.as) : P ⟶ Q :=
  FreeBraided.coupon (S := sig C (id : Arrow C → Arrow C)) ⟨P.as, Q.as, f⟩

theorem map_univHom (P Q : (sig C (id : Arrow C → Arrow C)).FreeBraided)
    (f : projectObj (id : C → C) P.as ⟶ projectObj (id : C → C) Q.as) :
    (interp C (id : Arrow C → Arrow C)).map (univHom P Q f) = f :=
  map_coupon (C := C) (arr := id) ⟨P.as, Q.as, f⟩

/-- The transport: an equation of the free category gives the equation of `C`. -/
theorem of_free {X Y : (sig C arr).FreeBraided} {f g : X ⟶ Y}
    {a b : (interp C arr).obj X ⟶ (interp C arr).obj Y}
    (ha : (interp C arr).map f = a) (hb : (interp C arr).map g = b) (h : f = g) : a = b := by
  rw [← ha, ← hb, h]

end Diagram.TauCeti.Reflect

end

/-! ## The reifier and `diagram_reflect` -/

public meta section

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

open Lean Meta Elab Tactic

/-- The context of one reflection: the category `C`, the signature `sig C id` and the
interpretation functor. -/
structure RCtx where
  C : Expr
  S : Expr
  /-- The free braided category `S.FreeBraided`. -/
  S' : Expr
  interp : Expr
  /-- The free object reading an object of `C`. -/
  obj : Expr → MetaM Expr
  /-- An opaque arrow `e`: its coupon, and a proof that `interp` maps it to `e`. -/
  atom : Expr → MetaM (Expr × Expr)
  /-- Whether to build the transport proofs (a refutation needs only the free morphisms). -/
  proofs : Bool := true

/-- A transport proof, or a placeholder when `K` builds none. -/
def RCtx.pf (K : RCtx) (k : MetaM Expr) : MetaM Expr :=
  if K.proofs then k else pure (mkConst ``True.intro)

/-- The object of the free braided category reading `X`: tensor products and units of `C` become
those of the free category, and any other object `X` becomes `FreeBraided.of X`. -/
partial def freeObj (S S' : Expr) (X : Expr) : MetaM Expr := do
  let X ← instantiateMVars X
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then
    return ← mkAppM ``MonoidalCategoryStruct.tensorObj
      #[← freeObj S S' (X.getArg! 3), ← freeObj S S' (X.getArg! 4)]
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 then
    return ← mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[S', none, none]
  let X' ← whnfR X
  if X' != X then return ← freeObj S S' X'
  mkAppOptM ``FreeBraided.of #[S, X]

/-- The formal word of an object of `C`: tensor products and units are read, anything else is a
generating object. -/
partial def word (C X : Expr) : MetaM Expr := do
  let X ← instantiateMVars X
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then
    return ← mkAppM ``FreeMonoidalCategory.tensor #[← word C (X.getArg! 3), ← word C (X.getArg! 4)]
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 then
    return ← mkAppOptM ``FreeMonoidalCategory.unit #[C]
  let X' ← whnfR X
  if X' != X then return ← word C X'
  mkAppM ``FreeMonoidalCategory.of #[X]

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

/-- A free morphism `f'` and a proof of `(interp C id).map f' = e`. -/
partial def reify (K : RCtx) (e : Expr) : MetaM (Expr × Expr) := do
  let e ← instantiateMVars e
  let fn := e.getAppFn
  let n := fn.constName?.getD .anonymous
  let nargs := e.getAppNumArgs
  if n == ``CategoryStruct.comp && nargs == 7 then
    let (f, pf) ← reify K (e.getArg! 5)
    let (g, pg) ← reify K (e.getArg! 6)
    return (← mkAppM ``CategoryStruct.comp #[f, g], ← K.pf (mkAppM ``map_comp #[pf, pg]))
  if n == ``CategoryStruct.id && nargs == 3 then
    let X ← K.obj (e.getArg! 2)
    return (← mkAppM ``CategoryStruct.id #[X], ← K.pf (mkAppM ``map_id #[X]))
  if n == ``MonoidalCategoryStruct.whiskerLeft && nargs == 7 then
    let X ← K.obj (e.getArg! 3)
    let (f, pf) ← reify K (e.getArg! 6)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerLeft #[X, f],
      ← K.pf (mkAppM ``map_whiskerLeft #[X, pf]))
  if n == ``MonoidalCategoryStruct.whiskerRight && nargs == 7 then
    let Z ← K.obj (e.getArg! 6)
    let (f, pf) ← reify K (e.getArg! 5)
    return (← mkAppM ``MonoidalCategoryStruct.whiskerRight #[f, Z],
      ← K.pf (mkAppM ``map_whiskerRight #[pf, Z]))
  if n == ``MonoidalCategoryStruct.tensorHom && nargs == 9 then
    let (f, pf) ← reify K (e.getArg! 7)
    let (g, pg) ← reify K (e.getArg! 8)
    return (← mkAppM ``MonoidalCategoryStruct.tensorHom #[f, g],
      ← K.pf (mkAppM ``map_tensorHom #[pf, pg]))
  if (n == ``Iso.hom || n == ``Iso.inv) && nargs == 5 then
    let hom := n == ``Iso.hom
    let i ← instantiateMVars (e.getArg! 4)
    let m := i.getAppFn.constName?.getD .anonymous
    let k := i.getAppNumArgs
    let struct (isoN : Name) (lemH lemI : Name) (objs : List Nat) : MetaM (Option (Expr × Expr)) := do
      let Xs ← objs.mapM fun j => K.obj (i.getArg! j)
      let fi ← mkAppM isoN Xs.toArray
      let f ← mkAppM (if hom then ``Iso.hom else ``Iso.inv) #[fi]
      return some (f, ← K.pf (mkAppM (if hom then lemH else lemI) Xs.toArray))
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
      return (f, ← K.pf do mkEqTrans pf (← mkEqSymm h))
  if unfoldHeads.contains n then
    if let some e' ← unfoldOnce? e then return ← reify K e'
  -- An opaque arrow: a coupon, interpreted by the original term.
  K.atom e

/-- The coupon `univHom P Q e` of `sig C id` for an opaque arrow `e : P ⟶ Q`. -/
def univAtom (obj : Expr → MetaM Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let (P, Q) ← homEnds e
  let P' ← obj P
  let Q' ← obj Q
  return (← mkAppM ``univHom #[P', Q', e], ← mkAppM ``map_univHom #[P', Q', e])

/-- `n` at the universe levels `v` (morphisms), `u` (objects) and `w` (coupon indices), matched by
parameter name. -/
def cstVU (n : Name) (v u : Level) (w : Level := .max u v) : MetaM Expr := do
  let ci ← getConstInfo n
  let ls ← ci.levelParams.mapM fun p =>
    if p == `v then pure v else if p == `u then pure u else if p == `w then pure w
    else throwError "diagram_reflect: unexpected universe {p} of {n}"
  return mkConst n ls

/-- The category of a morphism `e` of a braided category: `C`, its instances, the levels `v` and
`u`, and the type `Arrow C`. -/
def braidedOf (e : Expr) : MetaM (Expr × Expr × Expr × Expr × Level × Level × Expr) := do
  let (X, _) ← homEnds e
  let C ← inferType X
  let .sort (.succ u) ← whnf (← inferType C) | throwError "diagram_reflect: universe of {C}"
  let .sort (.succ v) ← whnf (← inferType (← inferType e)) |
    throwError "diagram_reflect: universe of morphisms of {C}"
  let cat ← synthInstance (mkApp (mkConst ``Category [v, u]) C)
  let mon ← synthInstance (mkApp2 (mkConst ``MonoidalCategory [v, u]) C cat)
  let br ← synthInstance (mkApp3 (mkConst ``BraidedCategory [v, u]) C cat mon)
  return (C, cat, mon, br, v, u, mkApp3 (← cstVU ``Arrow v u) C cat mon)

/-- The reflection context of a morphism `e : X ⟶ Y` of a braided category, over all arrows. -/
def rctx (e : Expr) : MetaM RCtx := do
  let (C, cat, mon, br, v, u, arrow) ← braidedOf e
  let A ← mkAppOptM ``id #[arrow]
  let S := mkApp5 (← cstVU ``sig v u) C cat mon arrow A
  let S' ← mkAppM ``TensorSignature.FreeBraided #[S]
  return { C, S, S', interp := mkAppN (← cstVU ``interp v u) #[C, cat, mon, br, arrow, A],
           obj := freeObj S S', atom := univAtom (freeObj S S') }

/-- `diagram_reflect` replaces a goal `lhs = rhs` between morphisms of a braided monoidal category
`C` by the same equation in Tau Ceti's free braided category `(sig C id).FreeBraided`.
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
