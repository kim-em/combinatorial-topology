module

public meta import Diagram.Conventional.Collage
public import Diagram.Conventional.Collage
public meta import Diagram.Tactic.MathlibCompat
public import Diagram.Tactic.MathlibCompat
public import Diagram.Conventional.CoherenceLemmas
public meta import DiagramCoherence

/-!
# Coherence for left actions, through the collage bicategory

`proveActionCoherent l r` proves an equation `l = r` between morphisms of `D` (for a
`MonoidalLeftAction C D`) whose two sides have the same string diagram in the collage bicategory
`Collage C D` (`Diagram.Conventional.Collage`): they may differ by associators and unitors of `C`
and of the action (`α_`, `λ_`, `ρ_`, `αₗ`, `λₗ`), by functoriality of `⊵ₗ`, `⊴ₗ`, `◁`, `▷` and by
reassociation, but not by interchange.

The translation `T` sends

* objects: `c ⊗ c' ↦ c ≫ c'`, `𝟙_ C ↦ 𝟙 act`, `c ⊙ₗ d ↦ c ≫ d`, other objects to the atoms
  `ofC c : act ⟶ act`, `ofD d : act ⟶ mod`;
* morphisms: `≫`, `𝟙`, `c ◁ φ`, `φ ▷ c`, `c ⊴ₗ g ↦ c ◁ g`, `φ ⊵ₗ d ↦ φ ▷ d`, the structural
  isomorphisms to the bicategorical ones, and every other morphism to an atom `atomC`/`atomD`.

It is the identity up to definitional unfolding: `downD (T e) ≡ e`.  So the proof of `l = r` is
`Collage.eqD h` for the proof `h : T l = T r` produced by Mathlib's `bicategory`, at the type
`l = r` (checked by `isDefEq` here and by the kernel).  No evaluation lemma is re-proved: the
collage is an honest `Bicategory` instance.
-/

public meta section

namespace Diagram.Tactic.ActionCoherence

open Lean Meta
open CategoryTheory MonoidalCategory
open Diagram.Conventional

/-- The data of a left action read off a goal, with the collage bicategory `B = Collage C D` and
the constants applied to their implicit arguments, so that the translation builds terms with
explicit arguments (no unification) and with the canonical instances of the bicategory (those
the compiled coherence prover reads). -/
structure ActCtx where
  /-- The acting monoidal category. -/
  C : Expr
  /-- The category acted on. -/
  D : Expr
  /-- `act : Collage C D`. -/
  act : Expr
  /-- `mod : Collage C D`. -/
  mod : Expr
  /-- `Collage C D` -/
  B : Expr
  /-- Its `Bicategory` instance. -/
  inst : Expr
  /-- The universes of the bicategory: 2-cells, 1-cells, objects. -/
  w : Level
  v : Level
  u : Level
  /-- `Collage.ofC`, `ofD`, `atomC`, `atomD`, applied to the categories and their instances. -/
  ofC : Expr
  ofD : Expr
  atomC : Expr
  atomD : Expr
  /-- `Collage.eqD`, applied likewise. -/
  eqD : Expr

/-- The contexts built so far. -/
initialize actCtxCache : IO.Ref (Array ActCtx) ← IO.mkRef #[]

/-- Build the context for `C` acting on `D` (instances by synthesis; cached, and rebuilt if its
instances are not in scope). -/
def ActCtx.mk' (C D : Expr) : MetaM ActCtx := do
  let lctx ← getLCtx
  if let some K := (← actCtxCache.get).find? fun K =>
      K.C == C && K.D == D && !(K.inst.hasAnyFVar (!lctx.contains ·)) &&
        !(K.act.hasAnyFVar (!lctx.contains ·)) then
    return K
  let pre : Array (Option Expr) := #[C, none, none, D, none, none]
  let act ← mkAppOptM ``Collage.act pre
  let mod ← mkAppOptM ``Collage.mod pre
  let B ← inferType act
  let inst ← synthInstance (mkApp (mkConst ``Bicategory [← mkFreshLevelMVar, ← mkFreshLevelMVar,
    ← mkFreshLevelMVar]) B)
  let instTy ← instantiateMVars (← inferType inst)
  let [w, v, u] := instTy.getAppFn.constLevels! | throwError "action coherence: universes"
  let ofC ← mkAppOptM ``Collage.ofC pre
  let ofD ← mkAppOptM ``Collage.ofD pre
  let atomC ← mkAppOptM ``Collage.atomC pre
  let atomD ← mkAppOptM ``Collage.atomD pre
  let eqD ← mkAppOptM ``Collage.eqD pre
  let K : ActCtx := { C, D, act, mod, B, inst, w, v, u, ofC, ofD, atomC, atomD, eqD }
  actCtxCache.modify fun a => (if a.size > 64 then #[] else a).push K
  return K

/-- The last `n` arguments of an application. -/
private def lastArgs (e : Expr) (n : Nat) : Array Expr :=
  let args := e.getAppArgs
  args.extract (args.size - n) args.size

/-- Is `e` an application of `n` with at least `k` arguments? -/
private def isApp (e : Expr) (n : Name) (k : Nat) : Bool :=
  e.isAppOf n && e.getAppNumArgs ≥ k

/-- The iso underlying `Iso.hom i` / `Iso.inv i` (or their projection forms), and which. -/
private def isoPart? (e : Expr) : Option (Expr × Bool) :=
  if isApp e ``Iso.hom 5 then some (e.appArg!, true)
  else if isApp e ``Iso.inv 5 then some (e.appArg!, false)
  else match e with
    | .proj ``Iso 0 i => some (i, true)
    | .proj ``Iso 1 i => some (i, false)
    | _ => none

variable (K : ActCtx)

/-! ### Terms of the collage with explicit arguments -/

private def cs1 : Expr := mkApp2 (mkConst ``Bicategory.toCategoryStruct [K.w, K.v, K.u]) K.B K.inst
/-- The 1-cell composite `f ≫ g` for `f : a ⟶ b`, `g : b ⟶ c`. -/
private def comp1 (a b c f g : Expr) : Expr :=
  mkAppN (mkConst ``CategoryStruct.comp [K.v, K.u]) #[K.B, cs1 K, a, b, c, f, g]
private def id1 (a : Expr) : Expr := mkApp3 (mkConst ``CategoryStruct.id [K.v, K.u]) K.B (cs1 K) a
/-- The hom-category `a ⟶ b`: its type, `Category` and `CategoryStruct` instances. -/
private def hom1 (a b : Expr) : Expr :=
  mkApp4 (mkConst ``Quiver.Hom [K.v, K.u]) K.B
    (mkApp2 (mkConst ``CategoryStruct.toQuiver [K.v, K.u]) K.B (cs1 K)) a b
private def homCat (a b : Expr) : Expr :=
  mkApp4 (mkConst ``Bicategory.homCategory [K.w, K.v, K.u]) K.B K.inst a b
private def cs2 (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Category.toCategoryStruct [K.w, K.v]) (hom1 K a b) (homCat K a b)

/-- A translated 2-cell of the hom-category `a ⟶ b`, from the 1-cell `src` to `tgt`. -/
structure Cell where
  e : Expr
  src : Expr
  tgt : Expr

private def comp2 (a b : Expr) (η θ : Cell) : Cell :=
  { e := mkAppN (mkConst ``CategoryStruct.comp [K.w, K.v])
      #[hom1 K a b, cs2 K a b, η.src, η.tgt, θ.tgt, η.e, θ.e], src := η.src, tgt := θ.tgt }
private def id2 (a b f : Expr) : Cell :=
  { e := mkApp3 (mkConst ``CategoryStruct.id [K.w, K.v]) (hom1 K a b) (cs2 K a b) f,
    src := f, tgt := f }
private def wl (a b c f : Expr) (η : Cell) : Cell :=
  { e := mkAppN (mkConst ``Bicategory.whiskerLeft [K.w, K.v, K.u])
      #[K.B, K.inst, a, b, c, f, η.src, η.tgt, η.e],
    src := comp1 K a b c f η.src, tgt := comp1 K a b c f η.tgt }
private def wr (a b c : Expr) (η : Cell) (h : Expr) : Cell :=
  { e := mkAppN (mkConst ``Bicategory.whiskerRight [K.w, K.v, K.u])
      #[K.B, K.inst, a, b, c, η.src, η.tgt, η.e, h],
    src := comp1 K a b c η.src h, tgt := comp1 K a b c η.tgt h }
/-- `i.hom` or `i.inv` for an isomorphism `i : src ≅ tgt` of the hom-category `a ⟶ b`. -/
private def isoPick (a b i src tgt : Expr) (hom : Bool) : Cell :=
  let (s, t) := if hom then (src, tgt) else (tgt, src)
  { e := mkApp5 (mkConst (if hom then ``Iso.hom else ``Iso.inv) [K.w, K.v]) (hom1 K a b)
      (homCat K a b) src tgt i, src := s, tgt := t }
private def assoc (a b c d f g h : Expr) (hom : Bool) : Cell :=
  isoPick K a d (mkAppN (mkConst ``Bicategory.associator [K.w, K.v, K.u])
      #[K.B, K.inst, a, b, c, d, f, g, h])
    (comp1 K a c d (comp1 K a b c f g) h) (comp1 K a b d f (comp1 K b c d g h)) hom
private def leftU (a b f : Expr) (hom : Bool) : Cell :=
  isoPick K a b (mkApp5 (mkConst ``Bicategory.leftUnitor [K.w, K.v, K.u]) K.B K.inst a b f)
    (comp1 K a a b (id1 K a) f) f hom
private def rightU (a b f : Expr) (hom : Bool) : Cell :=
  isoPick K a b (mkApp5 (mkConst ``Bicategory.rightUnitor [K.w, K.v, K.u]) K.B K.inst a b f)
    (comp1 K a b b f (id1 K b)) f hom

/-! ### The translation -/

/-- Translate an object of `C` to a 1-cell `act ⟶ act`. -/
partial def obj1C (c : Expr) : MetaM Expr := do
  let c ← instantiateMVars c
  if isApp c ``MonoidalCategoryStruct.tensorObj 5 then
    let #[x, y] := lastArgs c 2 | unreachable!
    return comp1 K K.act K.act K.act (← obj1C x) (← obj1C y)
  if isApp c ``MonoidalCategoryStruct.tensorUnit 3 then
    return id1 K K.act
  return mkApp K.ofC c

/-- Translate an object of `D` to a 1-cell `act ⟶ mod`. -/
partial def obj1D (d : Expr) : MetaM Expr := do
  let d ← instantiateMVars d
  if isApp d ``MonoidalLeftActionStruct.actionObj 2 then
    let #[c, d'] := lastArgs d 2 | unreachable!
    return comp1 K K.act K.act K.mod (← obj1C K c) (← obj1D d')
  return mkApp K.ofD d

/-- Source and target of a morphism. -/
def homEnds (e : Expr) : MetaM (Expr × Expr) := do
  match (← whnfR (← instantiateMVars (← inferType e))).getAppFnArgs with
  | (``Quiver.Hom, #[_, _, X, Y]) => return (X, Y)
  | _ => throwError "action coherence: {e} is not a morphism"

/-- Translate a morphism of `C` to a 2-cell between 1-cells `act ⟶ act`. -/
partial def mor2C (φ : Expr) : MetaM Cell := do
  let φ ← instantiateMVars φ
  let a := K.act
  if isApp φ ``CategoryStruct.comp 7 then
    let #[f, g] := lastArgs φ 2 | unreachable!
    return comp2 K a a (← mor2C f) (← mor2C g)
  if isApp φ ``CategoryStruct.id 3 then
    return id2 K a a (← obj1C K φ.appArg!)
  if isApp φ ``MonoidalCategoryStruct.whiskerLeft 7 then
    let args := φ.getAppArgs
    return wl K a a a (← obj1C K args[3]!) (← mor2C args[6]!)
  if isApp φ ``MonoidalCategoryStruct.whiskerRight 7 then
    let args := φ.getAppArgs
    return wr K a a a (← mor2C args[5]!) (← obj1C K args[6]!)
  if let some (i, hom) := isoPart? φ then
    if isApp i ``MonoidalCategoryStruct.associator 6 then
      let #[x, y, z] := lastArgs i 3 | unreachable!
      return assoc K a a a a (← obj1C K x) (← obj1C K y) (← obj1C K z) hom
    if isApp i ``MonoidalCategoryStruct.leftUnitor 4 then
      return leftU K a a (← obj1C K i.appArg!) hom
    if isApp i ``MonoidalCategoryStruct.rightUnitor 4 then
      return rightU K a a (← obj1C K i.appArg!) hom
  let (X, Y) ← homEnds φ
  let (X', Y') := (← obj1C K X, ← obj1C K Y)
  return { e := mkApp3 K.atomC X' Y' φ, src := X', tgt := Y' }

/-- Translate a morphism of `D` to a 2-cell between 1-cells `act ⟶ mod`. -/
partial def mor2D (e : Expr) : MetaM Cell := do
  let e ← instantiateMVars e
  let (a, m) := (K.act, K.mod)
  if isApp e ``CategoryStruct.comp 7 then
    let #[f, g] := lastArgs e 2 | unreachable!
    return comp2 K a m (← mor2D f) (← mor2D g)
  if isApp e ``CategoryStruct.id 3 then
    return id2 K a m (← obj1D K e.appArg!)
  if isApp e ``MonoidalLeftActionStruct.actionHomRight 4 then
    let args := e.getAppArgs
    let c := args[args.size - 4]!
    return wl K a a m (← obj1C K c) (← mor2D e.appArg!)
  if isApp e ``MonoidalLeftActionStruct.actionHomLeft 2 then
    let #[φ, d] := lastArgs e 2 | unreachable!
    return wr K a a m (← mor2C K φ) (← obj1D K d)
  if let some (i, hom) := isoPart? e then
    if isApp i ``MonoidalLeftActionStruct.actionAssocIso 3 then
      let #[x, y, d] := lastArgs i 3 | unreachable!
      return assoc K a a a m (← obj1C K x) (← obj1C K y) (← obj1D K d) hom
    if isApp i ``MonoidalLeftActionStruct.actionUnitIso 1 then
      return leftU K a m (← obj1D K i.appArg!) hom
  let (X, Y) ← homEnds e
  let (X', Y') := (← obj1D K X, ← obj1D K Y)
  return { e := mkApp3 K.atomD X' Y' e, src := X', tgt := Y' }

register_option diagram.actionCoherence.check : Bool := {
  defValue := false
  descr := "diagram tactics: check by `isDefEq` that the translation of an action coherence goal \
    into the collage bicategory is definitionally the identity (the kernel checks it anyway; \
    for debugging the translation)"
}

/-- Prove `l = r` (morphisms of `D`) by coherence in the collage bicategory. -/
def proveActionCoherent (C l r : Expr) : MetaM Expr := do
  let D ← (do let (X, _) ← homEnds l; inferType X)
  let K ← ActCtx.mk' C D
  let tl ← mor2D K l
  let tr ← mor2D K r
  -- The compiled prover first (`DiagramCoherence.Bicategory`, unless the option
  -- `diagram.compiledCoherence` of `Diagram.Conventional.Layered` is off), `bicategory` as the
  -- fallback.
  let compiled := (← getOptions).getBool `diagram.compiledCoherence true
  let q ← match ← if compiled then Diagram.Coherence.Bicat.prove? tl.e tr.e else pure none with
    | some q => pure q
    | none =>
      let m ← mkFreshExprMVar (← mkEq tl.e tr.e)
      try MathlibCompat.closeByBicategory m.mvarId!
      catch ex => throwError "action coherence: the two sides are not equal up to coherence of \
        the action:{indentExpr l}\nand{indentExpr r}\n{ex.toMessageData}"
      instantiateMVars m
  -- `eqD q : downD tl = downD tr`, which is `l = r` up to unfolding the translation.
  let pf := mkAppN K.eqD #[tl.src, tl.tgt, tl.e, tr.e, q]
  let ty ← mkEq l r
  if diagram.actionCoherence.check.get (← getOptions) then
    unless ← isDefEq (← inferType pf) ty do
      throwError "action coherence: internal error, the translation of{indentExpr l}\nor\
        {indentExpr r}\nis not definitionally the identity"
  mkExpectedTypeHint pf ty

end Diagram.Tactic.ActionCoherence
