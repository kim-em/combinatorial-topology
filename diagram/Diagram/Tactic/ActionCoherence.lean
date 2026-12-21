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

/-- The data of a left action read off a goal. -/
structure ActCtx where
  /-- The acting monoidal category. -/
  C : Expr
  /-- The category acted on. -/
  D : Expr
  /-- `act : Collage C D`. -/
  act : Expr

/-- Build the context for `C` acting on `D` (instances by synthesis). -/
def ActCtx.mk' (C D : Expr) : MetaM ActCtx := do
  let act ← mkAppOptM ``Collage.act #[C, none, none, D, none, none]
  return ⟨C, D, act⟩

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

/-- Translate an object of `C` to a 1-cell `act ⟶ act`. -/
partial def obj1C (c : Expr) : MetaM Expr := do
  let c ← instantiateMVars c
  if isApp c ``MonoidalCategoryStruct.tensorObj 5 then
    let #[x, y] := lastArgs c 2 | unreachable!
    return ← mkAppM ``CategoryStruct.comp #[← obj1C x, ← obj1C y]
  if isApp c ``MonoidalCategoryStruct.tensorUnit 3 then
    return ← mkAppM ``CategoryStruct.id #[K.act]
  mkAppOptM ``Collage.ofC #[K.C, none, none, K.D, none, none, c]

/-- Translate an object of `D` to a 1-cell `act ⟶ mod`. -/
partial def obj1D (d : Expr) : MetaM Expr := do
  let d ← instantiateMVars d
  if isApp d ``MonoidalLeftActionStruct.actionObj 2 then
    let #[c, d'] := lastArgs d 2 | unreachable!
    return ← mkAppM ``CategoryStruct.comp #[← obj1C K c, ← obj1D d']
  mkAppOptM ``Collage.ofD #[K.C, none, none, K.D, none, none, d]

/-- Source and target of a morphism. -/
def homEnds (e : Expr) : MetaM (Expr × Expr) := do
  match (← whnfR (← instantiateMVars (← inferType e))).getAppFnArgs with
  | (``Quiver.Hom, #[_, _, X, Y]) => return (X, Y)
  | _ => throwError "action coherence: {e} is not a morphism"

/-- Translate a morphism of `C` to a 2-cell between 1-cells `act ⟶ act`. -/
partial def mor2C (φ : Expr) : MetaM Expr := do
  let φ ← instantiateMVars φ
  if isApp φ ``CategoryStruct.comp 7 then
    let #[f, g] := lastArgs φ 2 | unreachable!
    return ← mkAppM ``CategoryStruct.comp #[← mor2C f, ← mor2C g]
  if isApp φ ``CategoryStruct.id 3 then
    return ← mkAppM ``CategoryStruct.id #[← obj1C K φ.appArg!]
  if isApp φ ``MonoidalCategoryStruct.whiskerLeft 7 then
    let args := φ.getAppArgs
    return ← mkAppM ``Bicategory.whiskerLeft #[← obj1C K args[3]!, ← mor2C args[6]!]
  if isApp φ ``MonoidalCategoryStruct.whiskerRight 7 then
    let args := φ.getAppArgs
    return ← mkAppM ``Bicategory.whiskerRight #[← mor2C args[5]!, ← obj1C K args[6]!]
  if let some (i, hom) := isoPart? φ then
    let pick (j : Expr) : MetaM Expr := mkAppM (if hom then ``Iso.hom else ``Iso.inv) #[j]
    if isApp i ``MonoidalCategoryStruct.associator 6 then
      let #[x, y, z] := lastArgs i 3 | unreachable!
      return ← pick (← mkAppM ``Bicategory.associator #[← obj1C K x, ← obj1C K y, ← obj1C K z])
    if isApp i ``MonoidalCategoryStruct.leftUnitor 4 then
      return ← pick (← mkAppM ``Bicategory.leftUnitor #[← obj1C K i.appArg!])
    if isApp i ``MonoidalCategoryStruct.rightUnitor 4 then
      return ← pick (← mkAppM ``Bicategory.rightUnitor #[← obj1C K i.appArg!])
  let (X, Y) ← homEnds φ
  mkAppOptM ``Collage.atomC #[K.C, none, none, K.D, none, none, ← obj1C K X, ← obj1C K Y, φ]

/-- Translate a morphism of `D` to a 2-cell between 1-cells `act ⟶ mod`. -/
partial def mor2D (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if isApp e ``CategoryStruct.comp 7 then
    let #[f, g] := lastArgs e 2 | unreachable!
    return ← mkAppM ``CategoryStruct.comp #[← mor2D f, ← mor2D g]
  if isApp e ``CategoryStruct.id 3 then
    return ← mkAppM ``CategoryStruct.id #[← obj1D K e.appArg!]
  if isApp e ``MonoidalLeftActionStruct.actionHomRight 4 then
    let args := e.getAppArgs
    let c := args[args.size - 4]!
    return ← mkAppM ``Bicategory.whiskerLeft #[← obj1C K c, ← mor2D e.appArg!]
  if isApp e ``MonoidalLeftActionStruct.actionHomLeft 2 then
    let #[φ, d] := lastArgs e 2 | unreachable!
    return ← mkAppM ``Bicategory.whiskerRight #[← mor2C K φ, ← obj1D K d]
  if let some (i, hom) := isoPart? e then
    let pick (j : Expr) : MetaM Expr := mkAppM (if hom then ``Iso.hom else ``Iso.inv) #[j]
    if isApp i ``MonoidalLeftActionStruct.actionAssocIso 3 then
      let #[x, y, d] := lastArgs i 3 | unreachable!
      return ← pick (← mkAppM ``Bicategory.associator #[← obj1C K x, ← obj1C K y, ← obj1D K d])
    if isApp i ``MonoidalLeftActionStruct.actionUnitIso 1 then
      return ← pick (← mkAppM ``Bicategory.leftUnitor #[← obj1D K i.appArg!])
  let (X, Y) ← homEnds e
  mkAppOptM ``Collage.atomD #[K.C, none, none, K.D, none, none, ← obj1D K X, ← obj1D K Y, e]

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
  let q ← match ← if compiled then Diagram.Coherence.Bicat.prove? tl tr else pure none with
    | some q => pure q
    | none =>
      let m ← mkFreshExprMVar (← mkEq tl tr)
      try MathlibCompat.closeByBicategory m.mvarId!
      catch ex => throwError "action coherence: the two sides are not equal up to coherence of \
        the action:{indentExpr l}\nand{indentExpr r}\n{ex.toMessageData}"
      instantiateMVars m
  let pf ← mkAppM ``Collage.eqD #[q]
  let ty ← mkEq l r
  unless ← isDefEq (← inferType pf) ty do
    throwError "action coherence: internal error, the translation of{indentExpr l}\nor\
      {indentExpr r}\nis not definitionally the identity"
  mkExpectedTypeHint pf ty

end Diagram.Tactic.ActionCoherence
