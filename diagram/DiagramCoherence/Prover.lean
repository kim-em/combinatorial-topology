module

public import Lean

/-!
# A compiled coherence prover for windowed diagram steps

The windowed moves of `Diagram.Conventional.Layered` produce goals `lhs = rhs` between short
composites of whiskered atoms and structural morphisms (associators, unitors, identities,
`⊗𝟙.hom`).  Mathlib's `monoidal` closes them, but it is imported tactic code and so runs in the
interpreter.  This module imports only `Lean`, so `precompileModules` compiles it to native code
without compiling any Mathlib module.  It refers to Mathlib and to
`Diagram.Conventional.CoherenceLemmas` by constant name only, so the environment where it runs
must contain those modules.

Decision procedure:

1. **Normalise** each side into a chain `p₁ ≫ (p₂ ≫ ⋯)` of *pieces*. A piece is either
   structural (anything `lift?` accepts) or a *canonical layer* `l₁ ◁ ⋯ ◁ (a ▷ r₁ ▷ ⋯)` whose
   whiskering objects are atomic.  Mathlib's `tensor_whiskerLeft`, `id_whiskerLeft`,
   `whiskerRight_tensor`, `whiskerRight_id`, `whisker_assoc`, `whiskerLeft_comp`,
   `comp_whiskerRight` and `tensorHom_def` do the rewriting, and every step is proved.
2. **Group** the chain as `s₀ ≫ ℓ₁ ≫ s₁ ≫ ⋯ ≫ ℓₙ ≫ sₙ`, with `𝟙` where two layers meet.
3. **Compare**: both sides must have the same layers.  Each pair of structural gaps is proved
   equal by reflection: both are lifted to formal morphisms of `FreeMonoidalCategory C`, which is
   thin, and `free_coherence` relates their projections, which are the gaps up to unfolding.

The prover returns `none` when the goal is outside this fragment, for example when the layers
differ or a morphism cannot be lifted.  The caller then falls back to Mathlib's `monoidal`.
The proof it returns relies on definitional unfolding (`projectMapAux`, the
`MonoidalCoherence` instances), so the caller must check it, e.g. by adding it as an
auxiliary theorem, and fall back if the kernel rejects it.
-/

public section

namespace Diagram.Coherence

open Lean Meta

/-! ## Names -/

private def nmComp := `CategoryTheory.CategoryStruct.comp
private def nmId := `CategoryTheory.CategoryStruct.id
private def nmWL := `CategoryTheory.MonoidalCategoryStruct.whiskerLeft
private def nmWR := `CategoryTheory.MonoidalCategoryStruct.whiskerRight
private def nmTensorHom := `CategoryTheory.MonoidalCategoryStruct.tensorHom
private def nmTensorObj := `CategoryTheory.MonoidalCategoryStruct.tensorObj
private def nmUnit := `CategoryTheory.MonoidalCategoryStruct.tensorUnit
private def nmAssoc := `CategoryTheory.MonoidalCategoryStruct.associator
private def nmLeftU := `CategoryTheory.MonoidalCategoryStruct.leftUnitor
private def nmRightU := `CategoryTheory.MonoidalCategoryStruct.rightUnitor
private def nmIsoHom := `CategoryTheory.Iso.hom
private def nmIsoInv := `CategoryTheory.Iso.inv
private def nmIsoRefl := `CategoryTheory.Iso.refl
private def nmIsoTrans := `CategoryTheory.Iso.trans
private def nmIsoSymm := `CategoryTheory.Iso.symm
private def nmWLIso := `CategoryTheory.MonoidalCategory.whiskerLeftIso
private def nmWRIso := `CategoryTheory.MonoidalCategory.whiskerRightIso
private def nmTensorIso := `CategoryTheory.MonoidalCategory.tensorIso
private def nmCohIso := `CategoryTheory.MonoidalCoherence.iso
private def nmMonComp := `CategoryTheory.monoidalComp
private def nmFree := `CategoryTheory.FreeMonoidalCategory
private def nmLem (s : String) : Name := .str `Diagram.Conventional.Coherence s
private def nmMC (s : String) : Name := .str `CategoryTheory.MonoidalCategory s

/-! ## Lifting structural morphisms to the free monoidal category -/

/-- A category: its object type `C : Type u` and its instances.  The chain, grouping and
comparison code below only needs this, so the bicategory prover reuses it for hom-categories. -/
structure Cat where
  C : Expr
  u : Level
  v : Level
  /-- `Category C` -/
  cat : Expr
  /-- `@Quiver.Hom C q`, as in the goal -/
  hom : Expr
  /-- `Category.toCategoryStruct C cat` -/
  cs : Expr

/-- What the prover needs to know about the monoidal category. -/
structure Ctx extends Cat where
  /-- `MonoidalCategory C` -/
  mon : Expr
  /-- `MonoidalCategory.toMonoidalCategoryStruct C cat mon` -/
  st : Expr

instance : CoeOut Ctx Cat := ⟨Ctx.toCat⟩

/-- The prover only reads operations whose instance arguments are syntactically those of the
context (`Ctx.cs`, `Ctx.st`, `Ctx.cat`, `Ctx.mon`); anything else is an atom.  So every
definitional unfolding its proofs rely on is a plain unfolding of the operations, with no
instance diamond for the kernel to resolve. -/
@[inline] def Ctx.at (e : Expr) (i : Nat) (inst : Expr) : Bool := e.getArg! i == inst

private def freeC (x : Ctx) : Expr := mkApp (mkConst nmFree [x.u]) x.C

/-- The formal object of `X`: tensor products and units are read, everything else is `of X`. -/
partial def liftObj (x : Ctx) (X : Expr) : Expr :=
  if X.isAppOfArity nmTensorObj 5 && Ctx.at X 2 x.st then
    mkApp3 (mkConst (.str nmFree "tensor") [x.u]) x.C (liftObj x (X.getArg! 3))
      (liftObj x (X.getArg! 4))
  else if X.isAppOfArity nmUnit 3 && Ctx.at X 2 x.st then
    mkApp (mkConst (.str nmFree "unit") [x.u]) x.C
  else mkApp2 (mkConst (.str nmFree "of") [x.u]) x.C X

/-- A formal morphism with its formal ends. -/
structure FHom where
  e : Expr
  src : Expr
  tgt : Expr

private def hc (x : Ctx) (s : String) : Expr :=
  mkApp (mkConst (.str (.str nmFree "Hom") s) [x.u]) x.C

private def fId (x : Ctx) (X : Expr) : FHom := { e := mkApp (hc x "id") X, src := X, tgt := X }

private def fComp (x : Ctx) (f g : FHom) : FHom :=
  { e := mkApp5 (hc x "comp") f.src f.tgt g.tgt f.e g.e, src := f.src, tgt := g.tgt }

private def fTensor (x : Ctx) (X Y : Expr) : Expr :=
  mkApp3 (mkConst (.str nmFree "tensor") [x.u]) x.C X Y

private def fWL (x : Ctx) (X : Expr) (f : FHom) : FHom :=
  { e := mkApp4 (hc x "whiskerLeft") X f.src f.tgt f.e,
    src := fTensor x X f.src, tgt := fTensor x X f.tgt }

private def fWR (x : Ctx) (f : FHom) (Y : Expr) : FHom :=
  { e := mkApp4 (hc x "whiskerRight") f.src f.tgt f.e Y,
    src := fTensor x f.src Y, tgt := fTensor x f.tgt Y }

private def fTensorHom (x : Ctx) (f g : FHom) : FHom :=
  { e := mkApp6 (hc x "tensor") f.src g.src f.tgt g.tgt f.e g.e,
    src := fTensor x f.src g.src, tgt := fTensor x f.tgt g.tgt }

/-- Do two formal objects agree (syntactically, or up to reducible unfolding)?  Formal objects
are built by `liftObj`, so objects that the goal identifies only by unfolding an instance (the
self-action `c ⊙ₗ d`, which is `c ⊗ d` by `selfLeftAction`, is read as the atom `of (c ⊙ₗ d)`)
lift to different formal objects, and a formal composite across them would be ill typed. -/
private def fSame (X Y : Expr) : MetaM Bool := do
  if X == Y then return true
  withReducible <| isDefEq X Y

/-- `f ≫ g` of formal morphisms, if the ends meet (`fSame`). -/
private def fCompM (x : Ctx) (f g : FHom) : MetaM (Option FHom) := do
  unless ← fSame f.tgt g.src do
    trace[Diagram.coherence] "formal ends do not meet: {f.tgt} vs {g.src}"
    return none
  return some (fComp x f g)

/-- Unfold an instance `inst : MonoidalCoherence X Y` to its `iso` field. -/
private def cohIsoOf (inst : Expr) : MetaM (Option Expr) := do
  let inst' ← withReducibleAndInstances <| whnf inst
  -- `MonoidalCoherence.mk C cat X Y iso`
  if inst'.isAppOfArity `CategoryTheory.MonoidalCoherence.mk 5 then return some (inst'.getArg! 4)
  return none

mutual
  /-- Lift a structural morphism; `none` if it is not built from identities, associators,
  unitors, `⊗𝟙` and the monoidal operations. -/
  partial def liftHom? (x : Ctx) (e : Expr) : MetaM (Option FHom) := do
    let e := e.headBeta
    match e.getAppFn.constName?, e.getAppNumArgs with
    | some n, 3 => if n == nmId && Ctx.at e 1 x.cs then return some (fId x (liftObj x (e.getArg! 2))) else return none
    | some n, 7 =>
      if n == nmComp && Ctx.at e 1 x.cs then
        let some f ← liftHom? x (e.getArg! 5) | return none
        let some g ← liftHom? x (e.getArg! 6) | return none
        fCompM x f g
      else if n == nmWL && Ctx.at e 2 x.st then
        let some f ← liftHom? x (e.getArg! 6) | return none
        return some (fWL x (liftObj x (e.getArg! 3)) f)
      else if n == nmWR && Ctx.at e 2 x.st then
        let some f ← liftHom? x (e.getArg! 5) | return none
        return some (fWR x f (liftObj x (e.getArg! 6)))
      else return none
    | some n, 9 =>
      if n == nmTensorHom && Ctx.at e 2 x.st then
        let some f ← liftHom? x (e.getArg! 7) | return none
        let some g ← liftHom? x (e.getArg! 8) | return none
        return some (fTensorHom x f g)
      else if n == nmMonComp && Ctx.at e 1 x.cat then
        -- `f ⊗≫ g = f ≫ ⊗𝟙.hom ≫ g`
        let some f ← liftHom? x (e.getArg! 7) | return none
        let some g ← liftHom? x (e.getArg! 8) | return none
        let some i ← cohIsoOf (e.getArg! 6) | return none
        let some (c, _) ← liftIso? x i | return none
        let some cg ← fCompM x c g | return none
        fCompM x f cg
      else return none
    | some n, 5 =>
      if !Ctx.at e 1 x.cat then return none
      if n == nmIsoHom then return (← liftIso? x (e.getArg! 4)).map (·.1)
      else if n == nmIsoInv then return (← liftIso? x (e.getArg! 4)).map (·.2)
      else return none
    | _, _ => return none

  /-- Lift a structural isomorphism to its formal `hom` and `inv`. -/
  partial def liftIso? (x : Ctx) (i : Expr) : MetaM (Option (FHom × FHom)) := do
    let i := i.headBeta
    let some n := i.getAppFn.constName? | return none
    let k := i.getAppNumArgs
    if n == nmAssoc && k == 6 && Ctx.at i 2 x.st then
      let X := liftObj x (i.getArg! 3); let Y := liftObj x (i.getArg! 4)
      let Z := liftObj x (i.getArg! 5)
      let l := fTensor x (fTensor x X Y) Z; let r := fTensor x X (fTensor x Y Z)
      return some ({ e := mkApp3 (hc x "α_hom") X Y Z, src := l, tgt := r },
                   { e := mkApp3 (hc x "α_inv") X Y Z, src := r, tgt := l })
    else if n == nmLeftU && k == 4 && Ctx.at i 2 x.st then
      let X := liftObj x (i.getArg! 3)
      let l := fTensor x (mkApp (mkConst (.str nmFree "unit") [x.u]) x.C) X
      return some ({ e := mkApp (hc x "l_hom") X, src := l, tgt := X },
                   { e := mkApp (hc x "l_inv") X, src := X, tgt := l })
    else if n == nmRightU && k == 4 && Ctx.at i 2 x.st then
      let X := liftObj x (i.getArg! 3)
      let l := fTensor x X (mkApp (mkConst (.str nmFree "unit") [x.u]) x.C)
      return some ({ e := mkApp (hc x "ρ_hom") X, src := l, tgt := X },
                   { e := mkApp (hc x "ρ_inv") X, src := X, tgt := l })
    else if n == nmIsoRefl && k == 3 && Ctx.at i 1 x.cat then
      let X := liftObj x (i.getArg! 2)
      return some (fId x X, fId x X)
    else if n == nmIsoTrans && k == 7 && Ctx.at i 1 x.cat then
      let some (f, f') ← liftIso? x (i.getArg! 5) | return none
      let some (g, g') ← liftIso? x (i.getArg! 6) | return none
      let some fg ← fCompM x f g | return none
      let some gf ← fCompM x g' f' | return none
      return some (fg, gf)
    else if n == nmIsoSymm && k == 5 && Ctx.at i 1 x.cat then
      let some (f, f') ← liftIso? x (i.getArg! 4) | return none
      return some (f', f)
    else if n == nmWLIso && k == 7 && Ctx.at i 2 x.mon then
      let W := liftObj x (i.getArg! 3)
      let some (f, f') ← liftIso? x (i.getArg! 6) | return none
      return some (fWL x W f, fWL x W f')
    else if n == nmWRIso && k == 7 && Ctx.at i 2 x.mon then
      let W := liftObj x (i.getArg! 6)
      let some (f, f') ← liftIso? x (i.getArg! 5) | return none
      return some (fWR x f W, fWR x f' W)
    else if n == nmTensorIso && k == 9 && Ctx.at i 2 x.mon then
      let some (f, f') ← liftIso? x (i.getArg! 7) | return none
      let some (g, g') ← liftIso? x (i.getArg! 8) | return none
      return some (fTensorHom x f g, fTensorHom x f' g')
    else if n == nmCohIso && k == 5 && Ctx.at i 1 x.cat then
      let some i' ← cohIsoOf (i.getArg! 4) | return none
      -- The instance may be one for other (only definitionally equal) ends, such as
      -- `MonoidalCoherence.refl (c ⊗ d)` found for `c ⊗ d` and the self-action `c ⊙ₗ d`.
      let some (h, h') ← liftIso? x i' | return none
      unless (← fSame h.src (liftObj x (i.getArg! 2))) &&
          (← fSame h.tgt (liftObj x (i.getArg! 3))) do
        trace[Diagram.coherence] "coherence instance for other ends: {h.src} → {h.tgt}"
        return none
      return some (h, h')
    else return none
end

/-- The ends `(X, Y)` of a morphism `f : X ⟶ Y`. -/
def ends (f : Expr) : MetaM (Expr × Expr) := do
  let ty ← instantiateMVars (← inferType f)
  unless ty.isAppOfArity `Quiver.Hom 4 do throwError "diagram coherence: not a morphism {f}"
  return (ty.getArg! 2, ty.getArg! 3)

/-- The context of a morphism: the category, its universes and its instances. -/
def ctxOf (e : Expr) : MetaM Ctx := do
  let ty ← instantiateMVars (← inferType e)
  unless ty.isAppOfArity `Quiver.Hom 4 do throwError "diagram coherence: not a morphism"
  let C := ty.getArg! 0
  let q := ty.getArg! 1
  -- `CategoryStruct.toQuiver C (Category.toCategoryStruct C cat)`
  let cs := q.getArg! 1
  unless q.isAppOfArity `CategoryTheory.CategoryStruct.toQuiver 2 &&
      cs.isAppOfArity `CategoryTheory.Category.toCategoryStruct 2 do
    throwError "diagram coherence: unexpected category instance"
  let cat := cs.getArg! 1
  let [v, u] := cs.getAppFn.constLevels! | throwError "diagram coherence: universes"
  -- The monoidal instance, as it occurs in `e` (else synthesised).
  let isSt (t : Expr) :=
    t.isAppOfArity `CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct 3 &&
      t.getArg! 0 == C && t.getArg! 1 == cat
  let mon ← match e.find? isSt with
    | some st => pure (st.getArg! 2)
    | none => synthInstance (mkApp2 (mkConst `CategoryTheory.MonoidalCategory [v, u]) C cat)
  let st := mkApp3 (mkConst `CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct [v, u]) C cat mon
  return { C, u, v, cat, mon, hom := mkApp2 ty.getAppFn C q, cs, st }

/-! ## Terms with explicit arguments -/

section Build
variable (x : Cat)

def bComp (X Y Z f g : Expr) : Expr := mkAppN (mkConst nmComp [x.v, x.u]) #[x.C, x.cs, X, Y, Z, f, g]
def bId (X : Expr) : Expr := mkApp3 (mkConst nmId [x.v, x.u]) x.C x.cs X
/-- A lemma of `Diagram.Conventional.Coherence` over `C` and its `Category` instance. -/
def bLem (s : String) (args : Array Expr) : Expr :=
  mkAppN (mkConst (nmLem s) [x.v, x.u]) (#[x.C, x.cat] ++ args)
def bHomTy (X Y : Expr) : Expr := mkApp2 x.hom X Y
def bEq (X Y a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ x.v]) (bHomTy x X Y) a b
def bRefl (X Y a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ x.v]) (bHomTy x X Y) a
def bTrans (X Y a b c p q : Expr) : Expr :=
  mkAppN (mkConst ``Eq.trans [.succ x.v]) #[bHomTy x X Y, a, b, c, p, q]
def bSymm (X Y a b p : Expr) : Expr :=
  mkAppN (mkConst ``Eq.symm [.succ x.v]) #[bHomTy x X Y, a, b, p]

end Build

section BuildM
variable (x : Ctx)

private def st : Expr := x.st
def bTensor (X Y : Expr) : Expr := mkApp5 (mkConst nmTensorObj [x.v, x.u]) x.C x.cat (st x) X Y
def bWL (W Y₁ Y₂ f : Expr) : Expr :=
  mkAppN (mkConst nmWL [x.v, x.u]) #[x.C, x.cat, st x, W, Y₁, Y₂, f]
def bWR (X₁ X₂ f Y : Expr) : Expr :=
  mkAppN (mkConst nmWR [x.v, x.u]) #[x.C, x.cat, st x, X₁, X₂, f, Y]
/-- A lemma over `C` and its `Category` and `MonoidalCategory` instances. -/
def bLemM (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n [x.v, x.u]) (#[x.C, x.cat, x.mon] ++ args)

end BuildM

/-! ## Normalisation into chains of pieces -/

/-- A piece of a chain: a morphism `e : X ⟶ Y`, structural or a canonical layer. -/
structure Piece where
  str : Bool
  e : Expr
  X : Expr
  Y : Expr
deriving Inhabited

/-- A chain for `e : X ⟶ Y`: pieces `p₁, …, pₙ`, the display `d = p₁ ≫ (p₂ ≫ ⋯ ≫ pₙ)` and a
proof `pf : e = d`. -/
structure Chain where
  X : Expr
  Y : Expr
  e : Expr
  pieces : List Piece
  d : Expr
  pf : Expr

abbrev M := StateRefT (Std.HashMap Expr Bool) MetaM

/-- Is `e` structural (memoised)? -/
def isStr (x : Ctx) (e : Expr) : M Bool := do
  if let some b := (← get).get? e then return b
  let b := (← liftHom? x e).isSome
  modify (·.insert e b)
  return b

def single (x : Cat) (p : Piece) : Chain :=
  { X := p.X, Y := p.Y, e := p.e, pieces := [p], d := p.e, pf := bRefl x p.X p.Y p.e }

/-- A chain for `c.e`, given `h : e = c.e`. -/
def Chain.pre (x : Cat) (c : Chain) (e h : Expr) : Chain :=
  { c with e, pf := bTrans x c.X c.Y e c.e c.d h c.pf }

/-- `dP ≫ q = d` for the display `dP` of the pieces `P` (ending at `Y`) and `q : Y ⟶ Z`. -/
partial def appendTo (x : Cat) (P : List Piece) (dP q Z : Expr) : Expr × Expr :=
  match P with
  | [] | [_] =>
    let p := P.headD default
    let d := bComp x p.X p.Y Z dP q
    (d, bRefl x p.X Z d)
  | p :: rest =>
    let restD := dP.getArg! 6
    let Y := (rest.getLast!).Y
    let (d', h) := appendTo x rest restD q Z
    let d := bComp x p.X p.Y Z p.e d'
    -- append_cons {W X Y Z} p {r q d} h
    (d, bLem x "append_cons" #[p.X, p.Y, Y, Z, p.e, restD, q, d', h])

/-- Concatenate chains for `f` and `g` into a chain for `f ≫ g`. -/
def concat (x : Cat) (A B : Chain) : Chain :=
  let e := bComp x A.X A.Y B.Y A.e B.e
  let h₁ := bLem x "comp_congr" #[A.X, A.Y, B.Y, A.e, A.d, B.e, B.d, A.pf, B.pf]
  let (d, h₂) := appendTo x A.pieces A.d B.d B.Y
  { X := A.X, Y := B.Y, e, pieces := A.pieces ++ B.pieces, d,
    pf := bTrans x A.X B.Y e (bComp x A.X A.Y B.Y A.d B.d) d h₁ h₂ }

def isTensor (x : Ctx) (X : Expr) : Bool := X.isAppOfArity nmTensorObj 5 && Ctx.at X 2 x.st
def isUnit (x : Ctx) (X : Expr) : Bool := X.isAppOfArity nmUnit 3 && Ctx.at X 2 x.st

mutual
  /-- Normalise `e : X ⟶ Y` into a chain of pieces. -/
  partial def norm (x : Ctx) (e : Expr) : M Chain := do
    let e := e.headBeta
    if ← isStr x e then
      let (X, Y) ← ends e
      return single x { str := true, e, X, Y }
    let k := e.getAppNumArgs
    let some n := e.getAppFn.constName? | atom x e
    if n == nmComp && k == 7 && Ctx.at e 1 x.cs then
      let A ← norm x (e.getArg! 5)
      let B ← norm x (e.getArg! 6)
      return concat x A B
    else if n == nmMonComp && k == 9 && Ctx.at e 1 x.cat then
      -- `f ⊗≫ g` unfolds to `f ≫ ⊗𝟙.hom ≫ g`
      let a := e.getAppArgs
      let (W, X, Y, Z) := (a[2]!, a[3]!, a[4]!, a[5]!)
      let c := mkAppN (mkConst nmIsoHom [x.v, x.u]) #[x.C, x.cat, X, Y,
        mkAppN (mkConst nmCohIso [x.v, x.u]) #[x.C, x.cat, X, Y, a[6]!]]
      let e' := bComp x W X Z a[7]! (bComp x X Y Z c a[8]!)
      let A ← norm x e'
      return A.pre x e (bRefl x W Z e)
    else if n == nmTensorHom && k == 9 && Ctx.at e 2 x.st then
      let a := e.getAppArgs
      let (X₁, Y₁, X₂, Y₂) := (a[3]!, a[4]!, a[5]!, a[6]!)
      let h := bLemM x (nmMC "tensorHom_def") #[X₁, Y₁, X₂, Y₂, a[7]!, a[8]!]
      let e' := bComp x (bTensor x X₁ X₂) (bTensor x Y₁ X₂) (bTensor x Y₁ Y₂)
        (bWR x X₁ Y₁ a[7]! X₂) (bWL x Y₁ X₂ Y₂ a[8]!)
      return (← norm x e').pre x e h
    else if n == nmWL && k == 7 && Ctx.at e 2 x.st then
      let a := e.getAppArgs
      let (W, Y₁, Y₂, f) := (a[3]!, a[4]!, a[5]!, a[6]!)
      if isTensor x W then
        let (P, Q) := (W.getArg! 3, W.getArg! 4)
        -- (P ⊗ Q) ◁ f = (α_ P Q Y₁).hom ≫ P ◁ Q ◁ f ≫ (α_ P Q Y₂).inv
        let h := bLemM x (nmMC "tensor_whiskerLeft") #[P, Q, Y₁, Y₂, f]
        let some (_, _, e') := (← inferType h).eq? | atom x e
        return (← norm x e').pre x e h
      else if isUnit x W then
        let h := bLemM x (nmMC "id_whiskerLeft") #[Y₁, Y₂, f]
        let some (_, _, e') := (← inferType h).eq? | atom x e
        return (← norm x e').pre x e h
      else
        let A ← norm x f
        let h₁ := bLemM x (nmLem "whiskerLeft_congr") #[W, Y₁, Y₂, f, A.d, A.pf]
        let B ← distribLeft x W A.pieces A.d Y₁ Y₂
        return B.pre x e h₁
    else if n == nmWR && k == 7 && Ctx.at e 2 x.st then
      let a := e.getAppArgs
      let (X₁, X₂, f, W) := (a[3]!, a[4]!, a[5]!, a[6]!)
      if isTensor x W then
        let (P, Q) := (W.getArg! 3, W.getArg! 4)
        let h := bLemM x (nmMC "whiskerRight_tensor") #[X₁, X₂, f, P, Q]
        let some (_, _, e') := (← inferType h).eq? | atom x e
        return (← norm x e').pre x e h
      else if isUnit x W then
        let h := bLemM x (nmMC "whiskerRight_id") #[X₁, X₂, f]
        let some (_, _, e') := (← inferType h).eq? | atom x e
        return (← norm x e').pre x e h
      else
        let A ← norm x f
        let h₁ := bLemM x (nmLem "whiskerRight_congr") #[X₁, X₂, f, A.d, A.pf, W]
        let B ← distribRight x A.pieces A.d W X₁ X₂
        return B.pre x e h₁
    else atom x e

  /-- `e` is a layer by itself. -/
  partial def atom (x : Ctx) (e : Expr) : M Chain := do
    let (X, Y) ← ends e
    return single x { str := false, e, X, Y }

  /-- `W ◁ dP` as a chain, for an atomic `W` and the display `dP : Y₁ ⟶ Y₂` of `P`. -/
  partial def distribLeft (x : Ctx) (W : Expr) (P : List Piece) (dP Y₁ Y₂ : Expr) :
      M Chain := do
    let wl (p : Piece) : Piece :=
      { str := p.str, e := bWL x W p.X p.Y p.e, X := bTensor x W p.X, Y := bTensor x W p.Y }
    match P with
    | [] => throwError "diagram coherence: empty chain"
    | [p] => return single x (wl p)
    | p :: rest =>
      let restD := dP.getArg! 6
      let e := bWL x W Y₁ Y₂ dP
      -- W ◁ (p ≫ r) = W ◁ p ≫ W ◁ r
      let h := bLemM x (nmMC "whiskerLeft_comp") #[W, p.X, p.Y, Y₂, p.e, restD]
      let B ← distribLeft x W rest restD p.Y Y₂
      let C := concat x (single x (wl p)) B
      return C.pre x e h

  /-- `dP ▷ W` as a chain, for an atomic `W` and the display `dP : X₁ ⟶ X₂` of `P`. -/
  partial def distribRight (x : Ctx) (P : List Piece) (dP W X₁ X₂ : Expr) : M Chain := do
    match P with
    | [] => throwError "diagram coherence: empty chain"
    | [p] => pieceRight x p W
    | p :: rest =>
      let restD := dP.getArg! 6
      let e := bWR x X₁ X₂ dP W
      -- (p ≫ r) ▷ W = p ▷ W ≫ r ▷ W
      let h := bLemM x (nmMC "comp_whiskerRight") #[p.X, p.Y, X₂, p.e, restD, W]
      let A ← pieceRight x p W
      let B ← distribRight x rest restD W p.Y X₂
      return (concat x A B).pre x e h

  /-- `p ▷ W` for one piece and an atomic `W`. -/
  partial def pieceRight (x : Ctx) (p : Piece) (W : Expr) : M Chain := do
    let e := bWR x p.X p.Y p.e W
    let q : Piece := { str := p.str, e, X := bTensor x p.X W, Y := bTensor x p.Y W }
    if !p.str && p.e.isAppOfArity nmWL 7 && Ctx.at p.e 2 x.st then
      -- (V ◁ g) ▷ W = (α_ V Y W).hom ≫ V ◁ (g ▷ W) ≫ (α_ V Y' W).inv
      let a := p.e.getAppArgs
      let h := bLemM x (nmMC "whisker_assoc") #[a[3]!, a[4]!, a[5]!, a[6]!, W]
      let some (_, _, e') := (← inferType h).eq? | return single x q
      return (← norm x e').pre x e h
    return single x q
end

/-! ## Grouping and comparison -/

/-- The pieces `P` (display `dP : X ⟶ Y`) grouped as `s₀ ≫ ℓ₁ ≫ s₁ ≫ ⋯ ≫ sₙ`: the groups (each
with its ends), the grouped display and a proof `dP = grouped`. -/
partial def group (x : Cat) (P : List Piece) (dP : Expr) :
    MetaM (List Piece × Expr × Expr) := do
  match P with
  | [] => throwError "diagram coherence: empty chain"
  | [p] =>
    if p.str then return ([p], p.e, bRefl x p.X p.Y p.e)
    let (X, Y) := (p.X, p.Y)
    let d := bComp x X X Y (bId x X) (bComp x X Y Y p.e (bId x Y))
    return ([⟨true, bId x X, X, X⟩, p, ⟨true, bId x Y, Y, Y⟩], d,
      bLem x "group_last" #[X, Y, p.e])
  | p :: rest =>
    let restD := dP.getArg! 6
    let Z := (rest.getLast!).Y
    let (G, d, h) ← group x rest restD
    if !p.str then
      let (X, Y) := (p.X, p.Y)
      let d' := bComp x X X Z (bId x X) (bComp x X Y Z p.e d)
      return (⟨true, bId x X, X, X⟩ :: p :: G, d',
        bLem x "group_layer" #[X, Y, Z, p.e, restD, d, h])
    match G with
    | [s₀] =>
      let m := bComp x p.X p.Y Z p.e s₀.e
      return ([⟨true, m, p.X, Z⟩], m,
        bLem x "comp_congr" #[p.X, p.Y, Z, p.e, p.e, restD, s₀.e, bRefl x p.X p.Y p.e, h])
    | s₀ :: G' =>
      let d'' := d.getArg! 6
      let m := bComp x p.X p.Y s₀.Y p.e s₀.e
      return (⟨true, m, p.X, s₀.Y⟩ :: G', bComp x p.X s₀.Y Z m d'',
        bLem x "group_str" #[p.X, p.Y, s₀.Y, Z, p.e, restD, s₀.e, d'', h])
    | [] => throwError "diagram coherence: empty group"

/-- Prove two structural morphisms `s t : X ⟶ Y` equal, by reflection. -/
def proveStr (x : Ctx) (X Y s t : Expr) : MetaM (Option Expr) := do
  if s == t then return some (bRefl x X Y s)
  let some s' ← liftHom? x s | return none
  let some t' ← liftHom? x t | return none
  unless (← fSame s'.src (liftObj x X)) && (← fSame s'.tgt (liftObj x Y)) do
    trace[Diagram.coherence] "formal ends are not those of the gap: {s'.src} → {s'.tgt}"
    return none
  unless s'.src == t'.src && s'.tgt == t'.tgt do
    trace[Diagram.coherence] "ends differ: {s'.src} → {s'.tgt} vs {t'.src} → {t'.tgt}"
    return none
  let pf := mkAppN (mkConst (nmLem "free_coherence") [x.v, x.u])
    #[x.C, x.cat, x.mon, s'.src, s'.tgt, s'.e, t'.e]
  return some (mkApp2 (mkConst ``id [.zero]) (bEq x X Y s t) pf)

/-- Compare grouped chains with displays `dL` and `dR`; a proof `dL = dR`.  Structural gaps
`s t : X ⟶ Y` are proved equal by `str X Y s t`. -/
partial def compareWith (x : Cat) (str : Expr → Expr → Expr → Expr → MetaM (Option Expr))
    (GL GR : List Piece) (dL dR : Expr) : MetaM (Option Expr) := do
  match GL, GR with
  | [s], [t] => str s.X s.Y s.e t.e
  | s :: l :: GL', t :: l' :: GR' =>
    unless l.e == l'.e do
      unless ← withReducible <| isDefEq l.e l'.e do return none
    let some h₁ ← str s.X s.Y s.e t.e | return none
    let (rL, rR) := ((dL.getArg! 6).getArg! 6, (dR.getArg! 6).getArg! 6)
    let Z := (GL'.getLast!).Y
    let some h₂ ← compareWith x str GL' GR' rL rR | return none
    let hl := bLem x "comp_congr" #[l.X, l.Y, Z, l.e, l.e, rL, rR, bRefl x l.X l.Y l.e, h₂]
    return some (bLem x "comp_congr"
      #[s.X, s.Y, Z, s.e, t.e, bComp x l.X l.Y Z l.e rL, bComp x l.X l.Y Z l.e rR, h₁, hl])
  | _, _ => return none

/-- `compareWith` for the monoidal prover. -/
def compare (x : Ctx) (GL GR : List Piece) (dL dR : Expr) : MetaM (Option Expr) :=
  compareWith x (proveStr x) GL GR dL dR

def node {α : Type} (msg : String) (k : M α) : M α :=
  withTraceNode `Diagram.perf (fun _ => return msg) k

/-- Prove `lhs = rhs` (morphisms of a monoidal category) up to coherence; `none` if the goal
is outside the fragment.  May throw on unexpected input (see `prove?`). -/
def proveCore (lhs rhs : Expr) : MetaM (Option Expr) := do
  let x ← ctxOf lhs
  let (X, Y) ← ends lhs
  let run : M (Option Expr) := do
    let A ← node "norm" <| norm x lhs
    let B ← node "norm" <| norm x rhs
    let (GL, dL, hL) ← node "group" <| group x A.pieces A.d
    let (GR, dR, hR) ← node "group" <| group x B.pieces B.d
    trace[Diagram.coherence] "groups:{indentD (MessageData.joinSep (GL.map (m!"{·.e}")) Format.line)}\nvs{indentD (MessageData.joinSep (GR.map (m!"{·.e}")) Format.line)}"
    unless GL.length == GR.length do return none
    let some h ← node "compare" <| compare x GL GR dL dR | return none
    -- lhs = A.d = dL = dR = B.d = rhs
    let p₁ := bTrans x X Y lhs A.d dL A.pf hL
    let p₂ := bTrans x X Y lhs dL dR p₁ h
    let q := bTrans x X Y rhs B.d dR B.pf hR
    return some (bTrans x X Y lhs dR rhs p₂ (bSymm x X Y rhs dR q))
  run.run' {}

/-- Prove `lhs = rhs` (morphisms of a monoidal category) up to coherence, or return `none`. -/
def prove? (lhs rhs : Expr) : MetaM (Option Expr) := do
  try proveCore lhs rhs catch _ => return none

/-! ## Reading layers

The normal form of `norm` is also a reading of the morphism as layers, so the conventional
engine uses it in place of Mathlib's `BicategoryLike.eval` (which runs in the interpreter). -/

/-- A layer read off a normal form: wires to the left, the atom, its input and output wires,
wires to the right. -/
structure RawLayer where
  left : List Expr
  atom : Expr
  src : List Expr
  tgt : List Expr
  right : List Expr

/-- The atomic objects of `X`: tensor products are flattened and units dropped. -/
partial def flatObj (x : Ctx) (X : Expr) : List Expr :=
  if isTensor x X then flatObj x (X.getArg! 3) ++ flatObj x (X.getArg! 4)
  else if isUnit x X then [] else [X]

/-- The whiskers and atom of a canonical layer `l₁ ◁ ⋯ ◁ (a ▷ r₁ ▷ ⋯)`. -/
partial def layerParts (x : Ctx) (p : Expr) : List Expr × Expr × List Expr :=
  if p.isAppOfArity nmWL 7 && Ctx.at p 2 x.st then
    let (l, a, r) := layerParts x (p.getArg! 6)
    (flatObj x (p.getArg! 3) ++ l, a, r)
  else if p.isAppOfArity nmWR 7 && Ctx.at p 2 x.st then
    let (l, a, r) := layerParts x (p.getArg! 5)
    (l, a, r ++ flatObj x (p.getArg! 6))
  else ([], p, [])

/-- The layers of a morphism of a monoidal category, or `none` if it cannot be read. -/
def layers? (e : Expr) : MetaM (Option (List RawLayer)) := do
  try
    let x ← ctxOf e
    let A ← (norm x e).run' {}
    let ls ← (A.pieces.filter (!·.str)).mapM fun p => do
      let (left, atom, right) := layerParts x p.e
      let (X, Y) ← ends atom
      return { left, atom, src := flatObj x X, tgt := flatObj x Y, right : RawLayer }
    return some ls
  catch _ => return none

/-- Does the kernel accept `value : type`?  Checked synchronously, as a theorem over the closure
of both, in a copy of the environment that is then discarded.  (`addDecl` may check
asynchronously and report a failure only later, too late to fall back.) -/
def kernelAccepts (type value : Expr) : MetaM Bool := do
  let r ← Closure.mkValueTypeClosure type value (zetaDelta := false)
  let env ← getEnv
  let name := (env.asyncPrefix?.getD .anonymous) ++ `_diagram_coherence_check
  let decl := Declaration.thmDecl
    { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
  let opts ← getOptions
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl
      none with
  | .ok _ => return true
  | .error _ => return false

end Diagram.Coherence
