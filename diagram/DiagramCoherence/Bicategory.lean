module

public import DiagramCoherence.Prover

/-!
# A compiled coherence prover for 2-cells of a bicategory

The bicategory counterpart of `DiagramCoherence.Prover`, for the windowed steps of the shared
conventional engine on 2-cells.  Like it, this module imports only `Lean`, so it is compiled to
native code, and it refers to Mathlib and to `Diagram.Conventional.CoherenceLemmas` by constant
name only.

Decision procedure, as in the monoidal case:

1. **Normalise** each side into a chain of pieces.  A piece is structural (anything `lift₂?`
   accepts) or a *canonical layer* `f₁ ◁ ⋯ ◁ (η ▷ g₁ ▷ ⋯)` whose whiskering 1-cells are atomic
   (neither composites nor identities).  Mathlib's `comp_whiskerLeft`, `id_whiskerLeft`,
   `whiskerRight_comp`, `whiskerRight_id`, `whisker_assoc`, `whiskerLeft_comp` and
   `comp_whiskerRight` do the rewriting; every step is proved.
2. **Group** the chain as `s₀ ≫ ℓ₁ ≫ s₁ ≫ ⋯ ≫ ℓₙ ≫ sₙ` (shared with the monoidal prover).
3. **Compare** the layers, and prove each pair of structural gaps equal by reflection: both are
   lifted to formal 2-cells of `FreeBicategory B`, which is locally thin, and
   `free_bicat_coherence` relates their images under `liftHom₂ (Prefunctor.id B)`, which are the
   gaps up to unfolding.

Normalising a whiskered 2-cell moves between hom-categories (`f ◁ η` lives in `a ⟶ c` when `η`
lives in `b ⟶ c`), so every step carries the ends of its hom-category, and the category-level
code of `DiagramCoherence.Prover` runs on the hom-category `catAt a b`.

The prover returns `none` outside this fragment, and the caller falls back to Mathlib's
`bicategory`.  It reads only operations over the goal's own `Bicategory` instance, so its proofs
are well typed up to unfolding `liftHom₂`, `liftHom`, `bicategoricalComp` and the
`BicategoricalCoherence` instances; the caller adds them as auxiliary theorems.
-/

public section

namespace Diagram.Coherence.Bicat

open Lean Meta
open Diagram.Coherence (Cat Piece Chain M single concat group compareWith bComp bRefl bTrans
  bSymm bEq ends node RawLayer)

/-! ## Names -/

private def nmComp := `CategoryTheory.CategoryStruct.comp
private def nmId := `CategoryTheory.CategoryStruct.id
private def nmBicat (s : String) : Name := .str `CategoryTheory.Bicategory s
private def nmWL := nmBicat "whiskerLeft"
private def nmWR := nmBicat "whiskerRight"
private def nmAssoc := nmBicat "associator"
private def nmLeftU := nmBicat "leftUnitor"
private def nmRightU := nmBicat "rightUnitor"
private def nmWLIso := nmBicat "whiskerLeftIso"
private def nmWRIso := nmBicat "whiskerRightIso"
private def nmHomCat := nmBicat "homCategory"
private def nmBicatComp := `CategoryTheory.bicategoricalComp
private def nmCohIso := `CategoryTheory.BicategoricalCoherence.iso
private def nmCohMk := `CategoryTheory.BicategoricalCoherence.mk
private def nmIsoHom := `CategoryTheory.Iso.hom
private def nmIsoInv := `CategoryTheory.Iso.inv
private def nmIsoRefl := `CategoryTheory.Iso.refl
private def nmIsoTrans := `CategoryTheory.Iso.trans
private def nmIsoSymm := `CategoryTheory.Iso.symm
private def nmToCS := `CategoryTheory.Category.toCategoryStruct
private def nmToQuiver := `CategoryTheory.CategoryStruct.toQuiver
private def nmHom1 (s : String) : Name := .str `CategoryTheory.FreeBicategory.Hom s
private def nmHom2 (s : String) : Name := .str `CategoryTheory.FreeBicategory.Hom₂ s
private def nmLem (s : String) : Name := .str `Diagram.Conventional.Coherence s

/-! ## The context -/

/-- What the prover needs to know about the bicategory `B : Type u` (with 1-cells in `Type v`
and 2-cells in `Type w`). -/
structure BCtx where
  B : Expr
  w : Level
  v : Level
  u : Level
  /-- `Bicategory B` -/
  inst : Expr
  /-- `Bicategory.toCategoryStruct B inst` -/
  cs1 : Expr
  /-- `CategoryStruct.toQuiver B cs1` -/
  q1 : Expr
  /-- `@Quiver.Hom B q1`, as in the goal -/
  hom1 : Expr
  /-- The constant `Quiver.Hom` at the universes of 2-cells, as in the goal -/
  hom2 : Expr

/-- The hom-category `a ⟶ b`, with the instance terms Mathlib's elaborator produces. -/
def catAt (x : BCtx) (a b : Expr) : Cat :=
  let C := mkApp2 x.hom1 a b
  let cat := mkApp4 (mkConst nmHomCat [x.w, x.v, x.u]) x.B x.inst a b
  let cs := mkApp2 (mkConst nmToCS [x.w, x.v]) C cat
  { C, u := x.v, v := x.w, cat, cs,
    hom := mkApp2 x.hom2 C (mkApp2 (mkConst nmToQuiver [x.w, x.v]) C cs) }

/-- The context of a 2-cell, with the ends `a b` of its hom-category.  The hom-category instance
is not checked here (see `canonInsts`). -/
def bctxOf (e : Expr) : MetaM (BCtx × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType e)
  unless ty.isAppOfArity `Quiver.Hom 4 do throwError "bicategory coherence: not a 2-cell"
  let C := ty.getArg! 0
  unless C.isAppOfArity `Quiver.Hom 4 do throwError "bicategory coherence: not a 2-cell"
  let (B, q1, a, b) := (C.getArg! 0, C.getArg! 1, C.getArg! 2, C.getArg! 3)
  let cs1 := q1.getArg! 1
  unless q1.isAppOfArity nmToQuiver 2 && cs1.isAppOfArity (nmBicat "toCategoryStruct") 2 &&
      cs1.getArg! 0 == B do
    throwError "bicategory coherence: unexpected 1-cell instance"
  let [w, v, u] := cs1.getAppFn.constLevels! | throwError "bicategory coherence: universes"
  let x : BCtx := { B, w, v, u, inst := cs1.getArg! 1, cs1, q1, hom1 := mkApp2 C.getAppFn B q1,
                    hom2 := ty.getAppFn }
  return (x, a, b)

/-- Are the first two arguments of `e` the bicategory and its instance? -/
@[inline] private def isB (x : BCtx) (e : Expr) : Bool := e.getArg! 1 == x.inst && e.getArg! 0 == x.B

/-- The ends of the hom-category whose `Category` instance is `cat`, if it is the goal's. -/
private def homCatEnds? (x : BCtx) (cat : Expr) : Option (Expr × Expr) :=
  if cat.isAppOfArity nmHomCat 4 && isB x cat then some (cat.getArg! 2, cat.getArg! 3) else none

/-- The ends of the hom-category whose `CategoryStruct` instance is `cs`, if it is the goal's. -/
private def homCsEnds? (x : BCtx) (cs : Expr) : Option (Expr × Expr) := do
  guard (cs.isAppOfArity nmToCS 2)
  let (a, b) ← homCatEnds? x (cs.getArg! 1)
  guard ((catAt x a b).cs == cs)
  return (a, b)

private def isComp1 (x : BCtx) (f : Expr) : Bool := f.isAppOfArity nmComp 7 && f.getArg! 1 == x.cs1
private def isId1 (x : BCtx) (f : Expr) : Bool := f.isAppOfArity nmId 3 && f.getArg! 1 == x.cs1

/-! ## Terms with explicit arguments -/

section Build
variable (x : BCtx)

/-- The 1-cell `f ≫ g` for `f : a ⟶ b`, `g : b ⟶ c`. -/
def comp1 (a b c f g : Expr) : Expr := mkAppN (mkConst nmComp [x.v, x.u]) #[x.B, x.cs1, a, b, c, f, g]
def mkWL (a b c f g h η : Expr) : Expr := mkAppN (mkConst nmWL [x.w, x.v, x.u]) #[x.B, x.inst, a, b, c, f, g, h, η]
def mkWR (a b c f g η h : Expr) : Expr := mkAppN (mkConst nmWR [x.w, x.v, x.u]) #[x.B, x.inst, a, b, c, f, g, η, h]
/-- A lemma over `B` and its `Bicategory` instance. -/
def bLemB (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n [x.w, x.v, x.u]) (#[x.B, x.inst] ++ args)

end Build

/-! ## Lifting structural 2-cells to the free bicategory -/

private def h1 (x : BCtx) (s : String) : Expr := mkApp2 (mkConst (nmHom1 s) [x.v, x.u]) x.B x.q1
private def h2 (x : BCtx) (s : String) : Expr := mkApp2 (mkConst (nmHom2 s) [x.v, x.u]) x.B x.q1

private def fComp1 (x : BCtx) (a b c f g : Expr) : Expr := mkApp5 (h1 x "comp") a b c f g
private def fId1 (x : BCtx) (a : Expr) : Expr := mkApp (h1 x "id") a

/-- The formal 1-cell of `f : a ⟶ b`: composites and identities are read, everything else is
`of f`. -/
partial def lift1 (x : BCtx) (a b f : Expr) : Expr :=
  if isComp1 x f then
    let (m, f₁, f₂) := (f.getArg! 3, f.getArg! 5, f.getArg! 6)
    fComp1 x a m b (lift1 x a m f₁) (lift1 x m b f₂)
  else if isId1 x f then fId1 x a
  else mkApp3 (h1 x "of") a b f

/-- A formal 2-cell between the formal 1-cells `src tgt : a ⟶ b`. -/
structure FHom₂ where
  e : Expr
  a : Expr
  b : Expr
  src : Expr
  tgt : Expr

private def fId (x : BCtx) (a b f : Expr) : FHom₂ :=
  { e := mkApp3 (h2 x "id") a b f, a, b, src := f, tgt := f }

private def fVcomp (x : BCtx) (η θ : FHom₂) : FHom₂ :=
  { e := mkApp7 (h2 x "vcomp") η.a η.b η.src η.tgt θ.tgt η.e θ.e, a := η.a, b := η.b,
    src := η.src, tgt := θ.tgt }

/-- `f ◁ η` for a formal `f : a ⟶ b`. -/
private def fWL (x : BCtx) (a f : Expr) (η : FHom₂) : FHom₂ :=
  { e := mkAppN (h2 x "whisker_left") #[a, η.a, η.b, f, η.src, η.tgt, η.e], a, b := η.b,
    src := fComp1 x a η.a η.b f η.src, tgt := fComp1 x a η.a η.b f η.tgt }

/-- `η ▷ h` for a formal `h : b ⟶ c`. -/
private def fWR (x : BCtx) (η : FHom₂) (c h : Expr) : FHom₂ :=
  { e := mkAppN (h2 x "whisker_right") #[η.a, η.b, c, η.src, η.tgt, h, η.e], a := η.a, b := c,
    src := fComp1 x η.a η.b c η.src h, tgt := fComp1 x η.a η.b c η.tgt h }

/-- Unfold an instance `BicategoricalCoherence f g` to its `iso` field. -/
private def cohIsoOf (inst : Expr) : MetaM (Option Expr) := do
  let inst' ← withReducibleAndInstances <| whnf inst
  if inst'.isAppOfArity nmCohMk 7 then return some (inst'.getArg! 6)
  return none

mutual
  /-- Lift a structural 2-cell; `none` if it is not built from identities, associators,
  unitors, `⊗𝟙` and whiskering over the goal's instances. -/
  partial def lift₂? (x : BCtx) (e : Expr) : MetaM (Option FHom₂) := do
    let e := e.headBeta
    let some n := e.getAppFn.constName? | return none
    match e.getAppNumArgs with
    | 3 =>
      if n == nmId then
        let some (a, b) := homCsEnds? x (e.getArg! 1) | return none
        return some (fId x a b (lift1 x a b (e.getArg! 2)))
      return none
    | 7 =>
      if n == nmComp then
        let some _ := homCsEnds? x (e.getArg! 1) | return none
        let some η ← lift₂? x (e.getArg! 5) | return none
        let some θ ← lift₂? x (e.getArg! 6) | return none
        return some (fVcomp x η θ)
      return none
    | 9 =>
      if !isB x e then return none
      let a := e.getAppArgs
      if n == nmWL then
        let some η ← lift₂? x a[8]! | return none
        return some (fWL x a[2]! (lift1 x a[2]! a[3]! a[5]!) η)
      else if n == nmWR then
        let some η ← lift₂? x a[7]! | return none
        return some (fWR x η a[4]! (lift1 x a[3]! a[4]! a[8]!))
      return none
    | 11 =>
      if n == nmBicatComp && isB x e then
        -- `η ⊗≫ θ = η ≫ ⊗𝟙.hom ≫ θ`
        let some η ← lift₂? x (e.getArg! 9) | return none
        let some θ ← lift₂? x (e.getArg! 10) | return none
        let some i ← cohIsoOf (e.getArg! 8) | return none
        let some (c, _) ← liftIso? x i | return none
        return some (fVcomp x η (fVcomp x c θ))
      return none
    | 5 =>
      let some _ := homCatEnds? x (e.getArg! 1) | return none
      if n == nmIsoHom then return (← liftIso? x (e.getArg! 4)).map (·.1)
      else if n == nmIsoInv then return (← liftIso? x (e.getArg! 4)).map (·.2)
      return none
    | _ => return none

  /-- Lift a structural isomorphism of 1-cells to its formal `hom` and `inv`. -/
  partial def liftIso? (x : BCtx) (i : Expr) : MetaM (Option (FHom₂ × FHom₂)) := do
    let i := i.headBeta
    let some n := i.getAppFn.constName? | return none
    let k := i.getAppNumArgs
    if k == 9 && isB x i then
      let a := i.getAppArgs
      if n == nmAssoc then
        let (a₀, b, c, d) := (a[2]!, a[3]!, a[4]!, a[5]!)
        let f := lift1 x a₀ b a[6]!; let g := lift1 x b c a[7]!; let h := lift1 x c d a[8]!
        let l := fComp1 x a₀ c d (fComp1 x a₀ b c f g) h
        let r := fComp1 x a₀ b d f (fComp1 x b c d g h)
        return some ({ e := mkApp7 (h2 x "associator") a₀ b c d f g h, a := a₀, b := d,
                       src := l, tgt := r },
                     { e := mkApp7 (h2 x "associator_inv") a₀ b c d f g h, a := a₀, b := d,
                       src := r, tgt := l })
      else if n == nmWLIso then
        let some (η, η') ← liftIso? x a[8]! | return none
        let f := lift1 x a[2]! a[3]! a[5]!
        return some (fWL x a[2]! f η, fWL x a[2]! f η')
      else if n == nmWRIso then
        let some (η, η') ← liftIso? x a[7]! | return none
        let h := lift1 x a[3]! a[4]! a[8]!
        return some (fWR x η a[4]! h, fWR x η' a[4]! h)
      return none
    else if k == 5 && isB x i && (n == nmLeftU || n == nmRightU) then
      let (a, b) := (i.getArg! 2, i.getArg! 3)
      let f := lift1 x a b (i.getArg! 4)
      let fu := if n == nmLeftU then fComp1 x a a b (fId1 x a) f else fComp1 x a b b f (fId1 x b)
      let s := if n == nmLeftU then "left_unitor" else "right_unitor"
      return some ({ e := mkApp3 (h2 x s) a b f, a, b, src := fu, tgt := f },
                   { e := mkApp3 (h2 x (s ++ "_inv")) a b f, a, b, src := f, tgt := fu })
    else if k == 7 && n == nmCohIso && isB x i then
      let some i' ← cohIsoOf (i.getArg! 6) | return none
      liftIso? x i'
    else
      let some (a, b) := homCatEnds? x (i.getArg! 1) | return none
      if n == nmIsoRefl && k == 3 then
        let f := fId x a b (lift1 x a b (i.getArg! 2))
        return some (f, f)
      else if n == nmIsoTrans && k == 7 then
        let some (f, f') ← liftIso? x (i.getArg! 5) | return none
        let some (g, g') ← liftIso? x (i.getArg! 6) | return none
        return some (fVcomp x f g, fVcomp x g' f')
      else if n == nmIsoSymm && k == 5 then
        let some (f, f') ← liftIso? x (i.getArg! 4) | return none
        return some (f', f)
      return none
end

/-! ## Normalisation into chains of pieces -/

/-- Is `e` structural (memoised)? -/
def isStr (x : BCtx) (e : Expr) : M Bool := do
  if let some b := (← get).get? e then return b
  let b := (← lift₂? x e).isSome
  modify (·.insert e b)
  return b

/-- The right-hand side of the equation `h` proves. -/
private def rhsOf (h : Expr) : MetaM (Option Expr) := do
  let some (_, _, r) := (← inferType h).eq? | return none
  return some r

mutual
  /-- Normalise a 2-cell `e` of the hom-category `a ⟶ b` into a chain of pieces. -/
  partial def norm (x : BCtx) (a b e : Expr) : M Chain := do
    let e := e.headBeta
    let c := catAt x a b
    if ← isStr x e then
      let (X, Y) ← ends e
      return single c { str := true, e, X, Y }
    let k := e.getAppNumArgs
    let some n := e.getAppFn.constName? | atom x a b e
    if n == nmComp && k == 7 && e.getArg! 1 == c.cs then
      let A ← norm x a b (e.getArg! 5)
      let B ← norm x a b (e.getArg! 6)
      return concat c A B
    else if n == nmBicatComp && k == 11 && isB x e then
      -- `η ⊗≫ θ` unfolds to `η ≫ ⊗𝟙.hom ≫ θ`
      let r := e.getAppArgs
      let (f, g, h, i) := (r[4]!, r[5]!, r[6]!, r[7]!)
      let iso := mkAppN (mkConst nmCohIso [x.w, x.v, x.u]) #[x.B, x.inst, a, b, g, h, r[8]!]
      let co := mkApp5 (mkConst nmIsoHom [x.w, x.v]) c.C c.cat g h iso
      let e' := bComp c f g i r[9]! (bComp c g h i co r[10]!)
      return (← norm x a b e').pre c e (bRefl c f i e)
    else if n == nmWL && k == 9 && isB x e then
      let r := e.getAppArgs
      let (a', b', c', f, g, h, η) := (r[2]!, r[3]!, r[4]!, r[5]!, r[6]!, r[7]!, r[8]!)
      if isComp1 x f then
        -- (f₁ ≫ f₂) ◁ η = (α_ f₁ f₂ g).hom ≫ f₁ ◁ f₂ ◁ η ≫ (α_ f₁ f₂ h).inv
        let pf := bLemB x (nmBicat "comp_whiskerLeft")
          #[a', f.getArg! 3, b', c', f.getArg! 5, f.getArg! 6, g, h, η]
        let some e' ← rhsOf pf | atom x a b e
        return (← norm x a' c' e').pre c e pf
      else if isId1 x f then
        let pf := bLemB x (nmBicat "id_whiskerLeft") #[b', c', g, h, η]
        let some e' ← rhsOf pf | atom x a b e
        return (← norm x a' c' e').pre c e pf
      else
        let A ← norm x b' c' η
        let h₁ := bLemB x (nmLem "bicat_whiskerLeft_congr") #[a', b', c', f, g, h, η, A.d, A.pf]
        let B ← distribLeft x a' b' c' f A.pieces A.d g h
        return B.pre c e h₁
    else if n == nmWR && k == 9 && isB x e then
      let r := e.getAppArgs
      let (a', b', c', f, g, η, h) := (r[2]!, r[3]!, r[4]!, r[5]!, r[6]!, r[7]!, r[8]!)
      if isComp1 x h then
        -- η ▷ (h₁ ≫ h₂) = (α_ f h₁ h₂).inv ≫ η ▷ h₁ ▷ h₂ ≫ (α_ g h₁ h₂).hom
        let pf := bLemB x (nmBicat "whiskerRight_comp")
          #[a', b', h.getArg! 3, c', f, g, η, h.getArg! 5, h.getArg! 6]
        let some e' ← rhsOf pf | atom x a b e
        return (← norm x a' c' e').pre c e pf
      else if isId1 x h then
        let pf := bLemB x (nmBicat "whiskerRight_id") #[a', b', f, g, η]
        let some e' ← rhsOf pf | atom x a b e
        return (← norm x a' c' e').pre c e pf
      else
        let A ← norm x a' b' η
        let h₁ := bLemB x (nmLem "bicat_whiskerRight_congr") #[a', b', c', f, g, η, A.d, A.pf, h]
        let B ← distribRight x a' b' c' A.pieces A.d h f g
        return B.pre c e h₁
    else if ← isReducible n <&&> (return (← getProjectionFnInfo? n).isNone) then
      -- an abbreviation such as `leftZigzag`: unfold it, as `bicategory` does
      let some e' ← unfoldDefinition? e | atom x a b e
      let (X, Y) ← ends e
      return (← norm x a b e').pre c e (bRefl c X Y e)
    else atom x a b e

  /-- `e` is a layer by itself. -/
  partial def atom (x : BCtx) (a b e : Expr) : M Chain := do
    let (X, Y) ← ends e
    return single (catAt x a b) { str := false, e, X, Y }

  /-- `f ◁ dP` as a chain, for an atomic `f : a ⟶ b` and the display `dP : Y₁ ⟶ Y₂` of `P`
  (2-cells of `b ⟶ c`). -/
  partial def distribLeft (x : BCtx) (a b c f : Expr) (P : List Piece) (dP Y₁ Y₂ : Expr) :
      M Chain := do
    let cat := catAt x a c
    let wl (p : Piece) : Piece :=
      { str := p.str, e := mkWL x a b c f p.X p.Y p.e, X := comp1 x a b c f p.X,
        Y := comp1 x a b c f p.Y }
    match P with
    | [] => throwError "bicategory coherence: empty chain"
    | [p] => return single cat (wl p)
    | p :: rest =>
      let restD := dP.getArg! 6
      let e := mkWL x a b c f Y₁ Y₂ dP
      -- f ◁ (p ≫ r) = f ◁ p ≫ f ◁ r
      let h := bLemB x (nmBicat "whiskerLeft_comp") #[a, b, c, f, p.X, p.Y, Y₂, p.e, restD]
      let B ← distribLeft x a b c f rest restD p.Y Y₂
      return (concat cat (single cat (wl p)) B).pre cat e h

  /-- `dP ▷ h` as a chain, for an atomic `h : b ⟶ c` and the display `dP : X₁ ⟶ X₂` of `P`
  (2-cells of `a ⟶ b`). -/
  partial def distribRight (x : BCtx) (a b c : Expr) (P : List Piece) (dP h X₁ X₂ : Expr) :
      M Chain := do
    match P with
    | [] => throwError "bicategory coherence: empty chain"
    | [p] => pieceRight x a b c p h
    | p :: rest =>
      let cat := catAt x a c
      let restD := dP.getArg! 6
      let e := mkWR x a b c X₁ X₂ dP h
      -- (p ≫ r) ▷ h = p ▷ h ≫ r ▷ h
      let pf := bLemB x (nmBicat "comp_whiskerRight") #[a, b, c, p.X, p.Y, X₂, p.e, restD, h]
      let A ← pieceRight x a b c p h
      let B ← distribRight x a b c rest restD h p.Y X₂
      return (concat cat A B).pre cat e pf

  /-- `p ▷ h` for one piece (a 2-cell of `a ⟶ b`) and an atomic `h : b ⟶ c`. -/
  partial def pieceRight (x : BCtx) (a b c : Expr) (p : Piece) (h : Expr) : M Chain := do
    let cat := catAt x a c
    let e := mkWR x a b c p.X p.Y p.e h
    let q : Piece := { str := p.str, e, X := comp1 x a b c p.X h, Y := comp1 x a b c p.Y h }
    if !p.str && p.e.isAppOfArity nmWL 9 && isB x p.e then
      -- (f ◁ η) ▷ h = (α_ f g h).hom ≫ f ◁ (η ▷ h) ≫ (α_ f g' h).inv
      let r := p.e.getAppArgs
      let pf := bLemB x (nmBicat "whisker_assoc") #[r[2]!, r[3]!, b, c, r[5]!, r[6]!, r[7]!, r[8]!, h]
      let some e' ← rhsOf pf | return single cat q
      return (← norm x a c e').pre cat e pf
    return single cat q
end

/-! ## Comparison -/

/-- Prove two structural 2-cells `s t : X ⟶ Y` of `a ⟶ b` equal, by reflection. -/
def proveStr (x : BCtx) (a b X Y s t : Expr) : MetaM (Option Expr) := do
  let c := catAt x a b
  if s == t then return some (bRefl c X Y s)
  let some s' ← lift₂? x s | return none
  let some t' ← lift₂? x t | return none
  unless s'.src == t'.src && s'.tgt == t'.tgt do
    trace[Diagram.coherence] "ends differ: {s'.src} → {s'.tgt} vs {t'.src} → {t'.tgt}"
    return none
  let pf := bLemB x (nmLem "free_bicat_coherence") #[a, b, s'.src, s'.tgt, s'.e, t'.e]
  return some (mkApp2 (mkConst ``id [.zero]) (bEq c X Y s t) pf)

/-- An instance in `e` that is not the canonical one, with the canonical one: a quiver
structure `q` on `B` in `@Quiver.Hom B q x y` other than `CategoryStruct.toQuiver B cs₁`, or a
hom-category instance other than `homCategory B inst x y` (the `Category` argument of a
`Category.toCategoryStruct` or of an `Iso` operation over the hom-category `x ⟶ y`). -/
private def altInst? (x : BCtx) (e : Expr) : Option (Expr × Expr) :=
  let isCatOp (t : Expr) : Bool :=
    match t.getAppFn.constName? with
    | some n => n == nmToCS || n == nmIsoHom || n == nmIsoInv || n == nmIsoRefl ||
        n == nmIsoTrans || n == nmIsoSymm || n == `CategoryTheory.Iso
    | none => false
  let isHom1 (C : Expr) : Bool := C.isAppOfArity `Quiver.Hom 4 && C.getArg! 0 == x.B
  let found := e.find? fun t =>
    (isHom1 t && t.getArg! 1 != x.q1) ||
    (t.getAppNumArgs ≥ 2 && isCatOp t &&
      (let C := t.getArg! 0
       isHom1 C && C.getArg! 1 == x.q1 &&
         t.getArg! 1 != (catAt x (C.getArg! 2) (C.getArg! 3)).cat))
  found.map fun t =>
    if isHom1 t then (t.getArg! 1, x.q1)
    else let C := t.getArg! 0; (t.getArg! 1, (catAt x (C.getArg! 2) (C.getArg! 3)).cat)

/-- Replace the instances of `e` that are not syntactically the canonical ones (`altInst?`) but
are equal to them up to unfolding instances (e.g. `Cat.instQuiver` and `Cat.Hom.instCategory`
for `Cat`), so that the prover's syntactic guards apply.  The result is definitionally equal to
`e`. -/
def canonInsts (x : BCtx) (e : Expr) : MetaM Expr := do
  let mut e := e
  for _ in [0:16] do
    let some (alt, canon) := altInst? x e | return e
    unless ← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq alt canon do
      throwError "bicategory coherence: unexpected instance {alt}"
    e := e.replace fun t => if t == alt then some canon else none
  throwError "bicategory coherence: too many non-canonical instances"

/-- Prove `lhs = rhs` (2-cells of a bicategory) up to coherence; `none` if the goal is outside
the fragment.  May throw on unexpected input (see `prove?`).  The proof may be of the equation
between the sides with canonical hom-category instances (`canonInsts`), stated (by `id`) as the
original equation. -/
def proveCore (lhs rhs : Expr) : MetaM (Option Expr) := do
  let (x, a, b) ← bctxOf lhs
  let c := catAt x a b
  let (lhs₀, rhs₀) := (lhs, rhs)
  let lhs ← canonInsts x lhs
  let rhs ← canonInsts x rhs
  let (X, Y) ← ends lhs
  unless (← instantiateMVars (← inferType lhs)) == mkApp2 c.hom X Y do
    throwError "bicategory coherence: unexpected hom-category instance"
  let run : M (Option Expr) := do
    let A ← node "norm" <| norm x a b lhs
    let B ← node "norm" <| norm x a b rhs
    let (GL, dL, hL) ← node "group" <| group c A.pieces A.d
    let (GR, dR, hR) ← node "group" <| group c B.pieces B.d
    trace[Diagram.coherence] "groups:{indentD (MessageData.joinSep (GL.map (m!"{·.e}")) Format.line)}\nvs{indentD (MessageData.joinSep (GR.map (m!"{·.e}")) Format.line)}"
    unless GL.length == GR.length do return none
    let some h ← node "compare" <| compareWith c (proveStr x a b) GL GR dL dR | return none
    let p₁ := bTrans c X Y lhs A.d dL A.pf hL
    let p₂ := bTrans c X Y lhs dL dR p₁ h
    let q := bTrans c X Y rhs B.d dR B.pf hR
    let pf := bTrans c X Y lhs dR rhs p₂ (bSymm c X Y rhs dR q)
    if lhs == lhs₀ && rhs == rhs₀ then return some pf
    return some (mkApp2 (mkConst ``id [.zero]) (bEq c X Y lhs₀ rhs₀) pf)
  run.run' {}

/-- Prove `lhs = rhs` (2-cells of a bicategory) up to coherence, or return `none`. -/
def prove? (lhs rhs : Expr) : MetaM (Option Expr) := do
  try proveCore lhs rhs catch ex =>
    trace[Diagram.coherence] "bicategory coherence: {ex.toMessageData}"
    return none

/-! ## Reading layers -/

/-- The atomic 1-cells of `f`: composites are flattened and identities dropped. -/
partial def flat1 (x : BCtx) (f : Expr) : List Expr :=
  if isComp1 x f then flat1 x (f.getArg! 5) ++ flat1 x (f.getArg! 6)
  else if isId1 x f then [] else [f]

/-- The whiskers and atom of a canonical layer `f₁ ◁ ⋯ ◁ (η ▷ g₁ ▷ ⋯)`. -/
partial def layerParts (x : BCtx) (p : Expr) : List Expr × Expr × List Expr :=
  if p.isAppOfArity nmWL 9 && isB x p then
    let (l, a, r) := layerParts x (p.getArg! 8)
    (flat1 x (p.getArg! 5) ++ l, a, r)
  else if p.isAppOfArity nmWR 9 && isB x p then
    let (l, a, r) := layerParts x (p.getArg! 7)
    (l, a, r ++ flat1 x (p.getArg! 8))
  else ([], p, [])

/-- The layers of a 2-cell of a bicategory, or `none` if it cannot be read. -/
def layers? (e : Expr) : MetaM (Option (List RawLayer)) := do
  try
    let (x, a, b) ← bctxOf e
    let e ← canonInsts x e
    let A ← (norm x a b e).run' {}
    let ls ← (A.pieces.filter (!·.str)).mapM fun p => do
      let (left, atom, right) := layerParts x p.e
      let (X, Y) ← ends atom
      return { left, atom, src := flat1 x X, tgt := flat1 x Y, right : RawLayer }
    return some ls
  catch _ => return none

end Diagram.Coherence.Bicat
