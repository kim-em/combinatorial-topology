module

public meta import Diagram.Tactic.Template.Command
public import Diagram.Tactic.Template.Command
public meta import DiagramTauCeti.Lift
public import DiagramTauCeti.Lift
public meta import TauCeti.CategoryTheory.Monoidal.Presentation.Braided.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Presentation.Braided.Interpretation
public meta import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid.Interpretation

/-!
# Tau Ceti presentations as diagram templates (PLAN §3.3, §5.1, §8.2 C2)

```
diagram_presentation Frob for FrobSig FrobRel
```

turns a Tau Ceti presentation — a signature `S` (`TensorSignature` or `DualitySignature`) and an
inductive family of relations `R : HomRel C` on its free category `C` (`S.FreeMonoidal`,
`S.FreeBraided` or `S.FreeRigid`) — into a diagram template whose diagrams live in the presented
category (`S.Presented R`, `S.PresentedBraided R` or `S.PresentedRigid R`), an ordinary Lean
monoidal (braided, rigid) category.  It declares

* `Frob.obj a`, the class of the generating object `a`;
* for every constructor `c` of the coupon type, the generator `Frob.c` (the class of
  `coupon c`), stated with its ports spelled out (`Frob.obj () ⊗ Frob.obj () ⟶ Frob.obj ()`);
* for every constructor `r` of `R`, the law `Frob.r : lhs = rhs` between the classes of its two
  sides, rewritten in terms of the generators (proved by `Presented.sound`);
* for every coupon, `Frob.eval_c : (lift fo fc h).map Frob.c = fc c`, the computation rule of
  the interpretation functor on generators;

and registers the template `Frob` (conventional mode: the presented category is a genuine Lean
category) with the coupons as generators and the relations as laws, so that `diagram_rw`, the
palette and `#diagram_template` see them.  Nothing is assumed: every law is a theorem obtained
from `Presented.sound`, and the kernel checks that the restated sides are the classes of the
relation's sides.

The semantics is Tau Ceti's: an equation proved diagrammatically in the presented category holds
in every interpretation (`Interpretation S D` satisfying the relations, through `Presented.lift`),
by `presentation_transport` (below).  This is PLAN §8.2 C2's "compatibility on generators and
evaluation": the editor's denotation in a model is `lift`, and `Frob.eval_c` is the computation
rule on generators.

The coupon and relation types must be inductive; coupons are the constructors without arguments
(other coupons are left as opaque classes `(quotientFunctor R).map (coupon g)`), and a relation
constructor may have arguments (they become the law's variables).
-/

public meta section

namespace Diagram.TauCeti

open Lean Meta Elab Term Command
open Diagram.Theory.Template Diagram.Tactic.Template
open CategoryTheory MonoidalCategory

/-- The Tau Ceti constants of one row (monoidal, braided, rigid) of presentations. -/
structure Flavor where
  /-- Display name. -/
  name : String
  /-- The free category constructor (`TensorSignature.FreeMonoidal`). -/
  free : Name
  /-- The presented category (`TensorSignature.Presented`). -/
  presented : Name
  /-- The quotient functor. -/
  quotientFunctor : Name
  /-- `sound : R f g → Q.map f = Q.map g`. -/
  sound : Name
  /-- The generating object `of a` of the free category. -/
  ofObj : Name
  /-- The structure constructor `⟨w⟩` of the free category. -/
  mkObj : Name
  /-- The generating morphism `coupon g`. -/
  coupon : Name
  /-- The interpretation functor `lift fo fc h`. -/
  lift : Name
  /-- `lift_map : (lift fo fc h).map (Q.map f) = (FreeX.lift fo fc).map f`. -/
  liftMap : Name
  /-- `FreeX.lift_map_coupon : (FreeX.lift fo fc).map (coupon g) = fc g`. -/
  freeLiftMapCoupon : Name
  deriving Inhabited

/-- Monoidal presentations, `TensorSignature.Presented`. -/
def monoidalFlavor : Flavor where
  name := "monoidal"
  free := ``TauCeti.TensorSignature.FreeMonoidal
  presented := ``TauCeti.TensorSignature.Presented
  quotientFunctor := ``TauCeti.TensorSignature.Presented.quotientFunctor
  sound := ``TauCeti.TensorSignature.Presented.sound
  ofObj := ``TauCeti.TensorSignature.FreeMonoidal.of
  mkObj := ``TauCeti.TensorSignature.FreeMonoidal.mk
  coupon := ``TauCeti.TensorSignature.FreeMonoidal.coupon
  lift := ``TauCeti.TensorSignature.Presented.lift
  liftMap := ``TauCeti.TensorSignature.Presented.lift_map
  freeLiftMapCoupon := ``TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon

/-- Braided presentations, `TensorSignature.PresentedBraided`. -/
def braidedFlavor : Flavor where
  name := "braided"
  free := ``TauCeti.TensorSignature.FreeBraided
  presented := ``TauCeti.TensorSignature.PresentedBraided
  quotientFunctor := ``TauCeti.TensorSignature.PresentedBraided.quotientFunctor
  sound := ``TauCeti.TensorSignature.PresentedBraided.sound
  ofObj := ``TauCeti.TensorSignature.FreeBraided.of
  mkObj := ``TauCeti.TensorSignature.FreeBraided.mk
  coupon := ``TauCeti.TensorSignature.FreeBraided.coupon
  lift := ``TauCeti.TensorSignature.PresentedBraided.lift
  liftMap := ``TauCeti.TensorSignature.PresentedBraided.lift_map
  freeLiftMapCoupon := ``TauCeti.TensorSignature.FreeBraided.lift_map_coupon

/-- Rigid presentations, `DualitySignature.PresentedRigid`. -/
def rigidFlavor : Flavor where
  name := "rigid"
  free := ``TauCeti.DualitySignature.FreeRigid
  presented := ``TauCeti.DualitySignature.PresentedRigid
  quotientFunctor := ``TauCeti.DualitySignature.PresentedRigid.quotientFunctor
  sound := ``TauCeti.DualitySignature.PresentedRigid.sound
  ofObj := ``TauCeti.DualitySignature.FreeRigid.of
  mkObj := ``TauCeti.DualitySignature.FreeRigid.mk
  coupon := ``TauCeti.DualitySignature.FreeRigid.coupon
  lift := ``TauCeti.DualitySignature.PresentedRigid.lift
  liftMap := ``TauCeti.DualitySignature.PresentedRigid.lift_map
  freeLiftMapCoupon := ``TauCeti.DualitySignature.FreeRigid.lift_map_coupon

/-- The flavors, tried in order. -/
def flavors : List Flavor := [monoidalFlavor, braidedFlavor, rigidFlavor]

/-! ## Pushing a free term into the presented category -/

/-- What the translation needs: the presented category `P`, the quotient functor `Q`, the object
map `T.obj`, and the declared generators by coupon constructor. -/
structure PushCtx where
  /-- The flavor. -/
  flavor : Flavor
  /-- The presented category. -/
  P : Expr
  /-- The quotient functor. -/
  Q : Expr
  /-- `T.obj : S.Obj → P`. -/
  obj : Expr
  /-- Generator constants, by coupon constructor. -/
  gens : NameMap Expr

/-- `Q.obj X`. -/
def PushCtx.qObj (c : PushCtx) (X : Expr) : MetaM Expr := do
  mkAppM ``Prefunctor.obj #[← mkAppM ``Functor.toPrefunctor #[c.Q], X]

/-- `Q.map f`. -/
def PushCtx.qMap (c : PushCtx) (f : Expr) : MetaM Expr := do
  mkAppM ``Prefunctor.map #[← mkAppM ``Functor.toPrefunctor #[c.Q], f]

/-- Translate a formal word (`FreeMonoidalCategory` or `RigidObject`) into an object of `P`. -/
partial def pushWord (c : PushCtx) (w : Expr) : MetaM Expr := do
  let w ← whnf w
  match w.getAppFn.constName?, w.getAppArgs with
  | some ``FreeMonoidalCategory.of, args | some ``TauCeti.RigidObject.of, args =>
    return mkApp c.obj args.back!
  | some ``FreeMonoidalCategory.unit, _ | some ``TauCeti.RigidObject.unit, _ =>
    mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[c.P, none, none]
  | some ``FreeMonoidalCategory.tensor, args | some ``TauCeti.RigidObject.tensor, args =>
    mkAppM ``MonoidalCategoryStruct.tensorObj
      #[← pushWord c args[args.size - 2]!, ← pushWord c args.back!]
  | some ``TauCeti.RigidObject.rightDual, args =>
    mkAppM ``HasRightDual.rightDual #[← pushWord c args.back!]
  | some ``TauCeti.RigidObject.leftDual, args =>
    mkAppM ``HasLeftDual.leftDual #[← pushWord c args.back!]
  | _, _ => throwError "diagram_presentation: cannot read the word{indentExpr w}"

/-- Translate an object of the free category into an object of `P`. -/
partial def pushObj (c : PushCtx) (X : Expr) : MetaM Expr := do
  let X ← instantiateMVars X
  let args := X.getAppArgs
  match X.getAppFn.constName? with
  | some ``MonoidalCategoryStruct.tensorObj =>
    mkAppM ``MonoidalCategoryStruct.tensorObj
      #[← pushObj c args[args.size - 2]!, ← pushObj c args.back!]
  | some ``MonoidalCategoryStruct.tensorUnit =>
    mkAppOptM ``MonoidalCategoryStruct.tensorUnit #[c.P, none, none]
  | some ``HasRightDual.rightDual => mkAppM ``HasRightDual.rightDual #[← pushObj c args[args.size - 2]!]
  | some ``HasLeftDual.leftDual => mkAppM ``HasLeftDual.leftDual #[← pushObj c args[args.size - 2]!]
  | some n =>
    if n == c.flavor.ofObj then return mkApp c.obj args.back!
    if n == c.flavor.mkObj then return ← pushWord c args.back!
    match ← unfoldDefinition? X with
    | some X' => pushObj c X'
    | none => c.qObj X
  | none => c.qObj X

mutual

/-- Translate a structure isomorphism of the free category (associator, unitors, braiding). -/
partial def pushIso (c : PushCtx) (i : Expr) : MetaM (Option Expr) := do
  let i ← instantiateMVars i
  let args := i.getAppArgs
  let n := args.size
  match i.getAppFn.constName? with
  | some ``MonoidalCategoryStruct.associator =>
    some <$> mkAppM ``MonoidalCategoryStruct.associator
      #[← pushObj c args[n - 3]!, ← pushObj c args[n - 2]!, ← pushObj c args[n - 1]!]
  | some ``MonoidalCategoryStruct.leftUnitor =>
    some <$> mkAppM ``MonoidalCategoryStruct.leftUnitor #[← pushObj c args[n - 1]!]
  | some ``MonoidalCategoryStruct.rightUnitor =>
    some <$> mkAppM ``MonoidalCategoryStruct.rightUnitor #[← pushObj c args[n - 1]!]
  | some ``BraidedCategory.braiding =>
    some <$> mkAppM ``BraidedCategory.braiding #[← pushObj c args[n - 2]!, ← pushObj c args[n - 1]!]
  | _ => return none

/-- Translate a morphism of the free category into a morphism of `P` whose class is the same
(the result is definitionally `Q.map f`). -/
partial def pushHom (c : PushCtx) (f : Expr) : MetaM Expr := do
  let f ← instantiateMVars f
  let args := f.getAppArgs
  let n := args.size
  match f.getAppFn.constName? with
  | some ``CategoryStruct.comp =>
    mkAppM ``CategoryStruct.comp #[← pushHom c args[n - 2]!, ← pushHom c args[n - 1]!]
  | some ``CategoryStruct.id => mkAppM ``CategoryStruct.id #[← pushObj c args[n - 1]!]
  | some ``MonoidalCategoryStruct.whiskerLeft =>
    mkAppM ``MonoidalCategoryStruct.whiskerLeft #[← pushObj c args[n - 4]!, ← pushHom c args[n - 1]!]
  | some ``MonoidalCategoryStruct.whiskerRight =>
    mkAppM ``MonoidalCategoryStruct.whiskerRight #[← pushHom c args[n - 2]!, ← pushObj c args[n - 1]!]
  | some ``MonoidalCategoryStruct.tensorHom =>
    mkAppM ``MonoidalCategoryStruct.tensorHom #[← pushHom c args[n - 2]!, ← pushHom c args[n - 1]!]
  | some ``Iso.hom =>
    match ← pushIso c args[n - 1]! with
    | some i => mkAppM ``Iso.hom #[i]
    | none => c.qMap f
  | some ``Iso.inv =>
    match ← pushIso c args[n - 1]! with
    | some i => mkAppM ``Iso.inv #[i]
    | none => c.qMap f
  | some ``ExactPairing.evaluation =>
    mkAppM ``ExactPairing.evaluation #[← pushObj c args[n - 3]!, ← pushObj c args[n - 2]!]
  | some ``ExactPairing.coevaluation =>
    mkAppM ``ExactPairing.coevaluation #[← pushObj c args[n - 3]!, ← pushObj c args[n - 2]!]
  | some k =>
    if k == c.flavor.coupon then
      let g ← whnf args.back!
      if let some ctor := g.constName? then
        if let some gen := c.gens.find? ctor then return gen
      return ← c.qMap f
    match ← unfoldDefinition? f with
    | some f' => pushHom c f'
    | none => c.qMap f
  | none => c.qMap f

end

/-! ## The command -/

/-- Compile a generated definition, or mark it `noncomputable` if it cannot be compiled. -/
def compileOrMarkNoncomputable (n : Name) : MetaM Unit := do
  try compileDecls #[n] catch _ => modifyEnv (addNoncomputable · n)

/-- Constructors without arguments of an inductive type (after its parameters). -/
def nullaryCtors (ty : Expr) : MetaM (Array Name) := do
  let ty ← whnf ty
  let some I := ty.getAppFn.constName? | return #[]
  let some (.inductInfo info) := (← getEnv).find? I | return #[]
  info.ctors.toArray.filterM fun k => do
    let some (.ctorInfo ci) := (← getEnv).find? k | return false
    return ci.numFields == 0

/-- `diagram_presentation T for S R`: see the module docstring. -/
syntax (name := diagramPresentation) (docComment)? "diagram_presentation " ident " for "
  term:max term:max : command

/-- Find the flavor of `R : HomRel (S.FreeX)`. -/
def detectFlavor (R : Expr) : MetaM (Flavor × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType R)
  let some C := (if ty.isAppOf ``HomRel then ty.getAppArgs[0]? else none)
    | throwError "diagram_presentation: the relations must have type `HomRel C`, not{indentExpr ty}"
  let C ← whnfR C
  for fl in flavors do
    if C.isAppOf fl.free then return (fl, C, C.appArg!)
  throwError "diagram_presentation: `{C}` is not a Tau Ceti free monoidal, braided or rigid category"

elab_rules : command
  | `(command| $[$doc?:docComment]? diagram_presentation $n:ident for $s:term $r:term) =>
    atomically do
    let tname := (← getCurrNamespace) ++ n.getId
    let doc := match doc? with | some d => d.getDocString | none => ""
    let mut lvls : List Name := []
    -- 1. objects, generators and relations
    let gensRels ← liftTermElabM do
      let S ← instantiateMVars (← elabTerm s none)
      let R ← instantiateMVars (← elabTerm r none)
      synthesizeSyntheticMVarsNoPostponing
      let S ← instantiateMVars S
      let R ← instantiateMVars R
      if S.hasMVar || R.hasMVar then
        throwError "diagram_presentation: the signature and relations must be fully determined"
      let (fl, _C, S') ← detectFlavor R
      unless ← isDefEq S S' do
        throwError "diagram_presentation: `{R}` is a relation on the free category of{indentExpr S'}"
      let P ← mkAppM fl.presented #[S, R]
      let Q ← mkAppM fl.quotientFunctor #[R]
      let lps := (collectLevelParams {} P).params.toList
      -- T.obj
      let objTy ← mkAppM ``TauCeti.TensorSignature.Obj #[S] <|> mkAppM ``TauCeti.DualitySignature.Obj #[S]
      let objName := tname ++ `obj
      let objVal ← withLocalDeclD `a objTy fun a => do
        let ofa ← mkAppM fl.ofObj #[a]
        mkLambdaFVars #[a] (← mkAppM ``Prefunctor.obj #[← mkAppM ``Functor.toPrefunctor #[Q], ofa])
      addDecl (.defnDecl { name := objName, levelParams := lps, type := ← mkArrow objTy P,
                           value := objVal, hints := .abbrev, safety := .safe })
      setReducibleAttribute objName
      compileOrMarkNoncomputable objName
      let objC := Lean.mkConst objName (lps.map .param)
      -- generators
      let coupTy ← mkAppM ``TauCeti.TensorSignature.Coupon #[S] <|>
        mkAppM ``TauCeti.DualitySignature.Coupon #[S]
      let ctors ← nullaryCtors coupTy
      if ctors.isEmpty then
        throwError "diagram_presentation: the coupon type{indentExpr coupTy}\nhas no constructors \
          without arguments"
      let srcF ← mkAppM ``TauCeti.TensorSignature.src #[S] <|> mkAppM ``TauCeti.DualitySignature.src #[S]
      let tgtF ← mkAppM ``TauCeti.TensorSignature.tgt #[S] <|> mkAppM ``TauCeti.DualitySignature.tgt #[S]
      let ctx0 : PushCtx := { flavor := fl, P, Q, obj := objC, gens := {} }
      let mut gens : NameMap Expr := {}
      let mut genNames : Array (Name × Name) := #[]
      for k in ctors do
        let kc ← mkConstWithLevelParams k
        let src ← pushWord ctx0 (mkApp srcF kc)
        let tgt ← pushWord ctx0 (mkApp tgtF kc)
        let ty ← mkAppM ``Quiver.Hom #[src, tgt]
        let val ← ctx0.qMap (← mkAppOptM fl.coupon #[some S, some kc])
        unless ← isDefEq (← inferType val) ty do
          throwError "diagram_presentation: the ports of `{k}` do not match{indentExpr ty}"
        let gname := tname ++ Name.mkSimple k.lastComponentAsString
        addDecl (.defnDecl { name := gname, levelParams := lps, type := ty, value := val,
                             hints := .regular 0, safety := .safe })
        let docStr := s!"The generator `{k.lastComponentAsString}` of the presentation `{n.getId}`."
        addDocStringCore gname docStr
        compileOrMarkNoncomputable gname
        gens := gens.insert k (Lean.mkConst gname (lps.map .param))
        genNames := genNames.push (k, gname)
      let ctx : PushCtx := { ctx0 with gens }
      -- relations
      let some RI := R.getAppFn.constName?
        | throwError "diagram_presentation: the relations must be an inductive family"
      let some (.inductInfo rinfo) := (← getEnv).find? RI
        | throwError "diagram_presentation: `{RI}` is not an inductive family"
      let mut rels : Array (Name × Expr × Name) := #[]
      for k in rinfo.ctors do
        let kc ← mkConstWithLevelParams k
        let kty ← inferType (mkAppN kc R.getAppArgs)
        let pf ← forallTelescope kty fun xs body => do
          let args := body.getAppArgs
          let f := args[args.size - 2]!
          let g := args[args.size - 1]!
          let stmt ← mkEq (← pushHom ctx f) (← pushHom ctx g)
          let snd ← mkAppM fl.sound #[mkAppN (mkAppN kc R.getAppArgs) xs]
          unless ← isDefEq stmt (← inferType snd) do
            throwError "diagram_presentation: could not restate the relation `{k}` as{indentExpr stmt}"
          mkLambdaFVars xs (← mkExpectedTypeHint snd stmt)
        rels := rels.push (Name.mkSimple k.lastComponentAsString, pf, k)
      return (lps, fl, S, R, P, genNames, rels)
    let (lps, fl, S, R, _P, genNames, rels) := gensRels
    lvls := lps
    -- 2. evaluation lemmas `T.eval_c`
    for (k, gname) in genNames do
      let ename := tname ++ Name.mkSimple ("eval_" ++ k.lastComponentAsString)
      liftTermElabM do
        let liftC ← mkConstWithFreshMVarLevels fl.lift
        let (ms, _, _) ← forallMetaTelescopeReducing (← inferType liftC) (some 2)
        unless ← isDefEq ms[0]! S <&&> isDefEq ms[1]! R do
          throwError "diagram_presentation: cannot instantiate `{fl.lift}`"
        let liftSR ← instantiateMVars (mkAppN liftC ms)
        let ty ← instantiateMVars (← inferType liftSR)
        let stmt ← forallTelescope ty fun xs F => do
          unless F.isAppOf ``CategoryTheory.Functor do throwError "diagram_presentation: unexpected `{fl.lift}`"
          let Fn := mkAppN liftSR xs
          let fo := xs[xs.size - 3]!
          let fc := xs[xs.size - 2]!
          let h := xs[xs.size - 1]!
          let gen := Lean.mkConst gname (lps.map .param)
          let lhs ← mkAppM ``Prefunctor.map #[← mkAppM ``Functor.toPrefunctor #[Fn], gen]
          let kc ← mkConstWithLevelParams k
          let rhs := mkApp fc kc
          unless ← isDefEq (← inferType lhs) (← inferType rhs) do
            throwError "diagram_presentation: the evaluation of `{gname}` is ill-typed"
          let eq ← mkEq lhs rhs
          let cpn ← mkAppOptM fl.coupon #[some S, some kc]
          let p1 ← mkAppM fl.liftMap #[fo, fc, h, cpn]
          let p2 ← mkAppM fl.freeLiftMapCoupon #[fo, fc, kc]
          let pf ← mkExpectedTypeHint (← mkEqTrans p1 p2) eq
          return (← mkForallFVars xs eq, ← mkLambdaFVars xs pf)
        let (sty, spf) := stmt
        let sty ← instantiateMVars sty
        let spf ← instantiateMVars spf
        let sty ← Term.levelMVarToParam sty
        let spf ← instantiateMVars spf
        let ls := (collectLevelParams {} sty).params.toList
        addDecl (.thmDecl { name := ename, levelParams := ls, type := sty, value := spf })
        addDocStringCore ename s!"Evaluation of the generator `{gname}` in an interpretation."
    -- 3. the template
    liftTermElabM do
      let mut b : Builder := { name := tname, lvls, xs := #[] }
      for (_, gname) in genNames do
        let g ← mkGenerator #[] (Name.mkSimple gname.lastComponentAsString)
          (Lean.mkConst gname (lvls.map .param)) (some gname) .declared
        b ← b.addGen g
      for (rn, pf, src) in rels do
        b ← b.addLaw rn pf src .declared
      registerTemplate
        { name := tname, levelParams := lvls, telescope := Lean.mkConst ``True, params := #[],
          generators := b.gens, laws := b.laws,
          doc := if doc.isEmpty then s!"The Tau Ceti {fl.name} presentation `{n.getId}`." else doc }

/-! ## Transport to interpretations -/

/-- `presentation_transport e using F` proves the image of an equation `e` of a presented category
under its interpretation functor `F` (`Presented.lift fo fc h`, `PresentedBraided.lift …`,
`PresentedRigid.lift …`), stated in the target category in terms of the interpreted coupons
`fc c`.  Tau Ceti's interpretation functors are strict on the nose (identity tensorator and unit
comparison, structure isomorphisms to structure isomorphisms, coupons to their images), so the
image of `e` *is* the target statement up to definitional unfolding, and the proof is
`congrArg F.map e`, checked by the kernel.  This is how a diagram proof in the free (presented)
category is used in an arbitrary model.

The unfolding goes through `FreeMonoidal.liftMap`, whose body Tau Ceti does not `@[expose]`; so
this works in non-`module` files (which see all bodies) but not inside a Lean `module`.  The
generated `T.eval_c` lemmas are the corresponding computation rules on generators. -/
macro "presentation_transport " e:term " using " F:term : tactic =>
  `(tactic| exact congrArg (Prefunctor.map (Functor.toPrefunctor $F)) $e)

end Diagram.TauCeti
