module

public import DiagramTauCeti.Reflect
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Braided.ExponentSum
public meta import Lean.Elab.Tactic.Basic

/-!
# Refuting braided equations by invariants of the free braided category

`diagram_refute` explains why an equation `lhs = rhs` between morphisms of a braided category `C`
cannot be proved from the braided axioms alone. It reflects both sides into
`(sig C (listArr L)).FreeBraided`, the free braided category whose coupons are the goal's own
arrows `L` (`DiagramTauCeti.Reflect`). Then it finds an invariant of that category, Tau Ceti's
weighted `exponentSum`, that takes different values on the two sides, and proves, checked by the
kernel, that the reflected morphisms differ there.

Two invariants are tried:
* **Crossings:** each object has weight `1`, so a braiding of `m` strands past `n` counts `m * n`,
  and its inverse `-m * n`. This needs every arrow of the goal to preserve its number of strands.
* **Occurrences of an arrow `k`:** objects have weight `0`, and coupon `k` counts `1`.

The free category satisfies only the braided axioms, with the goal's arrows as unrelated
generators. So a difference means the equation is not a consequence of those axioms. It may still
hold in a particular `C`: in a symmetric category, or because of properties of the arrows.
-/

@[expose] public section

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The arrows of a list, indexed by `ℕ` (the identity of the unit past the end). -/
def listArr (L : List (Arrow C)) (k : ℕ) : Arrow C :=
  L.getD k ⟨.unit, .unit, 𝟙 _⟩

/-- The arrow `f` between the words `X` and `Y`. -/
def mkArrow (X Y : FreeMonoidalCategory C) (f : projectObj id X ⟶ projectObj id Y) : Arrow C :=
  ⟨X, Y, f⟩

variable (C) in
/-- The object weight `1`: the strand count. -/
def wOne (_ : C) : ℤ := 1

variable (C) in
/-- The object weight `0`. -/
def wZero (_ : C) : ℤ := 0

/-- The coupon weight counting occurrences of coupon `k`. -/
def occ (k j : ℕ) : ℤ := if j = k then 1 else 0

variable {ι : Type w} (arr : ι → Arrow C)

/-! ## Word weights of the free objects `⟨X⟩` -/

theorem ww_of (w : C → ℤ) (a : C) :
    FreeBraided.wordWeight (S := sig C arr) w ⟨.of a⟩ = w a :=
  FreeBraided.wordWeight_of (S := sig C arr) w a

theorem ww_unit (w : C → ℤ) :
    FreeBraided.wordWeight (S := sig C arr) w ⟨.unit⟩ = 0 :=
  FreeBraided.wordWeight_tensorUnit (S := sig C arr) w

theorem ww_tensor (w : C → ℤ) {X Y : FreeMonoidalCategory C} {x y : ℤ}
    (hX : FreeBraided.wordWeight (S := sig C arr) w ⟨X⟩ = x)
    (hY : FreeBraided.wordWeight (S := sig C arr) w ⟨Y⟩ = y) :
    FreeBraided.wordWeight (S := sig C arr) w ⟨X.tensor Y⟩ = x + y := by
  rw [← hX, ← hY]
  exact FreeBraided.wordWeight_tensor (S := sig C arr) w ⟨X⟩ ⟨Y⟩

/-- An arrow whose two boundaries have the same weight. -/
theorem ww_balanced (w : C → ℤ) {X Y : FreeMonoidalCategory C} {x y : ℤ}
    (hX : FreeBraided.wordWeight (S := sig C arr) w ⟨X⟩ = x)
    (hY : FreeBraided.wordWeight (S := sig C arr) w ⟨Y⟩ = y) (h : x = y) :
    FreeBraided.wordWeight (S := sig C arr) w ⟨X⟩ = FreeBraided.wordWeight (S := sig C arr) w ⟨Y⟩ :=
  by rw [hX, hY, h]

/-! ### The same, for objects of the free category in tensor form -/

theorem wwF_of (w : C → ℤ) (a : C) :
    FreeBraided.wordWeight w (FreeBraided.of (S := sig C arr) a) = w a :=
  FreeBraided.wordWeight_of (S := sig C arr) w a

theorem wwF_unit (w : C → ℤ) : FreeBraided.wordWeight w (𝟙_ (sig C arr).FreeBraided) = 0 :=
  FreeBraided.wordWeight_tensorUnit (S := sig C arr) w

theorem wwF_tensor (w : C → ℤ) {X Y : (sig C arr).FreeBraided} {x y : ℤ}
    (hX : FreeBraided.wordWeight w X = x) (hY : FreeBraided.wordWeight w Y = y) :
    FreeBraided.wordWeight w (X ⊗ Y) = x + y :=
  (FreeBraided.wordWeight_tensor (S := sig C arr) w X Y).trans (congrArg₂ (· + ·) hX hY)

/-- Under weight `0` every coupon is balanced. -/
theorem hw_zero (i : ι) :
    FreeBraided.wordWeight (S := sig C arr) (wZero C) ⟨(arr i).1⟩ =
      FreeBraided.wordWeight (S := sig C arr) (wZero C) ⟨(arr i).2.1⟩ :=
  (FreeBraided.wordWeight_zero _).trans (FreeBraided.wordWeight_zero _).symm

/-- The arrow `a` of `L` has boundaries of the same weight. -/
def bal (L : List (Arrow C)) (w : C → ℤ) (a : Arrow C) : Prop :=
  FreeBraided.wordWeight (S := sig C (listArr L)) w ⟨a.1⟩ =
    FreeBraided.wordWeight (S := sig C (listArr L)) w ⟨a.2.1⟩

theorem bal_nil (L : List (Arrow C)) (w : C → ℤ) : ∀ a ∈ ([] : List (Arrow C)), bal L w a :=
  fun _ h => nomatch h

theorem bal_cons (L : List (Arrow C)) (w : C → ℤ) (a : Arrow C) {l : List (Arrow C)}
    (h : bal L w a) (t : ∀ x ∈ l, bal L w x) : ∀ x ∈ a :: l, bal L w x :=
  List.forall_mem_cons.mpr ⟨h, t⟩

/-- Balance of the coupons of a list, from balance of its members. -/
theorem hw_list (w : C → ℤ) (L : List (Arrow C)) (h : ∀ a ∈ L, bal L w a) (k : ℕ) :
    FreeBraided.wordWeight (S := sig C (listArr L)) w ⟨(listArr L k).1⟩ =
      FreeBraided.wordWeight (S := sig C (listArr L)) w ⟨(listArr L k).2.1⟩ := by
  by_cases hk : k < L.length
  · have e : listArr L k = L[k] := by simp [listArr, List.getD_eq_getElem?_getD, hk]
    rw [e]
    exact h _ (List.getElem_mem hk)
  · have e : listArr L k = ⟨.unit, .unit, 𝟙 _⟩ := by
      simp [listArr, List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk]
    rw [e]

/-! ## Exponent sums -/

section ES

variable {arr} (w : C → ℤ) (fc : ι → ℤ)
  (hw : ∀ i : ι, FreeBraided.wordWeight (S := sig C arr) w ⟨(arr i).1⟩ =
    FreeBraided.wordWeight (S := sig C arr) w ⟨(arr i).2.1⟩)

theorem es_comp {X Y Z : (sig C arr).FreeBraided} {f : X ⟶ Y} {g : Y ⟶ Z} {a b : ℤ}
    (hf : FreeBraided.exponentSum w fc hw f = a) (hg : FreeBraided.exponentSum w fc hw g = b) :
    FreeBraided.exponentSum w fc hw (f ≫ g) = a + b :=
  (FreeBraided.exponentSum_comp w fc hw f g).trans (congrArg₂ (· + ·) hf hg)

theorem es_id (X : (sig C arr).FreeBraided) : FreeBraided.exponentSum w fc hw (𝟙 X) = 0 :=
  FreeBraided.exponentSum_id w fc hw X

theorem es_whiskerLeft (X : (sig C arr).FreeBraided) {Y Z : (sig C arr).FreeBraided}
    {f : Y ⟶ Z} {a : ℤ} (hf : FreeBraided.exponentSum w fc hw f = a) :
    FreeBraided.exponentSum w fc hw (X ◁ f) = a :=
  (FreeBraided.exponentSum_whiskerLeft w fc hw X f).trans hf

theorem es_whiskerRight {X Y : (sig C arr).FreeBraided} {f : X ⟶ Y} {a : ℤ}
    (hf : FreeBraided.exponentSum w fc hw f = a) (Z : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (f ▷ Z) = a :=
  (FreeBraided.exponentSum_whiskerRight w fc hw f Z).trans hf

theorem es_tensorHom {W X Y Z : (sig C arr).FreeBraided} {f : W ⟶ X} {g : Y ⟶ Z} {a b : ℤ}
    (hf : FreeBraided.exponentSum w fc hw f = a) (hg : FreeBraided.exponentSum w fc hw g = b) :
    FreeBraided.exponentSum w fc hw (f ⊗ₘ g) = a + b :=
  (FreeBraided.exponentSum_tensorHom w fc hw f g).trans (congrArg₂ (· + ·) hf hg)

theorem es_associator_hom (X Y Z : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (α_ X Y Z).hom = 0 :=
  FreeBraided.exponentSum_associator_hom w fc hw X Y Z

theorem es_associator_inv (X Y Z : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (α_ X Y Z).inv = 0 :=
  FreeBraided.exponentSum_associator_inv w fc hw X Y Z

theorem es_leftUnitor_hom (X : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (λ_ X).hom = 0 :=
  FreeBraided.exponentSum_leftUnitor_hom w fc hw X

theorem es_leftUnitor_inv (X : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (λ_ X).inv = 0 :=
  FreeBraided.exponentSum_leftUnitor_inv w fc hw X

theorem es_rightUnitor_hom (X : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (ρ_ X).hom = 0 :=
  FreeBraided.exponentSum_rightUnitor_hom w fc hw X

theorem es_rightUnitor_inv (X : (sig C arr).FreeBraided) :
    FreeBraided.exponentSum w fc hw (ρ_ X).inv = 0 :=
  FreeBraided.exponentSum_rightUnitor_inv w fc hw X

theorem es_braiding_hom {X Y : (sig C arr).FreeBraided} {x y : ℤ}
    (hX : FreeBraided.wordWeight w X = x) (hY : FreeBraided.wordWeight w Y = y) :
    FreeBraided.exponentSum w fc hw (β_ X Y).hom = x * y :=
  (FreeBraided.exponentSum_braiding_hom w fc hw X Y).trans (congrArg₂ (· * ·) hX hY)

theorem es_braiding_inv {X Y : (sig C arr).FreeBraided} {x y : ℤ}
    (hX : FreeBraided.wordWeight w X = x) (hY : FreeBraided.wordWeight w Y = y) :
    FreeBraided.exponentSum w fc hw (β_ X Y).inv = -(x * y) :=
  (FreeBraided.exponentSum_braiding_inv w fc hw X Y).trans
    (congrArg (fun z => -z) (congrArg₂ (· * ·) hX hY))

theorem es_coupon (i : ι) :
    FreeBraided.exponentSum w fc hw (FreeBraided.coupon (S := sig C arr) i) = fc i :=
  FreeBraided.exponentSum_coupon (S := sig C arr) w fc hw i

/-- Different exponent sums: different morphisms of the free braided category. -/
theorem ne_of_es {X Y : (sig C arr).FreeBraided} {f g : X ⟶ Y} {a b : ℤ}
    (hf : FreeBraided.exponentSum w fc hw f = a) (hg : FreeBraided.exponentSum w fc hw g = b)
    (h : a ≠ b) : f ≠ g := by
  rintro rfl
  exact h (hf.symm.trans hg)

end ES

end Diagram.TauCeti.Reflect

end

/-! ## The tactic -/

public meta section

open CategoryTheory MonoidalCategory BraidedCategory FreeMonoidalCategory
open TauCeti TauCeti.TensorSignature

namespace Diagram.TauCeti.Reflect

open Lean Meta Elab Tactic

/-- An invariant of `(sig C arr).FreeBraided`: the weights, the balance proof, and the meta-level
weight of a generating object and of a coupon. -/
structure Invariant where
  name : MessageData
  w : Expr
  fc : Expr
  hw : Expr
  objW : Int
  cpnW : Nat → Int

/-- The weight of a word `X` of `C` (as an object `⟨X⟩` of `(sig C arr).FreeBraided`), with a
proof. -/
partial def wwWord (arr w : Expr) (objW : Int) (X : Expr) : MetaM (Int × Expr) := do
  if X.isAppOfArity ``FreeMonoidalCategory.tensor 3 then
    let (x, hX) ← wwWord arr w objW (X.getArg! 1)
    let (y, hY) ← wwWord arr w objW (X.getArg! 2)
    return (x + y, ← mkAppM ``ww_tensor #[arr, w, hX, hY])
  if X.isAppOfArity ``FreeMonoidalCategory.unit 1 then
    return (0, ← mkAppM ``ww_unit #[arr, w])
  if X.isAppOfArity ``FreeMonoidalCategory.of 2 then
    return (objW, ← mkAppM ``ww_of #[arr, w, X.getArg! 1])
  throwError "diagram_refute: unexpected word {X}"

/-- The weight of an object of `(sig C arr).FreeBraided` in tensor form, with a proof. -/
partial def wwFree (arr w : Expr) (objW : Int) (X : Expr) : MetaM (Int × Expr) := do
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorObj 5 then
    let (x, hX) ← wwFree arr w objW (X.getArg! 3)
    let (y, hY) ← wwFree arr w objW (X.getArg! 4)
    return (x + y, ← mkAppM ``wwF_tensor #[arr, w, hX, hY])
  if X.isAppOfArity ``MonoidalCategoryStruct.tensorUnit 3 then
    return (0, ← mkAppM ``wwF_unit #[arr, w])
  if X.isAppOfArity ``FreeBraided.of 2 then
    return (objW, ← mkAppM ``wwF_of #[arr, w, X.getArg! 1])
  throwError "diagram_refute: unexpected free object {X}"

/-- The exponent sum of a free morphism built by `reify`, with a proof. -/
partial def expSum (arr : Expr) (I : Invariant) (f : Expr) : MetaM (Int × Expr) := do
  let n := f.getAppFn.constName?.getD .anonymous
  let k := f.getAppNumArgs
  let base := #[I.w, I.fc, I.hw]
  if n == ``CategoryStruct.comp && k == 7 then
    let (a, ha) ← expSum arr I (f.getArg! 5)
    let (b, hb) ← expSum arr I (f.getArg! 6)
    return (a + b, ← mkAppM ``es_comp (base ++ #[ha, hb]))
  if n == ``CategoryStruct.id && k == 3 then
    return (0, ← mkAppM ``es_id (base.push (f.getArg! 2)))
  if n == ``MonoidalCategoryStruct.whiskerLeft && k == 7 then
    let (a, ha) ← expSum arr I (f.getArg! 6)
    return (a, ← mkAppM ``es_whiskerLeft (base ++ #[f.getArg! 3, ha]))
  if n == ``MonoidalCategoryStruct.whiskerRight && k == 7 then
    let (a, ha) ← expSum arr I (f.getArg! 5)
    return (a, ← mkAppM ``es_whiskerRight (base ++ #[ha, f.getArg! 6]))
  if n == ``MonoidalCategoryStruct.tensorHom && k == 9 then
    let (a, ha) ← expSum arr I (f.getArg! 7)
    let (b, hb) ← expSum arr I (f.getArg! 8)
    return (a + b, ← mkAppM ``es_tensorHom (base ++ #[ha, hb]))
  if (n == ``Iso.hom || n == ``Iso.inv) && k == 5 then
    let hom := n == ``Iso.hom
    let i := f.getArg! 4
    let m := i.getAppFn.constName?.getD .anonymous
    let objs (js : List Nat) := (js.map i.getArg!).toArray
    if m == ``MonoidalCategoryStruct.associator && i.getAppNumArgs == 6 then
      return (0, ← mkAppM (if hom then ``es_associator_hom else ``es_associator_inv)
        (base ++ objs [3, 4, 5]))
    if m == ``MonoidalCategoryStruct.leftUnitor && i.getAppNumArgs == 4 then
      return (0, ← mkAppM (if hom then ``es_leftUnitor_hom else ``es_leftUnitor_inv)
        (base ++ objs [3]))
    if m == ``MonoidalCategoryStruct.rightUnitor && i.getAppNumArgs == 4 then
      return (0, ← mkAppM (if hom then ``es_rightUnitor_hom else ``es_rightUnitor_inv)
        (base ++ objs [3]))
    if m == ``BraidedCategory.braiding && i.getAppNumArgs == 6 then
      let (x, hX) ← wwFree arr I.w I.objW (i.getArg! 4)
      let (y, hY) ← wwFree arr I.w I.objW (i.getArg! 5)
      return (if hom then x * y else -(x * y),
        ← mkAppM (if hom then ``es_braiding_hom else ``es_braiding_inv) (base ++ #[hX, hY]))
  if n == ``FreeBraided.coupon && k == 2 then
    let some j := (f.getArg! 1).nat? | throwError "diagram_refute: coupon index {f.getArg! 1}"
    return (I.cpnW j, ← mkAppM ``es_coupon (base.push (f.getArg! 1)))
  throwError "diagram_refute: unexpected free morphism {f}"

/-- Check `pf : ty` with the kernel, abstracting the local context. -/
def kernelCheck (ty pf : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let pf ← instantiateMVars pf
  let fvars := (← getLCtx).getFVars
  let ty ← mkForallFVars fvars ty
  let pf ← mkLambdaFVars fvars pf
  let ty ← instantiateMVars ty
  let pf ← instantiateMVars pf
  if ty.hasMVar || pf.hasMVar then
    throwError "diagram_refute: the certificate has metavariables"
  let lps := (collectLevelParams (collectLevelParams {} ty) pf).params.toList
  withoutModifyingEnv do
    addDecl (.thmDecl { name := `_diagram_refute_check, levelParams := lps, type := ty,
                        value := pf })

/-- `diagram_refute` proves, checked by the kernel, that the two sides of a braided goal differ in
the free braided category on the goal's arrows, and reports the invariant that separates them.
It never closes the goal: it fails with that explanation, or with "no invariant separates the
sides". -/
elab "diagram_refute" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let some (_, lhs, rhs) := t.eq? | throwError "diagram_refute: the goal is not an equation"
  -- Pass 1: the opaque arrows of the goal.
  let K ← rctx lhs
  let atoms ← IO.mkRef (#[] : Array Expr)
  let atom1 (e : Expr) : MetaM (Expr × Expr) := do
    unless (← atoms.get).contains e do atoms.modify (·.push e)
    univAtom K.obj e
  let K1 := { K with proofs := false, atom := atom1 }
  discard <| reify K1 lhs
  discard <| reify K1 rhs
  let atoms ← atoms.get
  -- Pass 2: the free category on those arrows, indexed by position.
  let (C, cat, mon, _, v, u, arrow) ← braidedOf lhs
  let wordOf (P : Expr) : MetaM Expr := word C P
  let mut elems := #[]
  let mut ends := #[]
  for e in atoms do
    let (P, Q) ← homEnds e
    let wP ← wordOf P
    let wQ ← wordOf Q
    ends := ends.push (wP, wQ)
    elems := elems.push (mkAppN (← cstVU ``mkArrow v u) #[C, cat, mon, wP, wQ, e])
  let L ← mkListLit arrow elems.toList
  let arr := mkApp4 (← cstVU ``listArr v u) C cat mon L
  let S := mkApp5 (← cstVU ``sig v u (w := .zero)) C cat mon (mkConst ``Nat) arr
  let S' ← mkAppM ``TensorSignature.FreeBraided #[S]
  let atom2 (e : Expr) : MetaM (Expr × Expr) := do
    let some j := atoms.findIdx? (· == e) | throwError "diagram_refute: unknown arrow {e}"
    return (← mkAppOptM ``FreeBraided.coupon #[S, mkNatLit j], mkConst ``True.intro)
  let K2 : RCtx :=
    { C := C, S := S, S' := S', interp := mkConst ``True, obj := freeObj S S', atom := atom2,
      proofs := false }
  let (f, _) ← reify K2 lhs
  let (g, _) ← reify K2 rhs
  -- The invariants.
  let mut invs : Array Invariant := #[]
  let wOne := mkApp (← cstVU ``wOne v u) C
  let wZero := mkApp (← cstVU ``wZero v u) C
  -- Crossings, when every arrow preserves the number of strands.
  let mut balanced := some (← mkAppM ``bal_nil #[L, wOne])
  for (e, (wP, wQ)) in (atoms.zip ends).reverse do
    let some t := balanced | break
    let (x, hX) ← wwWord arr wOne 1 wP
    let (y, hY) ← wwWord arr wOne 1 wQ
    if x != y then balanced := none; break
    let hxy ← mkDecideProof (← mkEq (← inferType hX).appArg! (← inferType hY).appArg!)
    let hb ← mkAppM ``ww_balanced #[arr, wOne, hX, hY, hxy]
    let a := mkAppN (← cstVU ``mkArrow v u) #[C, cat, mon, wP, wQ, e]
    balanced := some (← mkAppM ``bal_cons #[L, wOne, a, hb, t])
  if let some hall := balanced then
    let fc ← mkAppM ``occ #[mkNatLit atoms.size]
    let hw ← mkAppM ``hw_list #[wOne, L, hall]
    invs := invs.push ⟨m!"the signed number of crossings", wOne, fc, hw, 1, fun _ => 0⟩
  for j in [0:atoms.size] do
    let fc ← mkAppM ``occ #[mkNatLit j]
    let hw ← mkAppM ``hw_zero #[arr]
    invs := invs.push ⟨m!"the number of occurrences of {atoms[j]!}", wZero, fc, hw,
      0, fun i => if i == j then 1 else 0⟩
  let mut seen : Array MessageData := #[]
  for I in invs do
    let (a, ha) ← expSum arr I f
    let (b, hb) ← expSum arr I g
    if a == b then
      seen := seen.push m!"{I.name} is {a} on both sides"
      continue
    let ne ← mkDecideProof (mkNot (← mkEq (← inferType ha).appArg! (← inferType hb).appArg!))
    let pf ← mkAppM ``ne_of_es #[I.w, I.fc, I.hw, ha, hb, ne]
    kernelCheck (← inferType pf) pf
    throwError m!"diagram_refute: this equation is not a consequence of the axioms of a braided \
      monoidal category: {I.name} is {a} on the left and {b} on the right. The two sides differ \
      in the free braided category on the arrows of the goal (checked by the kernel)."
  throwError m!"diagram_refute: no invariant separates the two sides ({MessageData.joinSep
    seen.toList "; "})"

end Diagram.TauCeti.Reflect
