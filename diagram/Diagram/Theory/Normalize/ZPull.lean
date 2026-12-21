module

public import Diagram.Theory.Normalize.ZTotal

/-!
# Diagram.Theory.Normalize.ZPull — pulling dense bundles back along maps of bases

A map of presented bases `q : GMap T T'` sends elements to elements and arrows to paths.
The pullback `pull q F` of a dense bundle `F` over `T'` has fibre `F.fib (q.v x)` over `x`
and, over an arrow `e`, the composite of the maps of `F` along the path `q.path e`
(`pathMap`; the identity along the empty path).

* `IsPath`: a list of arrows composable from one element to another.
* `pathMap F x p`: the composite along a path.
* **`pull_ok`**: over a lawful level, the pullback of a valid dense bundle is valid.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

/-- `p` is a path from `x` to `y` in `T`. -/
def IsPath (T : Graph) : Fin T.n → List (Fin T.na) → Fin T.n → Prop
  | x, [], y => x = y
  | x, a :: p, y => T.src a = x ∧ IsPath T (T.tgt a) p y

/-- **Maps of presented bases**: elements to elements, arrows to paths. -/
structure GMap (T T' : Graph) where
  v : Fin T.n → Fin T'.n
  path : Fin T.na → List (Fin T'.na)
  isPath : ∀ e, IsPath T' (v (T.src e)) (path e) (v (T.tgt e))

namespace ZBundle

variable {T T' : Graph} {M : Level}

/-- The composite of the maps of `F` along a path from `x`. -/
def pathMap (F : ZBundle T M) : Fin T.n → List (Fin T.na) → ZMap M
  | x, [] => ZMap.id (F.fib x)
  | _, a :: p => ZMap.comp (F.map a) (pathMap F (T.tgt a) p)

theorem pathMap_dom (F : ZBundle T M) (hF : F.Typed) :
    ∀ (x : Fin T.n) (p : List (Fin T.na)) (y : Fin T.n), IsPath T x p y → (F.pathMap x p).dom = F.fib x
  | _, [], _, _ => rfl
  | _, a :: _, _, h => (ZMap.comp_dom _ _).trans ((hF.dom a).trans (congrArg F.fib h.1))

theorem pathMap_cod (F : ZBundle T M) (hF : F.Typed) :
    ∀ (x : Fin T.n) (p : List (Fin T.na)) (y : Fin T.n), IsPath T x p y → (F.pathMap x p).cod = F.fib y
  | _, [], _, h => congrArg F.fib h
  | _, a :: p, y, h => by
    show (ZMap.comp (F.map a) (F.pathMap (T.tgt a) p)).cod = _
    rw [ZMap.comp_cod _ _ ((hF.cod a).trans (pathMap_dom F hF _ p y h.2).symm)]
    exact pathMap_cod F hF _ p y h.2

/-- Over a lawful level, composites along paths of a valid bundle are valid. -/
theorem pathMap_ok (hL : Lawful M) {F : ZBundle T M} (hF : F.OK) :
    ∀ (x : Fin T.n) (p : List (Fin T.na)) (y : Fin T.n), IsPath T x p y → (F.pathMap x p).OK
  | x, [], _, _ => zz_id_ok hL _ (hF.fib_ok x)
  | _, a :: p, y, h => zz_comp_ok hL _ _ (hF.map_ok a) (pathMap_ok hL hF _ p y h.2)
      ((hF.cod a).trans (pathMap_dom F hF.typed _ p y h.2).symm)

/-- **The pullback** of a dense bundle along a map of bases. -/
def pull (q : GMap T T') (F : ZBundle T' M) : ZBundle T M :=
  ⟨fun x => F.fib (q.v x), fun e => F.pathMap (q.v (T.src e)) (q.path e)⟩

theorem pull_ok (hL : Lawful M) (q : GMap T T') {F : ZBundle T' M} (hF : F.OK) : (pull q F).OK where
  fib_ok x := hF.fib_ok _
  map_ok e := pathMap_ok hL hF _ _ _ (q.isPath e)
  dom e := pathMap_dom F hF.typed _ _ _ (q.isPath e)
  cod e := pathMap_cod F hF.typed _ _ _ (q.isPath e)

end ZBundle

end Diagram.Theory.Normalize
