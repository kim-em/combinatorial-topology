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
* `pathMap_append`, `pathMap_singleton`: composites along concatenated paths compose.
* `Rel T`, `Rel.Parallel`, `Resp F S`: relations between parallel paths of a base, and
  bundles whose composites agree along them (functoriality over chosen squares).
* `GMap.Open`: every arrow into the image of an element lifts to a path into it that
  maps to that arrow alone.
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

theorem isPath_append {T : Graph} : ∀ {x y z : Fin T.n} {P P' : List (Fin T.na)},
    IsPath T x P y → IsPath T y P' z → IsPath T x (P ++ P') z
  | _, _, _, [], _, h, h' => h ▸ h'
  | _, _, _, _ :: _, _, h, h' => ⟨h.1, isPath_append h.2 h'⟩

theorem IsPath.cons {T : Graph} {a : Fin T.na} {P : List (Fin T.na)} {y : Fin T.n}
    (h : IsPath T (T.tgt a) P y) : IsPath T (T.src a) (a :: P) y := ⟨rfl, h⟩

/-- The image of a path under a map of bases. -/
theorem isPath_flatMap {T T' : Graph} (q : GMap T T') : ∀ {x y : Fin T.n} {P : List (Fin T.na)},
    IsPath T x P y → IsPath T' (q.v x) (P.flatMap q.path) (q.v y)
  | _, _, [], h => congrArg q.v h
  | _, _, a :: _, h => by
    obtain ⟨rfl, h⟩ := h
    exact isPath_append (q.isPath a) (isPath_flatMap q h)

/-- **Open maps of bases**: every arrow into the image of `y` lifts to a path into `y`
mapping to that arrow alone. -/
def GMap.Open {T T' : Graph} (q : GMap T T') : Prop :=
  ∀ (y : Fin T.n) (a : Fin T'.na), T'.tgt a = q.v y →
    ∃ x P, IsPath T x P y ∧ P.flatMap q.path = [a]

theorem GMap.Open.src_eq {T T' : Graph} {q : GMap T T'} {y x : Fin T.n} {P : List (Fin T.na)}
    {a : Fin T'.na} (hP : IsPath T x P y) (e : P.flatMap q.path = [a]) : T'.src a = q.v x := by
  have := isPath_flatMap q hP
  rw [e] at this
  exact this.1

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

/-- Composites along concatenated paths compose, over a lawful level. -/
theorem pathMap_append (hL : Lawful M) {F : ZBundle T M} (hF : F.OK) :
    ∀ {x y z : Fin T.n} {P P' : List (Fin T.na)}, IsPath T x P y → IsPath T y P' z →
      F.pathMap x (P ++ P') = ZMap.comp (F.pathMap x P) (F.pathMap y P')
  | x, y, z, [], P', h, h' => by
    subst h
    show _ = ZMap.comp (ZMap.id (F.fib x)) _
    rw [← pathMap_dom F hF.typed x P' z h']
    exact (zz_id_comp hL _ (pathMap_ok hL hF x P' z h')).symm
  | _, y, z, a :: P, P', h, h' => by
    obtain ⟨rfl, h⟩ := h
    show ZMap.comp (F.map a) (F.pathMap _ (P ++ P')) =
      ZMap.comp (ZMap.comp (F.map a) (F.pathMap _ P)) (F.pathMap y P')
    rw [pathMap_append hL hF h h', zz_assoc hL _ _ _ (hF.map_ok a) (pathMap_ok hL hF _ P y h)
      (pathMap_ok hL hF y P' z h') ((hF.cod a).trans (pathMap_dom F hF.typed _ P y h).symm)
      ((pathMap_cod F hF.typed _ P y h).trans (pathMap_dom F hF.typed y P' z h').symm)]

/-- The composite along a one-arrow path. -/
theorem pathMap_singleton (hL : Lawful M) {F : ZBundle T M} (hF : F.OK) (a : Fin T.na) :
    F.pathMap (T.src a) [a] = F.map a := by
  show ZMap.comp (F.map a) (ZMap.id (F.fib (T.tgt a))) = F.map a
  rw [← hF.cod a]
  exact zz_comp_id hL _ (hF.map_ok a)

/-- **The pullback** of a dense bundle along a map of bases. -/
def pull (q : GMap T T') (F : ZBundle T' M) : ZBundle T M :=
  ⟨fun x => F.fib (q.v x), fun e => F.pathMap (q.v (T.src e)) (q.path e)⟩

theorem pull_typed (q : GMap T T') {F : ZBundle T' M} (hF : F.Typed) : (pull q F).Typed :=
  ⟨fun e => pathMap_dom F hF _ _ _ (q.isPath e), fun e => pathMap_cod F hF _ _ _ (q.isPath e)⟩

theorem pull_ok (hL : Lawful M) (q : GMap T T') {F : ZBundle T' M} (hF : F.OK) : (pull q F).OK where
  fib_ok x := hF.fib_ok _
  map_ok e := pathMap_ok hL hF _ _ _ (q.isPath e)
  dom e := pathMap_dom F hF.typed _ _ _ (q.isPath e)
  cod e := pathMap_cod F hF.typed _ _ _ (q.isPath e)

end ZBundle

/-- Relations between paths of a base, from a common element. -/
abbrev Rel (T : Graph) : Type := Fin T.n → List (Fin T.na) → List (Fin T.na) → Prop

/-- The related paths are parallel. -/
def Rel.Parallel {T : Graph} (S : Rel T) : Prop :=
  ∀ x P P', S x P P' → ∃ y, IsPath T x P y ∧ IsPath T x P' y

/-- `F` **respects** `S`: its composites along related paths agree. -/
def ZBundle.Resp {T : Graph} {M : Level} (F : ZBundle T M) (S : Rel T) : Prop :=
  ∀ x P P', S x P P' → F.pathMap x P = F.pathMap x P'

end Diagram.Theory.Normalize
