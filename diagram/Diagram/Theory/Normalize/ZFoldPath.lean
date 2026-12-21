module

public import Diagram.Theory.Normalize.ZPull

/-!
# Diagram.Theory.Normalize.ZFoldPath — paths through folded bundles, and base change

For an open bundle `B`, a path `P` of the base `B.graph` from `x` to `y` has
* a composite singular map `psing B P h : Fin (B.len x) → Fin (B.len y)` and a composite
  regular map `preg B P h : Fin (B.len y + 1) → Fin (B.len x + 1)` (the Wraith duals,
  composed contravariantly; `preg_eq_regDual` for monotone singular maps);
* lifted paths of `B.total`: `scPath B P h j` of singular-cross arrows from `(x, s_j)` and
  `rcPath B P h i` of regular-cross arrows into `(y, r_i)` (`isPath_scPath`, `isPath_rcPath`).

* **`pathMap_fold`**: the composite of `fold B W` along `P` has singular map `psing`, regular
  map `preg`, and components the composites of `W` along the lifted paths.
* `fold_unfold`: folding inverts unfolding on valid bundles; hence `pathMap_eq_unfold`.
* **Base change.** For `q : GMap T T'` and a valid `E` over `T'`, `GMap.lift q E hE` maps the
  total poset of `pull q E` to that of `E`: `(x, p) ↦ (q x, p)`, legs to legs, cross arrows
  over `e` to the lifted paths over `q.path e`.  `lift_open`: lifts of open maps are open.
  `unfold_pull`: unfolding commutes with pullback; `fold_pull`: so does folding.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

namespace OBundle

variable (B : OBundle)

/-- The composite singular map along a path of the base. -/
def psing : ∀ {x y : Fin B.n} (P : List (Fin B.na)), IsPath B.graph x P y →
    Fin (B.len x) → Fin (B.len y)
  | _, _, [], h, j => Fin.cast (congrArg B.len h) j
  | _, _, a :: P, h, j => psing P h.2 (B.sing a (Fin.cast (congrArg B.len h.1).symm j))

/-- The composite of the Wraith duals along a path of the base (contravariant). -/
def preg : ∀ {x y : Fin B.n} (P : List (Fin B.na)), IsPath B.graph x P y →
    Fin (B.len y + 1) → Fin (B.len x + 1)
  | _, _, [], h, i => Fin.cast (congrArg (fun b => B.len b + 1) h).symm i
  | _, _, a :: P, h, i => Fin.cast (congrArg (fun b => B.len b + 1) h.1)
      (regDual (B.sing a) (preg P h.2 i))

/-- The path of singular-cross arrows over a path of the base, from the singular `j`. -/
def scPath : ∀ {x y : Fin B.n} (P : List (Fin B.na)), IsPath B.graph x P y →
    Fin (B.len x) → List (Fin B.total.na)
  | _, _, [], _, _ => []
  | _, _, a :: P, h, j => B.enc (.sc a (Fin.cast (congrArg B.len h.1).symm j)) ::
      scPath P h.2 (B.sing a (Fin.cast (congrArg B.len h.1).symm j))

/-- The path of regular-cross arrows over a path of the base, into the regular `i`. -/
def rcPath : ∀ {x y : Fin B.n} (P : List (Fin B.na)), IsPath B.graph x P y →
    Fin (B.len y + 1) → List (Fin B.total.na)
  | _, _, [], _, _ => []
  | _, _, a :: P, h, i => B.enc (.rc a (preg B P h.2 i)) :: rcPath P h.2 i

theorem isPath_cons_enc (t : B.TArr) {P : List (Fin B.total.na)} {y : Fin B.total.n}
    (h : IsPath B.total (TArr.tgt B t) P y) : IsPath B.total (TArr.src B t) (B.enc t :: P) y :=
  ⟨B.total_src t, (B.total_tgt t).symm ▸ h⟩

theorem isPath_scPath : ∀ {x y : Fin B.n} (P : List (Fin B.na)) (h : IsPath B.graph x P y)
    (j : Fin (B.len x)), IsPath B.total (B.vtx x (sPos j)) (B.scPath P h j)
      (B.vtx y (sPos (B.psing P h j)))
  | x, y, [], h, j => by subst h; rfl
  | x, y, a :: P, h, j => by
    obtain ⟨rfl, h⟩ := h
    exact B.isPath_cons_enc (.sc a j) (isPath_scPath P h _)

theorem isPath_rcPath : ∀ {x y : Fin B.n} (P : List (Fin B.na)) (h : IsPath B.graph x P y)
    (i : Fin (B.len y + 1)), IsPath B.total (B.vtx x (rPos (B.preg P h i))) (B.rcPath P h i)
      (B.vtx y (rPos i))
  | x, y, [], h, i => by subst h; rfl
  | x, y, a :: P, h, i => by
    obtain ⟨rfl, h⟩ := h
    exact B.isPath_cons_enc (.rc a _) (isPath_rcPath P h i)

theorem psing_append : ∀ {x y z : Fin B.n} (P P' : List (Fin B.na)) (h : IsPath B.graph x P y)
    (h' : IsPath B.graph y P' z) (j : Fin (B.len x)),
    B.psing (P ++ P') (isPath_append h h') j = B.psing P' h' (B.psing P h j)
  | x, y, z, [], P', h, h', j => by subst h; rfl
  | x, y, z, a :: P, P', h, h', j => by
    obtain ⟨rfl, h⟩ := h
    exact psing_append P P' h h' _

theorem preg_append : ∀ {x y z : Fin B.n} (P P' : List (Fin B.na)) (h : IsPath B.graph x P y)
    (h' : IsPath B.graph y P' z) (i : Fin (B.len z + 1)),
    B.preg (P ++ P') (isPath_append h h') i = B.preg P h (B.preg P' h' i)
  | x, y, z, [], P', h, h', i => by subst h; rfl
  | x, y, z, a :: P, P', h, h', i => by
    obtain ⟨rfl, h⟩ := h
    exact congrArg (regDual (B.sing a)) (preg_append P P' h h' i)

theorem scPath_append : ∀ {x y z : Fin B.n} (P P' : List (Fin B.na)) (h : IsPath B.graph x P y)
    (h' : IsPath B.graph y P' z) (j : Fin (B.len x)),
    B.scPath (P ++ P') (isPath_append h h') j = B.scPath P h j ++ B.scPath P' h' (B.psing P h j)
  | x, y, z, [], P', h, h', j => by subst h; rfl
  | x, y, z, a :: P, P', h, h', j => by
    obtain ⟨rfl, h⟩ := h
    exact congrArg (List.cons _) (scPath_append P P' h h' _)

theorem rcPath_append : ∀ {x y z : Fin B.n} (P P' : List (Fin B.na)) (h : IsPath B.graph x P y)
    (h' : IsPath B.graph y P' z) (i : Fin (B.len z + 1)),
    B.rcPath (P ++ P') (isPath_append h h') i = B.rcPath P h (B.preg P' h' i) ++ B.rcPath P' h' i
  | x, y, z, [], P', h, h', i => by subst h; rfl
  | x, y, z, a :: P, P', h, h', i => by
    obtain ⟨rfl, h⟩ := h
    show B.enc (.rc a (B.preg (P ++ P') _ i)) :: B.rcPath (P ++ P') _ i = _
    rw [B.preg_append P P' h h' i, rcPath_append P P' h h' i]
    rfl

theorem psing_congr {x y : Fin B.n} {P P' : List (Fin B.na)} (e : P = P') (h : IsPath B.graph x P y)
    (h' : IsPath B.graph x P' y) : B.psing P h = B.psing P' h' := by subst e; rfl

theorem preg_congr {x y : Fin B.n} {P P' : List (Fin B.na)} (e : P = P') (h : IsPath B.graph x P y)
    (h' : IsPath B.graph x P' y) : B.preg P h = B.preg P' h' := by subst e; rfl

theorem scPath_congr {x y : Fin B.n} {P P' : List (Fin B.na)} (e : P = P')
    (h : IsPath B.graph x P y) (h' : IsPath B.graph x P' y) : B.scPath P h = B.scPath P' h' := by
  subst e; rfl

theorem rcPath_congr {x y : Fin B.n} {P P' : List (Fin B.na)} (e : P = P')
    (h : IsPath B.graph x P y) (h' : IsPath B.graph x P' y) : B.rcPath P h = B.rcPath P' h' := by
  subst e; rfl

section Mono
variable {B} (hM : ∀ a, Monotone (B.sing a))
include hM

theorem psing_mono : ∀ {x y : Fin B.n} (P : List (Fin B.na)) (h : IsPath B.graph x P y),
    Monotone (B.psing P h)
  | x, y, [], h => by subst h; exact fun _ _ h => h
  | x, y, a :: P, h => by
    obtain ⟨rfl, h⟩ := h
    exact (psing_mono P h).comp (hM a)

/-- For monotone singular maps, the composite regular map is the Wraith dual of the
composite singular map. -/
theorem preg_eq_regDual : ∀ {x y : Fin B.n} (P : List (Fin B.na)) (h : IsPath B.graph x P y),
    B.preg P h = regDual (B.psing P h)
  | x, y, [], h => by subst h; exact (regDual_id _).symm
  | x, y, a :: P, h => by
    obtain ⟨rfl, h⟩ := h
    funext i
    show regDual (B.sing a) (B.preg P h i) = regDual (fun t => B.psing P h (B.sing a t)) i
    rw [regDual_comp (psing_mono hM P h), preg_eq_regDual P h]

end Mono

theorem vtx_inj {b b' : Fin B.n} {p : Pos (B.len b)} {p' : Pos (B.len b')}
    (h : B.vtx b p = B.vtx b' p') :
    ∃ e : b = b', Fin.cast (congrArg (fun b => 2 * B.len b + 1) e) p = p' := by
  have := congrArg B.vdec h
  rw [vdec_vtx, vdec_vtx] at this
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj this
  exact ⟨rfl, eq_of_heq hp⟩

end OBundle

namespace ZBundle

variable {M : Level}

theorem pathMap_cons_enc (B : OBundle) (W : ZBundle B.total M) (t : B.TArr) (v : Fin B.total.n)
    (P : List (Fin B.total.na)) :
    W.pathMap v (B.enc t :: P) = ZMap.comp (W.map (B.enc t)) (W.pathMap (OBundle.TArr.tgt B t) P) := by
  show ZMap.comp _ (W.pathMap (B.total.tgt (B.enc t)) P) = _
  rw [B.total_tgt]

/-- **Composites along paths of a folded bundle**, componentwise. -/
theorem pathMap_fold (B : OBundle) (W : ZBundle B.total M) :
    ∀ {x y : Fin B.n} (P : List (Fin B.na)) (h : IsPath B.graph x P y),
    (fold B W).pathMap x P = ⟨foldFib B W x, foldFib B W y, B.psing P h, B.preg P h,
      fun j => W.pathMap (B.vtx x (sPos j)) (B.scPath P h j),
      fun i => W.pathMap (B.vtx x (rPos (B.preg P h i))) (B.rcPath P h i)⟩
  | x, y, [], h => by subst h; rfl
  | x, y, a :: P, h => by
    obtain ⟨rfl, h⟩ := h
    show ZMap.comp ((fold B W).map a) ((fold B W).pathMap (B.tgt a) P) = _
    rw [pathMap_fold B W P h]
    refine (ZMap.comp_mk (L := Level.zz M) (foldFib B W (B.src a)) (foldFib B W (B.tgt a))
      (foldFib B W y) _ _ _ _ _ _ _ _).trans ?_
    congr 1 <;> funext k
    · exact (pathMap_cons_enc B W (.sc a k) _ _).symm
    · exact (pathMap_cons_enc B W (.rc a _) _ _).symm

/-- **Folding inverts unfolding** (on bundles whose regular maps are Wraith duals). -/
theorem fold_unfold {G : Graph} {E : ZBundle G (Level.zz M)} (hE : E.OK) :
    fold (E.toO hE.typed) (E.unfold hE.typed) = E := by
  have hT := hE.typed
  have hf : ∀ b, foldFib (E.toO hT) (E.unfold hT) b = E.fib b := fun b =>
    Zigzag.ext' rfl (fun i => unfold_fib_rPos E hT b i) (fun j => unfold_fib_sPos E hT b j)
      (fun j => unfold_map_fwd E hT b j) (fun j => unfold_map_bwd E hT b j)
  have hm : ∀ a, (fold (E.toO hT) (E.unfold hT)).map a = E.map a := fun a =>
    ZMap.ext' ((hf _).trans (hE.dom a).symm) ((hf _).trans (hE.cod a).symm) (fun j => rfl)
      (fun i => by
        rw [(hE.map_ok a).reg_eq]
        exact regDual_val_congr ((E.toO hT).sing a) (E.map a).sing
          (congrArg Zigzag.len (hE.dom a)).symm (fun j => rfl) _ _ rfl)
      (fun j => unfold_map_sc E hT a j) (fun i => unfold_map_rc E hT a i)
  exact congrArg₂ ZBundle.mk (funext hf) (funext hm)

end ZBundle


namespace ZBundle

variable {M N : Level}

theorem singC_of_eq {f g : ZMap N} (e : f = g) (j : Fin f.dom.len) :
    f.singC j = g.singC (Fin.cast (congrArg (fun f => f.dom.len) e) j) := by subst e; rfl

theorem regC_of_eq {f g : ZMap N} (e : f = g) (i : Fin (f.cod.len + 1)) :
    f.regC i = g.regC (Fin.cast (congrArg (fun f => f.cod.len + 1) e) i) := by subst e; rfl

theorem pathMap_single_enc (hL : Lawful M) (B : OBundle) {W : ZBundle B.total M} (hW : W.OK)
    (t : B.TArr) : W.pathMap (OBundle.TArr.src B t) [B.enc t] = W.map (B.enc t) := by
  rw [← B.total_src]; exact pathMap_singleton hL hW _

section Unfold
variable {G : Graph} {E : ZBundle G (Level.zz M)} (hE : E.OK)

/-- **Composites along paths of a valid bundle**, read through its unfolding. -/
theorem pathMap_eq_unfold {x y : Fin G.n} (P : List (Fin G.na)) (h : IsPath G x P y) :
    E.pathMap x P = ⟨foldFib (E.toO hE.typed) (E.unfold hE.typed) x,
      foldFib (E.toO hE.typed) (E.unfold hE.typed) y, (E.toO hE.typed).psing P h,
      (E.toO hE.typed).preg P h,
      fun j => (E.unfold hE.typed).pathMap ((E.toO hE.typed).vtx x (sPos j))
        ((E.toO hE.typed).scPath P h j),
      fun i => (E.unfold hE.typed).pathMap
        ((E.toO hE.typed).vtx x (rPos ((E.toO hE.typed).preg P h i)))
        ((E.toO hE.typed).rcPath P h i)⟩ :=
  (congrArg (fun F => F.pathMap x P) (fold_unfold hE)).symm.trans (pathMap_fold (E.toO hE.typed) (E.unfold hE.typed) (x := x) (y := y) P h)

theorem toO_mono : ∀ a, Monotone ((E.toO hE.typed).sing a) :=
  fun a _ _ h => (hE.map_ok a).mono h

/-- The singular map along a path is the composite singular map. -/
theorem pathMap_sing_val {x y : Fin G.n} (P : List (Fin G.na)) (h : IsPath G x P y)
    (j : Fin (E.pathMap x P).dom.len) (j' : Fin ((E.toO hE.typed).len x)) (hj : j.val = j'.val) :
    ((E.pathMap x P).sing j).val = ((E.toO hE.typed).psing P h j').val :=
  sing_val_of_eq (pathMap_eq_unfold hE P h) j j' hj

end Unfold

end ZBundle

/-! ## Base change -/

section Lift
variable {T T' : Graph} {M : Level} (q : GMap T T') (E : ZBundle T' (Level.zz M)) (hE : E.OK)

/-- The shape of the pullback. -/
abbrev pullO : OBundle := (ZBundle.pull q E).toO (ZBundle.pull_typed q hE.typed)

/-- The singular maps of the pullback are the composite singular maps. -/
theorem pullO_sing (e : Fin T.na) :
    (pullO q E hE).sing e = (E.toO hE.typed).psing (q.path e) (q.isPath e) :=
  funext fun j => Fin.ext (ZBundle.pathMap_sing_val hE _ (q.isPath e) _ j rfl)

theorem pullO_regDual (e : Fin T.na) :
    regDual ((pullO q E hE).sing e) = (E.toO hE.typed).preg (q.path e) (q.isPath e) := by
  rw [pullO_sing, OBundle.preg_eq_regDual (ZBundle.toO_mono hE)]
  rfl

/-- The lift of elements. -/
def liftV (w : Fin (pullO q E hE).nV) : Fin (E.toO hE.typed).nV :=
  (E.toO hE.typed).vtx (q.v ((pullO q E hE).vdec w).1) ((pullO q E hE).vdec w).2

theorem liftV_vtx (x : Fin T.n) (p : Pos ((pullO q E hE).len x)) :
    liftV q E hE ((pullO q E hE).vtx x p) = (E.toO hE.typed).vtx (q.v x) p := by
  unfold liftV; rw [OBundle.vdec_vtx]

/-- The lift of arrows. -/
def liftArr : (pullO q E hE).TArr → List (Fin (E.toO hE.typed).total.na)
  | .fwd x j => [(E.toO hE.typed).enc (.fwd (q.v x) j)]
  | .bwd x j => [(E.toO hE.typed).enc (.bwd (q.v x) j)]
  | .sc e j => (E.toO hE.typed).scPath (q.path e) (q.isPath e) j
  | .rc e i => (E.toO hE.typed).rcPath (q.path e) (q.isPath e) i

theorem isPath_liftArr (t : (pullO q E hE).TArr) :
    IsPath (E.toO hE.typed).total (liftV q E hE (OBundle.TArr.src _ t)) (liftArr q E hE t)
      (liftV q E hE (OBundle.TArr.tgt _ t)) := by
  cases t with
  | fwd x j =>
    show IsPath (E.toO hE.typed).total (liftV q E hE ((pullO q E hE).vtx x _)) _ (liftV q E hE ((pullO q E hE).vtx x _))
    rw [liftV_vtx, liftV_vtx]
    exact (E.toO hE.typed).isPath_cons_enc (.fwd (q.v x) j) rfl
  | bwd x j =>
    show IsPath (E.toO hE.typed).total (liftV q E hE ((pullO q E hE).vtx x _)) _ (liftV q E hE ((pullO q E hE).vtx x _))
    rw [liftV_vtx, liftV_vtx]
    exact (E.toO hE.typed).isPath_cons_enc (.bwd (q.v x) j) rfl
  | sc e j =>
    show IsPath (E.toO hE.typed).total (liftV q E hE ((pullO q E hE).vtx (T.src e) (sPos j))) _
      (liftV q E hE ((pullO q E hE).vtx (T.tgt e) (sPos ((pullO q E hE).sing e j))))
    rw [liftV_vtx, liftV_vtx, pullO_sing]
    exact (E.toO hE.typed).isPath_scPath _ (q.isPath e) j
  | rc e i =>
    show IsPath (E.toO hE.typed).total (liftV q E hE ((pullO q E hE).vtx (T.src e)
        (rPos (regDual ((pullO q E hE).sing e) i)))) _
      (liftV q E hE ((pullO q E hE).vtx (T.tgt e) (rPos i)))
    rw [liftV_vtx, liftV_vtx, pullO_regDual]
    exact (E.toO hE.typed).isPath_rcPath _ (q.isPath e) i

/-- **The lift of a map of bases to the total posets**: `(x, p) ↦ (q x, p)`, legs to legs,
cross arrows to the lifted paths. -/
def GMap.lift : GMap (pullO q E hE).total (E.toO hE.typed).total where
  v := liftV q E hE
  path e := liftArr q E hE ((pullO q E hE).dec e)
  isPath e := isPath_liftArr q E hE ((pullO q E hE).dec e)

theorem lift_v_vtx (x : Fin T.n) (p : Pos ((pullO q E hE).len x)) :
    (q.lift E hE).v ((pullO q E hE).vtx x p) = (E.toO hE.typed).vtx (q.v x) p :=
  liftV_vtx q E hE x p

theorem lift_path_enc (t : (pullO q E hE).TArr) :
    (q.lift E hE).path ((pullO q E hE).enc t) = liftArr q E hE t :=
  congrArg (liftArr q E hE) ((pullO q E hE).dec_enc t)

theorem psing_pull : ∀ {x y : Fin T.n} (P : List (Fin T.na)) (h : IsPath T x P y)
    (j : Fin ((pullO q E hE).len x)),
    (pullO q E hE).psing P h j = (E.toO hE.typed).psing (P.flatMap q.path) (isPath_flatMap q h) j
  | x, y, [], h, j => by subst h; rfl
  | x, y, a :: P, h, j => by
    obtain ⟨rfl, h⟩ := h
    show (pullO q E hE).psing P h ((pullO q E hE).sing a j) =
      (E.toO hE.typed).psing (q.path a ++ P.flatMap q.path)
        (isPath_append (q.isPath a) (isPath_flatMap q h)) j
    rw [OBundle.psing_append (E.toO hE.typed) (q.path a) (P.flatMap q.path) (q.isPath a)
      (isPath_flatMap q h) j, ← pullO_sing, psing_pull P h]

theorem preg_pull : ∀ {x y : Fin T.n} (P : List (Fin T.na)) (h : IsPath T x P y)
    (i : Fin ((pullO q E hE).len y + 1)),
    (pullO q E hE).preg P h i = (E.toO hE.typed).preg (P.flatMap q.path) (isPath_flatMap q h) i
  | x, y, [], h, i => by subst h; rfl
  | x, y, a :: P, h, i => by
    obtain ⟨rfl, h⟩ := h
    show regDual ((pullO q E hE).sing a) ((pullO q E hE).preg P h i) =
      (E.toO hE.typed).preg (q.path a ++ P.flatMap q.path)
        (isPath_append (q.isPath a) (isPath_flatMap q h)) i
    rw [OBundle.preg_append (E.toO hE.typed) (q.path a) (P.flatMap q.path) (q.isPath a)
      (isPath_flatMap q h) i, ← pullO_regDual, preg_pull P h]

theorem scPath_pull : ∀ {x y : Fin T.n} (P : List (Fin T.na)) (h : IsPath T x P y)
    (j : Fin ((pullO q E hE).len x)),
    ((pullO q E hE).scPath P h j).flatMap (q.lift E hE).path =
      (E.toO hE.typed).scPath (P.flatMap q.path) (isPath_flatMap q h) j
  | x, y, [], h, j => by subst h; rfl
  | x, y, a :: P, h, j => by
    obtain ⟨rfl, h⟩ := h
    show ((pullO q E hE).enc (.sc a j) :: (pullO q E hE).scPath P h ((pullO q E hE).sing a j)).flatMap
        (q.lift E hE).path = (E.toO hE.typed).scPath (q.path a ++ P.flatMap q.path)
        (isPath_append (q.isPath a) (isPath_flatMap q h)) j
    rw [List.flatMap_cons, lift_path_enc, scPath_pull P h, OBundle.scPath_append (E.toO hE.typed)
      (q.path a) (P.flatMap q.path) (q.isPath a) (isPath_flatMap q h) j, ← pullO_sing]
    rfl

theorem rcPath_pull : ∀ {x y : Fin T.n} (P : List (Fin T.na)) (h : IsPath T x P y)
    (i : Fin ((pullO q E hE).len y + 1)),
    ((pullO q E hE).rcPath P h i).flatMap (q.lift E hE).path =
      (E.toO hE.typed).rcPath (P.flatMap q.path) (isPath_flatMap q h) i
  | x, y, [], h, i => by subst h; rfl
  | x, y, a :: P, h, i => by
    obtain ⟨rfl, h⟩ := h
    show ((pullO q E hE).enc (.rc a ((pullO q E hE).preg P h i)) :: (pullO q E hE).rcPath P h i).flatMap
        (q.lift E hE).path = (E.toO hE.typed).rcPath (q.path a ++ P.flatMap q.path)
        (isPath_append (q.isPath a) (isPath_flatMap q h)) i
    rw [List.flatMap_cons, lift_path_enc, rcPath_pull P h, OBundle.rcPath_append (E.toO hE.typed)
      (q.path a) (P.flatMap q.path) (q.isPath a) (isPath_flatMap q h) i, ← preg_pull]
    rfl

/-- **Lifts of open maps are open.** -/
theorem lift_open (hq : q.Open) : (q.lift E hE).Open := by
  intro w t ht
  obtain ⟨x, p, rfl⟩ : ∃ x p, (pullO q E hE).vtx x p = w := ⟨_, _, (pullO q E hE).vtx_vdec w⟩
  obtain ⟨t, rfl⟩ : ∃ t', (E.toO hE.typed).enc t' = t := ⟨_, (E.toO hE.typed).enc_dec t⟩
  rw [lift_v_vtx, OBundle.total_tgt] at ht
  cases t with
  | fwd b j =>
    obtain ⟨rfl, rfl⟩ := OBundle.vtx_inj _ ht
    exact ⟨_, [(pullO q E hE).enc (.fwd x j)], (pullO q E hE).isPath_cons_enc (.fwd x j) rfl,
      by rw [List.flatMap_singleton, lift_path_enc]; rfl⟩
  | bwd b j =>
    obtain ⟨rfl, rfl⟩ := OBundle.vtx_inj _ ht
    exact ⟨_, [(pullO q E hE).enc (.bwd x j)], (pullO q E hE).isPath_cons_enc (.bwd x j) rfl,
      by rw [List.flatMap_singleton, lift_path_enc]; rfl⟩
  | sc a j =>
    obtain ⟨e, hp⟩ := OBundle.vtx_inj _ ht
    clear ht
    subst hp
    obtain ⟨x₀, P₀, hP, hfl⟩ := hq x a e
    have e₀ : T'.src a = q.v x₀ := GMap.Open.src_eq hP hfl
    let j₀ : Fin ((pullO q E hE).len x₀) := Fin.cast (congrArg (E.toO hE.typed).len e₀) j
    have hs : (pullO q E hE).psing P₀ hP j₀ = Fin.cast (congrArg (E.toO hE.typed).len e)
        ((E.toO hE.typed).sing a j) := by
      rw [psing_pull, OBundle.psing_congr (E.toO hE.typed) hfl _
        (⟨e₀, e⟩ : IsPath (E.toO hE.typed).graph _ [a] _)]
      rfl
    refine ⟨(pullO q E hE).vtx x₀ (sPos j₀), (pullO q E hE).scPath P₀ hP j₀, ?_, ?_⟩
    · have h1 := (pullO q E hE).isPath_scPath P₀ hP j₀
      rw [hs] at h1
      exact h1
    · rw [scPath_pull, OBundle.scPath_congr (E.toO hE.typed) hfl _
        (⟨e₀, e⟩ : IsPath (E.toO hE.typed).graph _ [a] _)]
      rfl
  | rc a i =>
    obtain ⟨e, hp⟩ := OBundle.vtx_inj _ ht
    clear ht
    subst hp
    obtain ⟨x₀, P₀, hP, hfl⟩ := hq x a e
    have e₀ : T'.src a = q.v x₀ := GMap.Open.src_eq hP hfl
    let i₀ : Fin ((pullO q E hE).len x + 1) :=
      Fin.cast (congrArg (fun b => (E.toO hE.typed).len b + 1) e) i
    refine ⟨_, _, (pullO q E hE).isPath_rcPath P₀ hP i₀, ?_⟩
    · rw [rcPath_pull, OBundle.rcPath_congr (E.toO hE.typed) hfl _
        (⟨e₀, e⟩ : IsPath (E.toO hE.typed).graph _ [a] _)]
      rfl

theorem pull_lift_map_enc (W : ZBundle (E.toO hE.typed).total M) (t : (pullO q E hE).TArr) :
    (ZBundle.pull (q.lift E hE) W).map ((pullO q E hE).enc t) =
      W.pathMap (liftV q E hE (OBundle.TArr.src _ t)) (liftArr q E hE t) := by
  show W.pathMap (liftV q E hE (OBundle.TArr.src _ ((pullO q E hE).dec ((pullO q E hE).enc t))))
    (liftArr q E hE ((pullO q E hE).dec ((pullO q E hE).enc t))) = _
  rw [OBundle.dec_enc]

/-- **Unfolding commutes with pullback**: the unfolding of a pullback is the pullback of the
unfolding along the lifted map. -/
theorem unfold_pull (hL : Lawful M) :
    (ZBundle.pull q E).unfold (ZBundle.pull_typed q hE.typed) =
      ZBundle.pull (q.lift E hE) (E.unfold hE.typed) := by
  have hT := hE.typed
  suffices hm : ∀ e, ((ZBundle.pull q E).unfold (ZBundle.pull_typed q hT)).map e =
      (ZBundle.pull (q.lift E hE) (E.unfold hT)).map e from
    congrArg₂ ZBundle.mk (funext fun w => (ZBundle.unfold_fib E hT _ _).symm) (funext hm)
  intro e
  rw [← (pullO q E hE).enc_dec e]
  generalize (pullO q E hE).dec e = t
  cases t with
  | fwd x j =>
    rw [ZBundle.unfold_map_fwd (ZBundle.pull q E) (ZBundle.pull_typed q hT), pull_lift_map_enc]
    show _ = (E.unfold hT).pathMap (liftV q E hE ((pullO q E hE).vtx x _)) _
    rw [liftV_vtx]
    exact ((ZBundle.pathMap_single_enc hL _ (ZBundle.unfold_ok hE) (.fwd (q.v x) j)).trans
      (ZBundle.unfold_map_fwd E hT _ j)).symm
  | bwd x j =>
    rw [ZBundle.unfold_map_bwd (ZBundle.pull q E) (ZBundle.pull_typed q hT), pull_lift_map_enc]
    show _ = (E.unfold hT).pathMap (liftV q E hE ((pullO q E hE).vtx x _)) _
    rw [liftV_vtx]
    exact ((ZBundle.pathMap_single_enc hL _ (ZBundle.unfold_ok hE) (.bwd (q.v x) j)).trans
      (ZBundle.unfold_map_bwd E hT _ j)).symm
  | sc e j =>
    rw [ZBundle.unfold_map_sc (ZBundle.pull q E) (ZBundle.pull_typed q hT), pull_lift_map_enc]
    show _ = (E.unfold hT).pathMap (liftV q E hE ((pullO q E hE).vtx (T.src e) (sPos j))) _
    rw [liftV_vtx]
    exact ZBundle.singC_of_eq (ZBundle.pathMap_eq_unfold hE (q.path e) (q.isPath e)) _
  | rc e i =>
    rw [ZBundle.unfold_map_rc (ZBundle.pull q E) (ZBundle.pull_typed q hT), pull_lift_map_enc]
    show _ = (E.unfold hT).pathMap (liftV q E hE ((pullO q E hE).vtx (T.src e)
      (rPos (regDual ((pullO q E hE).sing e) i)))) _
    rw [liftV_vtx, pullO_regDual]
    exact ZBundle.regC_of_eq (ZBundle.pathMap_eq_unfold hE (q.path e) (q.isPath e)) _

/-- **Folding commutes with pullback.** -/
theorem fold_pull (hL : Lawful M) (W : ZBundle (E.toO hE.typed).total M) (hW : W.OK) :
    ZBundle.fold (pullO q E hE) (ZBundle.pull (q.lift E hE) W) = ZBundle.pull q (ZBundle.fold (E.toO hE.typed) W) := by
  have hf : ∀ x, ZBundle.foldFib (pullO q E hE) (ZBundle.pull (q.lift E hE) W) x =
      ZBundle.foldFib (E.toO hE.typed) W (q.v x) := fun x =>
    Zigzag.ext' rfl (fun i => congrArg W.fib (liftV_vtx q E hE x (rPos i)))
      (fun j => congrArg W.fib (liftV_vtx q E hE x (sPos j)))
      (fun j => by
        show (ZBundle.pull (q.lift E hE) W).map ((pullO q E hE).enc (.fwd x j)) = _
        rw [pull_lift_map_enc]
        show W.pathMap (liftV q E hE ((pullO q E hE).vtx x _)) _ = _
        rw [liftV_vtx]
        exact ZBundle.pathMap_single_enc hL _ hW (.fwd (q.v x) j))
      (fun j => by
        show (ZBundle.pull (q.lift E hE) W).map ((pullO q E hE).enc (.bwd x j)) = _
        rw [pull_lift_map_enc]
        show W.pathMap (liftV q E hE ((pullO q E hE).vtx x _)) _ = _
        rw [liftV_vtx]
        exact ZBundle.pathMap_single_enc hL _ hW (.bwd (q.v x) j))
  have hm : ∀ e, (ZBundle.fold (pullO q E hE) (ZBundle.pull (q.lift E hE) W)).map e =
      (ZBundle.pull q (ZBundle.fold (E.toO hE.typed) W)).map e := fun e => by
    show _ = (ZBundle.fold (E.toO hE.typed) W).pathMap (q.v (T.src e)) (q.path e)
    rw [ZBundle.pathMap_fold (E.toO hE.typed) W (x := q.v (T.src e)) (y := q.v (T.tgt e))
      (q.path e) (q.isPath e)]
    refine ZMap.ext' (hf _) (hf _) (fun j => ?_) (fun i => ?_) (fun j => ?_) (fun i => ?_)
    · show ((pullO q E hE).sing e j).val = _
      rw [pullO_sing]; rfl
    · show (regDual ((pullO q E hE).sing e) i).val = _
      rw [pullO_regDual]; rfl
    · show (ZBundle.pull (q.lift E hE) W).map ((pullO q E hE).enc (.sc e j)) = _
      rw [pull_lift_map_enc]
      show W.pathMap (liftV q E hE ((pullO q E hE).vtx (T.src e) (sPos j))) _ = _
      rw [liftV_vtx]; rfl
    · show (ZBundle.pull (q.lift E hE) W).map ((pullO q E hE).enc (.rc e i)) = _
      rw [pull_lift_map_enc]
      show W.pathMap (liftV q E hE ((pullO q E hE).vtx (T.src e)
        (rPos (regDual ((pullO q E hE).sing e) i)))) _ = _
      rw [liftV_vtx, pullO_regDual]; rfl
  exact congrArg₂ ZBundle.mk (funext hf) (funext hm)

end Lift

end Diagram.Theory.Normalize
