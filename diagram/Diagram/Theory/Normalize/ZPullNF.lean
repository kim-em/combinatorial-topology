module

public import Diagram.Theory.Normalize.ZPull
public import Diagram.Theory.Normalize.Canonical

/-!
# Diagram.Theory.Normalize.ZPullNF — the fixed-base normal form commutes with open pullback

* `descMap_id`: descending an identity along one coarsening on both sides gives the identity
  of the coarse zigzag.
* **`pathMap_nfOf`**: over a lawful level, the composite of the coarse maps of a top
  coarsening along a path is the descent of the fine composite.  Consequently coarse
  bundles respect every parallel relation the fine bundle respects (`resp_nfOf`).
* `closed_pathMap`: a forward-closed family of singulars is closed along the singular map of
  every composite along a path.
* `pullC q c`: the pullback of a top coarsening along a map of bases, with fibre
  `c.fib (q.v x)` over `x`; **`nfOf_pullC`**: `nfOf (pullC q c) = pull q (nfOf c)`.
* `pathMap_pull`: composites of a pullback along a path are composites along the image path.
* **`closureFam_pull`**: along an open map of bases, the closure of the pullback is the
  pullback of the closure.
* **`stage1_pull`, `nf_pull`**: along an open map of bases, stage 1 and the fixed-base normal
  form commute with pullback.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

variable {M : Level}

/-! ## Descended identities -/

theorem descClosed_id {Z : Zigzag M} (e : LCoarsening (ofZigzag Z)) :
    DescClosed (ZMap.id Z) rfl rfl e e := fun _ hj => hj

/-- **Descending an identity** along one coarsening gives the identity of the coarse zigzag. -/
theorem descMap_id {Z : Zigzag M} (e : LCoarsening (ofZigzag Z))
    (h : DescClosed (ZMap.id Z) rfl rfl e e) :
    descMap (ZMap.id Z) rfl rfl e e h = ZMap.id e.tgt.toZigzag := by
  have hs : ∀ j' : Fin e.m, e.tgt.obj (sPos j') = Z.sing (e.back j') := fun j' =>
    calc e.tgt.obj (sPos j') = e.tgt.obj (e.map (sPos (e.back j'))) := by
          rw [← sPos_rIdx _ _ (e.ret_back j'), e.rIdx_back]
      _ = (ofZigzag Z).obj (sPos (e.back j')) :=
          congrArg (fun Y => LInt.obj Y (sPos (e.back j'))) e.pull_eq
      _ = Z.sing (e.back j') := ofZigzag_obj_sPos _ _
  have hr : ∀ i' : Fin (e.m + 1), e.tgt.obj (rPos i') = Z.reg (e.rep i') := fun i' =>
    calc e.tgt.obj (rPos i') = e.tgt.obj (e.map (rPos (e.rep i'))) := by rw [e.map_rep]
      _ = (ofZigzag Z).obj (rPos (e.rep i')) :=
          congrArg (fun Y => LInt.obj Y (rPos (e.rep i'))) e.pull_eq
      _ = Z.reg (e.rep i') := ofZigzag_obj_rPos _ _
  have hid : (fun j' => rIdx e.map _ (h _ (e.ret_back j'))) = fun j' : Fin e.m => j' :=
    funext fun j' => e.rIdx_back j'
  refine (ZMap.eq_id_iff _).mpr ⟨rfl, fun j' => congrArg Fin.val (e.rIdx_back j'), fun i => ?_,
    fun j' => congrArg M.id (hs j').symm, fun i' => congrArg M.id (hr i').symm⟩
  show (regDual (fun j' => rIdx e.map _ (h _ (e.ret_back j'))) i).val = i.val
  rw [hid, regDual_id]

namespace ZBundle

variable {T T' : Graph}

/-! ## Coarse composites along paths -/

section PathNF
variable (hL : Lawful M) {F : ZBundle T M} (hF : F.OK) (c : F.Coarsening hF.typed)
include hL

/-- **Coarse composites are descents of fine composites**, over a lawful level. -/
theorem pathMap_nfOf : ∀ (x : Fin T.n) (P : List (Fin T.na)) (y : Fin T.n) (hP : IsPath T x P y),
    ∃ h, (nfOf c).pathMap x P = descMap (F.pathMap x P) (pathMap_dom F hF.typed x P y hP)
      (pathMap_cod F hF.typed x P y hP) (c.fib x) (c.fib y) h
  | x, [], y, hP => by
    obtain rfl : x = y := hP
    exact ⟨descClosed_id (c.fib x), (descMap_id (c.fib x) (descClosed_id _)).symm⟩
  | _, a :: P, y, hP => by
    obtain ⟨rfl, hP'⟩ := hP
    obtain ⟨h₂, e₂⟩ := pathMap_nfOf (T.tgt a) P y hP'
    have h₁ : DescClosed (F.map a) (hF.dom a) (hF.cod a) (c.fib (T.src a)) (c.fib (T.tgt a)) :=
      c.closed a
    refine ⟨descClosed_comp h₁ h₂, ?_⟩
    show ZMap.comp (coarseMapOf c a) ((nfOf c).pathMap (T.tgt a) P) = _
    rw [e₂, coarseMapOf_eq_descMap c a]
    exact descMap_comp hL (hF.map_ok a) (pathMap_ok hL hF _ P y hP') _ _ _ _ _ _ _ h₁ h₂ _

/-- Coarse bundles respect every parallel relation the fine bundle respects. -/
theorem resp_nfOf {S : Rel T} (hS : S.Parallel) (hR : F.Resp S) : (nfOf c).Resp S := by
  intro x P P' hxP
  obtain ⟨y, hP, hP'⟩ := hS x P P' hxP
  obtain ⟨h, e⟩ := pathMap_nfOf hL hF c x P y hP
  obtain ⟨h', e'⟩ := pathMap_nfOf hL hF c x P' y hP'
  rw [e, e']
  exact descMap_congr (hR x P P' hxP) _ _ _ _ _ _ _ _

end PathNF

/-! ## Closure along paths -/

/-- The singular map of a composite, on values. -/
theorem comp_sing_val {f g : ZMap M} (h : f.cod = g.dom) (k : Fin (ZMap.comp f g).dom.len)
    (k₁ : Fin f.dom.len) (hk : k.val = k₁.val) (k₂ : Fin g.dom.len)
    (hk₂ : k₂.val = (f.sing k₁).val) : ((ZMap.comp f g).sing k).val = (g.sing k₂).val := by
  obtain ⟨fd, fc, fs, fr, fsc, frc⟩ := f
  obtain ⟨gd, gc, gs, gr, gsc, grc⟩ := g
  simp only at h
  subst h
  have key : ∀ (G : ZMap M) (_ : G = ⟨fd, gc, fun j => gs (fs j), fun i => fr (gr i),
      fun j => M.comp (fsc j) (gsc (fs j)), fun i => M.comp (frc (gr i)) (grc i)⟩)
      (k : Fin G.dom.len), k.val = k₁.val → (G.sing k).val = (gs k₂).val := by
    intro G hG k hk; subst hG
    have e1 : k = k₁ := Fin.ext hk
    have e2 : k₂ = fs k₁ := Fin.ext hk₂
    subst e1 e2; rfl
  exact key _ (ZMap.comp_mk _ _ _ _ _ _ _ _ _ _ _) k hk

/-- Equal maps have equal singular maps, on values. -/
theorem sing_val_congr {f g : ZMap M} (h : f = g) (k : Fin f.dom.len) (k' : Fin g.dom.len)
    (hk : k.val = k'.val) : (f.sing k).val = (g.sing k').val := by
  subst h; rw [Fin.ext hk]

section Closure
variable {F : ZBundle T M} (hF : F.Typed) (R : ∀ b, Fin ((F.toO hF).len b) → Bool)
  (hR : (F.toO hF).ForwardClosed R)
include hR

/-- A forward-closed family is closed along the singular map of every composite along a
path, on values. -/
theorem closed_pathMap_val : ∀ (x : Fin T.n) (P : List (Fin T.na)) (y : Fin T.n)
    (_ : IsPath T x P y) (j : Fin (F.fib x).len) (k : Fin (F.pathMap x P).dom.len)
    (_ : k.val = j.val) (hl : ((F.pathMap x P).sing k).val < (F.fib y).len),
    R x j = true → R y ⟨((F.pathMap x P).sing k).val, hl⟩ = true
  | x, [], y, hP, j, k, hk, hl, hj => by
    obtain rfl : x = y := hP
    exact (fam_congr R rfl (j := j) (j' := ⟨_, hl⟩) hk.symm).symm.trans hj
  | _, a :: P, y, hP, j, k, hk, hl, hj => by
    obtain ⟨rfl, hP'⟩ := hP
    have h1 := hR a j hj
    have hd := pathMap_dom F hF _ P y hP'
    let k₂ : Fin (F.pathMap (T.tgt a) P).dom.len :=
      Fin.cast (congrArg Zigzag.len hd).symm ((F.toO hF).sing a j)
    have hc := (hF.cod a).trans hd.symm
    have e := comp_sing_val hc k (Fin.cast (congrArg Zigzag.len (hF.dom a)).symm j) hk k₂ rfl
    have := closed_pathMap_val (T.tgt a) P y hP' ((F.toO hF).sing a j) k₂ rfl
      (by rw [← e]; exact hl) h1
    refine (fam_congr R rfl ?_).trans this
    exact e

/-- A forward-closed family is closed along the singular map of every composite along a
path. -/
theorem closed_pathMap (x : Fin T.n) (P : List (Fin T.na)) (y : Fin T.n) (hP : IsPath T x P y)
    (j : Fin (F.fib x).len) (hj : R x j = true) :
    R y (Fin.cast (congrArg Zigzag.len (pathMap_cod F hF x P y hP))
      ((F.pathMap x P).sing (Fin.cast (congrArg Zigzag.len (pathMap_dom F hF x P y hP)).symm j))) =
      true :=
  closed_pathMap_val hF R hR x P y hP j _ rfl _ hj

end Closure

/-! ## Pulled-back coarsenings -/

section PullC
variable (q : GMap T T') {F : ZBundle T' M} {hF : F.Typed}

/-- **The pullback of a top coarsening** along a map of bases. -/
def pullC (c : F.Coarsening hF) : (pull q F).Coarsening (pull_typed q hF) where
  fib x := c.fib (q.v x)
  closed e j hj :=
    closed_pathMap hF (fun b => Normalize.ret (c.fib b).map) c.closed _ _ _ (q.isPath e) j hj

theorem ret_pullC (c : F.Coarsening hF) (x : Fin T.n) : (pullC q c).ret x = c.ret (q.v x) := rfl

/-- **Coarsening commutes with pullback**, over a lawful level. -/
theorem nfOf_pullC (hL : Lawful M) (hF : F.OK) (c : F.Coarsening hF.typed) :
    nfOf (pullC q c) = pull q (nfOf c) := by
  show (⟨czOf (pullC q c), coarseMapOf (pullC q c)⟩ : ZBundle T M) =
    ⟨fun x => czOf c (q.v x), fun e => (nfOf c).pathMap (q.v (T.src e)) (q.path e)⟩
  congr 1
  funext e
  obtain ⟨h, he⟩ := pathMap_nfOf hL hF c _ _ _ (q.isPath e)
  rw [he]
  rfl

end PullC

/-! ## Composites of pullbacks -/

/-- Composites of a pullback along a path are composites along the image path. -/
theorem pathMap_pull (hL : Lawful M) (q : GMap T T') {F : ZBundle T' M} (hF : F.OK) :
    ∀ (x : Fin T.n) (P : List (Fin T.na)) (y : Fin T.n), IsPath T x P y →
      (pull q F).pathMap x P = F.pathMap (q.v x) (P.flatMap q.path)
  | _, [], _, _ => rfl
  | _, a :: P, y, hP => by
    obtain ⟨rfl, hP'⟩ := hP
    show ZMap.comp (F.pathMap (q.v (T.src a)) (q.path a)) ((pull q F).pathMap (T.tgt a) P) = _
    rw [pathMap_pull hL q hF _ P y hP', List.flatMap_cons,
      pathMap_append hL hF (q.isPath a) (isPath_flatMap q hP')]

/-! ## Closures of pullbacks along open maps -/

section ClosurePull
variable [DecidableEq M.Obj] [DecidableEq M.Mor] (hL : Lawful M) (q : GMap T T')
  {F : ZBundle T' M} (hF : F.OK)
include hL

/-- **The closure of an open pullback is the pullback of the closure.** -/
theorem closureFam_pull (hq : q.Open) (x : Fin T.n) :
    ((pull q F).toO (pull_typed q hF.typed)).closureFam ((pull q F).X (pull_typed q hF.typed)) x =
      (F.toO hF.typed).closureFam (F.X hF.typed) (q.v x) := by
  funext k
  apply Bool.eq_iff_iff.mpr
  constructor
  · -- the pulled-back closure of `F` is feasible for the pullback
    intro h
    refine ((pull q F).toO (pull_typed q hF.typed)).closureFam_least
      ((pull q F).X (pull_typed q hF.typed))
      (fun x => (F.toO hF.typed).closureFam (F.X hF.typed) (q.v x))
      (fun e j hj => ?_) (fun x j hj => ?_) x k h
    · exact closed_pathMap hF.typed _ ((F.toO hF.typed).closureFam_closed (F.X hF.typed)) _ _ _
        (q.isPath e) j hj
    · exact (F.toO hF.typed).nonTriv_le_closureFam (F.X hF.typed) (q.v x) j hj
  · -- the family of singulars all of whose lifts are in the closure is feasible for `F`
    intro h
    let R : ∀ b, Fin ((F.toO hF.typed).len b) → Bool := fun v j =>
      decide (∀ y (hy : q.v y = v),
        ((pull q F).toO (pull_typed q hF.typed)).closureFam ((pull q F).X (pull_typed q hF.typed)) y
          ⟨j.val, by show j.val < (F.fib (q.v y)).len; rw [hy]; exact j.isLt⟩ = true)
    have hRx := (F.toO hF.typed).closureFam_least (F.X hF.typed) R (fun a j hj => ?_)
      (fun v j hj => ?_) (q.v x) k h
    · exact (decide_eq_true_iff.mp hRx) x rfl
    · rw [decide_eq_true_iff] at hj ⊢
      intro y hy
      obtain ⟨x', P, hP, hPa⟩ := hq y a hy.symm
      have hsrc := GMap.Open.src_eq hP hPa
      have hj' := hj x' hsrc.symm
      have hc := closed_pathMap (pull_typed q hF.typed) _
        (((pull q F).toO (pull_typed q hF.typed)).closureFam_closed
          ((pull q F).X (pull_typed q hF.typed))) x' P y hP _ hj'
      have hmap : (pull q F).pathMap x' P = F.map a := by
        rw [pathMap_pull hL q hF x' P y hP, hPa, ← hsrc]
        exact pathMap_singleton hL hF a
      refine (fam_congr (((pull q F).toO (pull_typed q hF.typed)).closureFam
        ((pull q F).X (pull_typed q hF.typed))) rfl ?_).symm.trans hc
      exact sing_val_congr hmap _ _ (by rfl)
    · rw [decide_eq_true_iff]
      intro y hy
      subst hy
      exact ((pull q F).toO (pull_typed q hF.typed)).nonTriv_le_closureFam
        ((pull q F).X (pull_typed q hF.typed)) y _ hj

/-- **Stage 1 commutes with open pullback.** -/
theorem stage1_pull (hq : q.Open) :
    (pull q F).stage1 (pull_typed q hF.typed) = pullC q (F.stage1 hF.typed) := by
  apply BCoarsening.eq_of_ret
  funext x
  rw [ret_pullC]
  exact (congrFun (ret_normalizeB _ _) x).trans ((closureFam_pull hL q hF hq x).trans
    (congrFun (ret_normalizeB (F.toO hF.typed) (F.X hF.typed)) (q.v x)).symm)

/-- **The fixed-base normal form commutes with open pullback.** -/
theorem nf_pull (hq : q.Open) :
    (pull q F).nf (pull_typed q hF.typed) = pull q (F.nf hF.typed) := by
  show nfOf ((pull q F).stage1 _) = _
  rw [stage1_pull hL q hF hq]
  exact nfOf_pullC q hL hF _

end ClosurePull

end ZBundle

end Diagram.Theory.Normalize
