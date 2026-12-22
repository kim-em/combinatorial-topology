module

public import FCT.Truss.DenseTowerComparisonSplit

/-!
# Coarse shapes and descent of presentations (B4, PR 6 of `wt/briefs/N-fct-tower.md`)

Diagram's tower coarsening of height `n + 2` coarsens the first bundle of
`fold (Z.toO) (TC.target R')`, and its target `nfOf r` unfolds to the coarse upper bundle
`coarseU r`, of which the fine upper bundle is the pullback along `coarseQ r`
(`Diagram.Theory.Normalize.eq_pull_coarseQ`).  On the FCT side the upper part of a split lands
in the pullback of the target's upper tower along the first-level coarsening `c`.  To present
the target, presentations are carried back along the pullback.

* `Bundle.Shape.coarse`: a shape of `p` over `Z.toO`, and a diagram coarsening `r` of `Z` with
  the retained family of an FCT coarsening `c : p → p'` in shape coordinates, give a shape of
  `p'` over `(nfOf r).toO`.  This generalises `LSTower.Out.tShape`.
* `Bundle.DescData q g pt pt'`: a map of graphs `q : G → G'` over a monotone map `g : E → E'`
  of the presented posets, surjective on vertices, hitting every arrow as a one-arrow path, onto
  a graph whose arrows generate the order of `E'`.
* **`Bundle.Shape.descend`**: a shape of the pullback bundle `g^* p` over the open bundle of a
  pullback `pull q U` gives a shape of `p` over `U.toO`, with the same elements
  (`descend_elt`).
* **`Bundle.DensePres.descend`**: the same for dense presentations, at height one.
* **`TPres.descend`**: a presentation of a pulled-back tower `(V.pull g, L)` by `pull q U`
  gives a presentation of `(V, L)` by `U`, by induction on the height through
  `unfold_pull` and `GMap.lift`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Shapes of coarse bundles -/

namespace Bundle.Shape

variable {B : Type u} [PartialOrder B] {E E' : Type u} [PartialOrder E] [PartialOrder E']
  {p : Bundle B E} {p' : Bundle B E'} {M : Level} {G : Graph} {pt : Fin G.n ≃ B}
  {Z : ZBundle G M} {hZ : Z.Typed} (S : p.Shape (Z.toO hZ) pt) (r : Z.Coarsening hZ)
  (c : Bundle.Hom p p') (hc : c.IsCoarsening)
  (hr : ∀ b j, ret (r.fib b).map j = true ↔ (S.sg b j).1 ∈ c.retFam (pt b))

/-- The fine coordinates followed by the diagram coarsening, an FCT coarsening. -/
noncomputable abbrev cHom (b : Fin G.n) :
    OneTrussStr.Hom (p.fibre (pt b)) (str (2 * (r.fib b).m + 1) 1) :=
  (S.ps b).toHom.comp (dHom (r.fib b).isCoarsening)

include hr in
lemma ret_cHom (b : Fin G.n) : (c.fib (pt b)).ret = (S.cHom r b).ret := by
  ext a
  rw [OneTrussStr.Hom.mem_ret_iso_comp]
  by_cases ha : (p.fibre (pt b)).dim a = 0
  · obtain ⟨j, hj⟩ := (S.sg b).surjective ⟨a, ha⟩
    have e : a = (S.sg b j).1 := by rw [hj]
    have e' : (S.ps b).toOrderIso a = Open.sing j := by
      rw [e, Bundle.Shape.sg_apply, Bundle.Shape.elt, OrderIso.apply_symm_apply]
    rw [e', sing_mem_ret_dHom_iff, hr, ← e]
    rfl
  · exact iff_of_false (fun h => ha h.1) (fun h => ha (by
      rw [← (S.ps b).dim_eq]; exact h.1))

/-- The coordinates of the coarse fibres. -/
noncomputable def cps (b : Fin G.n) : (p'.fibre (pt b)).Iso (str (2 * (r.fib b).m + 1) 1) :=
  OneTrussStr.Hom.isoOfRetEq (hc (pt b))
    ((OneTrussStr.Iso.isCoarsening_toHom _).comp (isCoarsening_dHom (r.fib b).isCoarsening))
    (S.ret_cHom r c hr b)

include hr in
lemma cps_symm (b : Fin G.n) (u : Open (Z.fib b).len) (u' : Open (r.fib b).m)
    (h : (dHom (r.fib b).isCoarsening).toFun u = u') :
    (S.cps r c hc hr b).toOrderIso.symm u' = (c.fib (pt b)).toFun (S.elt b u) := by
  rw [OrderIso.symm_apply_eq]
  refine Eq.trans ?_ (OneTrussStr.Hom.isoOfRetEq_apply (hc (pt b))
    ((OneTrussStr.Iso.isCoarsening_toHom _).comp (isCoarsening_dHom (r.fib b).isCoarsening))
    (S.ret_cHom r c hr b) (S.elt b u)).symm
  subst h
  show _ = (dHom (r.fib b).isCoarsening).toFun ((S.ps b).toOrderIso ((S.ps b).toOrderIso.symm u))
  rw [OrderIso.apply_symm_apply]

/-- **The shape of the coarse bundle.** -/
noncomputable def coarse : p'.Shape ((nfOf r).toO (typed_nfOf r)) pt where
  ps := S.cps r c hc hr
  arr_le := S.arr_le
  sing_le a j' := by
    obtain ⟨j, hj, rfl⟩ : ∃ j hj, rIdx _ j hj = j' :=
      ⟨_, r.ret_back _ j', r.rIdx_back _ j'⟩
    have h1 := S.cps_symm r c hc hr (G.src a) (Open.sing j) _ (dHom_sing _ j hj)
    have h2 := S.cps_symm r c hc hr (G.tgt a) (Open.sing ((Z.toO hZ).sing a j)) _
      ((dHom_sing _ _ (r.closed a j hj)).trans
        (congrArg Open.sing (r.coarseSing_rIdx a j hj).symm))
    exact (congrArg Subtype.val h1).trans_le (le_of_le_of_eq (c.toFun.monotone (S.sing_le a j))
      (congrArg Subtype.val h2).symm)
  gen := S.gen

lemma coarse_elt (b : Fin G.n) (u : Open (Z.fib b).len) (u' : Open (r.fib b).m)
    (h : (dHom (r.fib b).isCoarsening).toFun u = u') :
    ((S.coarse r c hc hr).elt b u').1 = c.toFun (S.elt b u).1 :=
  congrArg Subtype.val (S.cps_symm r c hc hr b u u' h)

end Bundle.Shape

/-! ### Descent data -/

namespace Bundle

variable {E E' : Type u} [PartialOrder E] [PartialOrder E'] {G G' : Graph}

/-- **Descent data** for a map of graphs `q` over a monotone map `g` of the presented posets:
`q` lies over `g`, is surjective on vertices and hits every arrow as a one-arrow path, and the
arrows of the target graph generate the order of `E'`. -/
structure DescData (q : GMap G G') (g : E →o E') (pt : Fin G.n ≃ E) (pt' : Fin G'.n ≃ E') :
    Prop where
  v : ∀ x, pt' (q.v x) = g (pt x)
  surj : Function.Surjective q.v
  arr : ∀ a', ∃ a, q.path a = [a']
  gen : ∀ b b', pt' b ≤ pt' b' →
    Relation.ReflTransGen (fun c c' => ∃ a, G'.src a = c ∧ G'.tgt a = c') b b'

end Bundle

/-- A one-arrow path. -/
lemma isPath_singleton {G : Graph} {x y : Fin G.n} {a : Fin G.na} (h : IsPath G x [a] y) :
    G.src a = x ∧ G.tgt a = y := h

/-- Over a lawful level the pullback along a one-arrow path is the map over the arrow. -/
lemma pull_map_of_path {M : Level} (hL : Relative.Lawful M) {G G' : Graph} (q : GMap G G')
    {U : ZBundle G' M} (hU : U.OK) {a : Fin G.na} {a' : Fin G'.na} (ha : q.path a = [a']) :
    (pull q U).map a = U.map a' := by
  show U.pathMap (q.v (G.src a)) (q.path a) = U.map a'
  rw [ha]
  exact pathMap_singleton hL hU a'

/-- Equal maps have equal singular maps in `toO`. -/
lemma toO_sing_val_of_map_eq {M : Level} {G₁ G₂ : Graph} {Z₁ : ZBundle G₁ M} {Z₂ : ZBundle G₂ M}
    (h₁ : Z₁.Typed) (h₂ : Z₂.Typed) {a₁ : Fin G₁.na} {a₂ : Fin G₂.na} (hm : Z₁.map a₁ = Z₂.map a₂)
    (j₁ : Fin ((Z₁.toO h₁).len (G₁.src a₁))) (j₂ : Fin ((Z₂.toO h₂).len (G₂.src a₂)))
    (hj : j₁.val = j₂.val) : ((Z₁.toO h₁).sing a₁ j₁).val = ((Z₂.toO h₂).sing a₂ j₂).val := by
  simp only [ZBundle.toO, Fin.val_cast]
  exact sing_val_of_eq hm _ _ (by simp only [Fin.val_cast]; exact hj)

lemma Bundle.Shape.elt_val_congr {B E : Type u} [PartialOrder B] [PartialOrder E] {p : Bundle B E}
    {O : OBundle} {pt : Fin O.n ≃ B} (S : p.Shape O pt) {b₁ b₂ : Fin O.n} (h : b₁ = b₂)
    (k₁ : Open (O.len b₁)) (k₂ : Open (O.len b₂)) (hk : k₁.idx.val = k₂.idx.val) :
    (S.elt b₁ k₁).1 = (S.elt b₂ k₂).1 := by
  subst h
  rw [Coord.ext (Fin.ext hk)]

/-! ### Descent of shapes -/

lemma Bundle.fibreTrussIsoOfEq_symm_apply {B E : Type u} [PartialOrder B] [PartialOrder E]
    (p : Bundle B E) {u v : B} (h : u = v) (e : {e : E // p.proj e = v}) :
    ((p.fibreTrussIsoOfEq h).toOrderIso.symm e).1 = e.1 := by
  subst h
  rfl

namespace Bundle.Shape

variable {E E' X : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder X] {p : Bundle E' X}
  {g : E →o E'} {M : Level} {G G' : Graph} {q : GMap G G'} {pt : Fin G.n ≃ E}
  {pt' : Fin G'.n ≃ E'} {U : ZBundle G' M} (hL : Relative.Lawful M) (hU : U.OK)
  (hd : DescData q g pt pt') (S : (p.pullback g).Shape ((pull q U).toO (pull_typed q hU.typed)) pt)

/-- The coordinates of the fibre over the image of a vertex. -/
noncomputable def isoAt (x : Fin G.n) :
    (p.fibre (pt' (q.v x))).Iso (str (2 * (U.toO hU.typed).len (q.v x) + 1) 1) :=
  (p.fibreTrussIsoOfEq (hd.v x)).trans ((p.pullFibreTrussIso g (pt x)).symm.trans (S.ps x))

lemma isoAt_symm (x : Fin G.n) (u : Open ((U.toO hU.typed).len (q.v x))) :
    ((S.isoAt hU hd x).toOrderIso.symm u).1 = (S.elt x u).1.1.2 :=
  Bundle.fibreTrussIsoOfEq_symm_apply p (hd.v x) _

include hd S in
lemma nonempty_iso (b' : Fin G'.n) :
    Nonempty ((p.fibre (pt' b')).Iso (str (2 * (U.toO hU.typed).len b' + 1) 1)) := by
  obtain ⟨x, rfl⟩ := hd.surj b'
  exact ⟨S.isoAt hU hd x⟩

include hL hd in
/-- **The descended shape**: the shape of `p` over `U.toO`, with the coordinates of the
pullback bundle over any vertex of the fine graph. -/
noncomputable def descend : p.Shape (U.toO hU.typed) pt' where
  ps b' := (S.nonempty_iso hU hd b').some
  arr_le a' := by
    obtain ⟨a, ha⟩ := hd.arr a'
    have hp := q.isPath a
    rw [ha] at hp
    obtain ⟨hs, ht⟩ := isPath_singleton hp
    show pt' (G'.src a') ≤ pt' (G'.tgt a')
    rw [hs, ht, hd.v, hd.v]
    exact g.monotone (S.arr_le a)
  sing_le a' j := by
    obtain ⟨a, ha⟩ := hd.arr a'
    have hp := q.isPath a
    rw [ha] at hp
    obtain ⟨hs, ht⟩ := isPath_singleton hp
    have hm := pull_map_of_path hL q hU ha
    have key : ∀ (b : Fin G'.n) (x : Fin G.n) (_ : b = q.v x) (k : Open ((U.toO hU.typed).len b))
        (k' : Open ((U.toO hU.typed).len (q.v x))), k.idx.val = k'.idx.val →
        (((S.nonempty_iso hU hd b).some).toOrderIso.symm k).1 = (S.elt x k').1.1.2 := by
      rintro _ x rfl k k' hk
      rw [show (S.nonempty_iso hU hd (q.v x)).some = S.isoAt hU hd x from Subsingleton.elim _ _,
        S.isoAt_symm hU hd x k, Coord.ext (Fin.ext hk)]
    refine le_of_eq_of_le (key _ _ hs (Open.sing j)
      (Open.sing (Fin.cast (congrArg (U.toO hU.typed).len hs) j)) rfl)
      (le_of_le_of_eq (S.sing_le a (Fin.cast (congrArg (U.toO hU.typed).len hs) j)).2
        (key _ _ ht _ _ ?_).symm)
    have := sing_val_of_eq hm (Fin.cast (congrArg Zigzag.len ((pull_typed q hU.typed).dom a)).symm
      (Fin.cast (congrArg (U.toO hU.typed).len hs) j))
      (Fin.cast (congrArg Zigzag.len (hU.typed.dom a')).symm j) rfl
    simp only [ZBundle.toO, Fin.val_cast, Open.sing_val] at this ⊢
    omega
  gen := hd.gen

include hL hd in
lemma descend_elt (x : Fin G.n) (k : Open ((U.toO hU.typed).len (q.v x))) :
    ((S.descend hL hU hd).elt (q.v x) k).1 = (S.elt x k).1.1.2 := by
  show (((S.nonempty_iso hU hd (q.v x)).some).toOrderIso.symm k).1 = _
  rw [show (S.nonempty_iso hU hd (q.v x)).some = S.isoAt hU hd x from Subsingleton.elim _ _]
  exact S.isoAt_symm hU hd x k

include hL hd in
lemma descend_elt' {b : Fin G'.n} {x : Fin G.n} (h : b = q.v x) (k : Open ((U.toO hU.typed).len b))
    (k' : Open ((U.toO hU.typed).len (q.v x))) (hk : k.idx.val = k'.idx.val) :
    ((S.descend hL hU hd).elt b k).1 = (S.elt x k').1.1.2 :=
  ((S.descend hL hU hd).elt_val_congr h k k' hk).trans (S.descend_elt hL hU hd x k')

end Bundle.Shape

/-! ### Descent of dense presentations -/

namespace Bundle.DensePres

variable {E E' X : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder X] {p : Bundle E' X}
  {g : E →o E'} {C : Type} [Category.{0} C] {L : X ⥤ C} {G G' : Graph} {q : GMap G G'}
  {pt : Fin G.n ≃ E} {pt' : Fin G'.n ≃ E'} {U : ZBundle G' (catLevel C)} (hU : U.OK)
  (hd : DescData q g pt pt')

/-- **Descent of dense presentations** along a pullback. -/
noncomputable def descend
    (D : (p.pullback g).DensePres ((p.pullSnd g).monotone.functor ⋙ L) pt (pull q U)
      (pull_typed q hU.typed)) : p.DensePres L pt' U hU.typed where
  S := D.S.descend (catLevel_lawful C) hU hd
  obj b' k := by
    obtain ⟨x, rfl⟩ := hd.surj b'
    exact (D.obj x k).trans (congrArg L.obj (D.S.descend_elt _ hU hd x ⟨k⟩).symm)
  fwd b' j := by
    obtain ⟨x, rfl⟩ := hd.surj b'
    exact (D.fwd x j).trans ((lmor_comp (F := p.pullSnd g) rfl _).symm.trans
      (lmor_congr L _ _ (D.S.descend_elt _ hU hd x _).symm (D.S.descend_elt _ hU hd x _).symm))
  bwd b' j := by
    obtain ⟨x, rfl⟩ := hd.surj b'
    exact (D.bwd x j).trans ((lmor_comp (F := p.pullSnd g) rfl _).symm.trans
      (lmor_congr L _ _ (D.S.descend_elt _ hU hd x _).symm (D.S.descend_elt _ hU hd x _).symm))
  singC a' j := by
    obtain ⟨a, ha⟩ := hd.arr a'
    have hp := q.isPath a
    rw [ha] at hp
    obtain ⟨hs, ht⟩ := isPath_singleton hp
    have hm := pull_map_of_path (catLevel_lawful C) q hU ha
    have hsv := toO_sing_val_of_map_eq (pull_typed q hU.typed) hU.typed hm
      (Fin.cast (congrArg (U.toO hU.typed).len hs) j) j rfl
    have h1 := D.singC a (Fin.cast (congrArg (U.toO hU.typed).len hs) j)
    rw [singC_of_eq hm] at h1
    refine (congrArg (U.map a').singC (Fin.ext rfl)).trans (h1.trans
      ((lmor_comp (F := p.pullSnd g) rfl _).symm.trans (lmor_congr L _ _ ?_ ?_)))
    · exact (D.S.descend_elt' _ hU hd hs _ _ rfl).symm
    · exact (D.S.descend_elt' _ hU hd ht _ _ (by simp only [Open.sing_val, ZBundle.toO, Fin.val_cast] at hsv ⊢; omega)).symm
  regC a' i := by
    obtain ⟨a, ha⟩ := hd.arr a'
    have hp := q.isPath a
    rw [ha] at hp
    obtain ⟨hs, ht⟩ := isPath_singleton hp
    have hm := pull_map_of_path (catLevel_lawful C) q hU ha
    have h1 := D.regC a (Fin.cast (congrArg (fun b => (U.toO hU.typed).len b + 1) ht) i)
    rw [regC_of_eq hm] at h1
    refine (congrArg (U.map a').regC (Fin.ext rfl)).trans (h1.trans
      ((lmor_comp (F := p.pullSnd g) rfl _).symm.trans (lmor_congr L _ _ ?_ ?_)))
    · refine (D.S.descend_elt' _ hU hd hs _ _ ?_).symm
      have := regDual_val_congr ((U.toO hU.typed).sing a')
        (((pull q U).toO (pull_typed q hU.typed)).sing a) (congrArg (U.toO hU.typed).len hs)
        (fun j => (toO_sing_val_of_map_eq (pull_typed q hU.typed) hU.typed hm _ j rfl).symm) i
        (Fin.cast (congrArg (fun b => (U.toO hU.typed).len b + 1) ht) i) rfl
      simp only [Open.reg_val, ZBundle.toO] at this ⊢
      omega
    · exact (D.S.descend_elt' _ hU hd ht _ _ rfl).symm

end Bundle.DensePres

/-! ### Descent along the lift to total graphs -/

lemma scPath_of_eq (O : OBundle) {x y : Fin O.n} {a' : Fin O.na} (P : List (Fin O.na))
    (h : IsPath O.graph x P y) (j : Fin (O.len x)) (j' : Fin (O.len (O.src a'))) (hP : P = [a'])
    (hj : j.val = j'.val) : O.scPath P h j = [O.enc (.sc a' j')] := by
  subst hP
  exact congrArg (fun k => [O.enc (.sc a' k)]) (Fin.ext hj)

lemma rcPath_of_eq (O : OBundle) {x y : Fin O.n} {a' : Fin O.na} (P : List (Fin O.na))
    (h : IsPath O.graph x P y) (i : Fin (O.len y + 1)) (i' : Fin (O.len (O.tgt a') + 1))
    (hP : P = [a']) (hi : i.val = i'.val) : O.rcPath P h i = [O.enc (.rc a' i')] := by
  subst hP
  exact congrArg (fun k => [O.enc (.rc a' k)]) (Fin.ext hi)

namespace Bundle.Shape

variable {E E' X : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder X] {p : Bundle E' X}
  {g : E →o E'} {M : Level} {G G' : Graph} {q : GMap G G'} {pt : Fin G.n ≃ E}
  {pt' : Fin G'.n ≃ E'} {U : ZBundle G' (Level.zz M)} (hL : Relative.Lawful M) (hU : U.OK)
  (hd : DescData q g pt pt') (S : (p.pullback g).Shape ((pull q U).toO (pull_typed q hU.typed)) pt)

/-- **Descent data on total graphs**: the lift of `q` to the total graphs lies over the second
projection of the pullback bundle. -/
theorem descData_lift :
    DescData (q.lift U hU) (p.pullSnd g) S.totEquiv (S.descend hL.zz hU hd).totEquiv where
  v w := by
    rw [← OBundle.vtx_vdec _ w]
    generalize (pullO q U hU).vdec w = r
    obtain ⟨x, k⟩ := r
    rw [lift_v_vtx]
    exact ((S.descend hL.zz hU hd).tot_vtx (q.v x) k).trans
      ((S.descend_elt hL.zz hU hd x ⟨k⟩).trans (congrArg (p.pullSnd g) (S.tot_vtx x k).symm))
  surj w' := by
    rw [← OBundle.vtx_vdec _ w']
    generalize (U.toO hU.typed).vdec w' = r
    obtain ⟨b', k⟩ := r
    obtain ⟨x, rfl⟩ := hd.surj b'
    exact ⟨(pullO q U hU).vtx x k, lift_v_vtx q U hU x k⟩
  arr e' := by
    rw [← OBundle.enc_dec _ e']
    generalize (U.toO hU.typed).dec e' = t
    cases t with
    | fwd b' j =>
      obtain ⟨x, rfl⟩ := hd.surj b'
      exact ⟨(pullO q U hU).enc (.fwd x j), lift_path_enc q U hU _⟩
    | bwd b' j =>
      obtain ⟨x, rfl⟩ := hd.surj b'
      exact ⟨(pullO q U hU).enc (.bwd x j), lift_path_enc q U hU _⟩
    | sc a' j =>
      obtain ⟨a, ha⟩ := hd.arr a'
      have hp := q.isPath a
      rw [ha] at hp
      obtain ⟨hs, -⟩ := isPath_singleton hp
      refine ⟨(pullO q U hU).enc (.sc a (Fin.cast (congrArg (U.toO hU.typed).len hs) j)), ?_⟩
      rw [lift_path_enc]
      exact scPath_of_eq (U.toO hU.typed) _ _ _ _ ha rfl
    | rc a' i =>
      obtain ⟨a, ha⟩ := hd.arr a'
      have hp := q.isPath a
      rw [ha] at hp
      obtain ⟨-, ht⟩ := isPath_singleton hp
      refine ⟨(pullO q U hU).enc
        (.rc a (Fin.cast (congrArg (fun b => (U.toO hU.typed).len b + 1) ht) i)), ?_⟩
      rw [lift_path_enc]
      exact rcPath_of_eq (U.toO hU.typed) _ _ _ _ ha rfl
  gen v w h := ((S.descend hL.zz hU hd).tot_le_iff v w).1 h

end Bundle.Shape

/-! ### Descent of tower presentations -/

variable {C : Type} [Category.{0} C]

lemma TPres.nonempty_of_eq {n : ℕ} {B : PartOrd.{u}} {A A' : LSTower B (n + 1) C} (h : A = A')
    {G : Graph} {pt : Fin G.n ≃ B} {Z Z' : ZBundle G ((catLevel C).iter n)} (e : Z = Z')
    {hZ : Z.OK} {hZ' : Z'.OK} :
    Nonempty (TPres n A.tower A.label pt Z hZ) → Nonempty (TPres n A'.tower A'.label pt Z' hZ') := by
  subst h e
  exact id

lemma TPres.nonempty_of_eqZ {n : ℕ} {B F : PartOrd.{u}} {T : STower B (n + 1) F} {L : F ⥤ C}
    {G : Graph} {pt : Fin G.n ≃ B} {Z Z' : ZBundle G ((catLevel C).iter n)} (e : Z = Z')
    {hZ : Z.OK} {hZ' : Z'.OK} :
    Nonempty (TPres n T L pt Z hZ) → Nonempty (TPres n T L pt Z' hZ') := by
  subst e
  exact id

lemma TPres.nonempty_cons_iff (n : ℕ) {B E F : PartOrd.{u}} (p : Bundle B E)
    (T : STower E (n + 1) F) (L : F ⥤ C) {G : Graph} (pt : Fin G.n ≃ B)
    (Z : ZBundle G ((catLevel C).iter (n + 1))) (hZ : Z.OK) :
    Nonempty (TPres (n + 1) (STower.cons p T) L pt Z hZ) ↔
      ∃ S : p.Shape (Z.toO hZ.typed) pt,
        Nonempty (TPres n T L S.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ)) := by
  have key : ∀ (D : Σ E' : PartOrd.{u}, Bundle B E' × STower E' (n + 1) F), D = ⟨E, p, T⟩ →
      (Nonempty (Σ S : D.2.1.Shape (Z.toO hZ.typed) pt,
        TPres n D.2.2 L S.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ)) ↔
      ∃ S : p.Shape (Z.toO hZ.typed) pt,
        Nonempty (TPres n T L S.totEquiv (Z.unfold hZ.typed) (unfold_ok hZ))) := by
    rintro _ rfl
    exact ⟨fun ⟨S, P⟩ => ⟨S, ⟨P⟩⟩, fun ⟨S, ⟨P⟩⟩ => ⟨⟨S, P⟩⟩⟩
  exact key _ (STower.uncons_cons p T)

/-- **Descent of tower presentations**: a presentation of the pullback `(V.pull g, L)` by
`pull q U` gives a presentation of `(V, L)` by `U`. -/
theorem TPres.descend : ∀ (n : ℕ) {E E' F : PartOrd.{u}} (V : STower E' (n + 1) F) (L : F ⥤ C)
    (g : E →o E') {G G' : Graph} (q : GMap G G') (pt : Fin G.n ≃ E) (pt' : Fin G'.n ≃ E')
    (U : ZBundle G' ((catLevel C).iter n)) (hU : U.OK), Bundle.DescData q g pt pt' →
    Nonempty (TPres n (V.pull g) ((STower.pullMap V g).monotone.functor ⋙ L) pt (pull q U)
      (pull_ok ((catLevel_lawful C).iter n) q hU)) → Nonempty (TPres n V L pt' U hU)
  | 0, _, _, _, V, L, g, _, _, q, pt, pt', U, hU, hd, ⟨P⟩ => by
    cases V with | snoc V₀ p =>
    cases V₀
    exact ⟨Bundle.DensePres.descend hU hd P⟩
  | n + 1, _, _, _, V, L, g, _, _, q, pt, pt', U, hU, hd, hP => by
    obtain ⟨E₁, p, W, rfl⟩ : ∃ E₁ p W, V = STower.cons (E := E₁) p W :=
      ⟨_, _, _, (STower.cons_uncons V).symm⟩
    have hL := (catLevel_lawful C).iter n
    have hP' := TPres.nonempty_of_eq (LSTower.pull_cons_eq p g W L) rfl
      (hZ' := pull_ok hL.zz q hU) hP
    obtain ⟨S, hW⟩ := (TPres.nonempty_cons_iff _ _ _ _ _ _ _).1 hP'
    refine (TPres.nonempty_cons_iff _ _ _ _ _ _ _).2 ⟨S.descend hL.zz hU hd, ?_⟩
    have hW' := TPres.nonempty_of_eqZ (unfold_pull q U hU hL) (hZ' := pull_ok hL _ (unfold_ok hU)) hW
    exact TPres.descend n W L (p.pullSnd g) (q.lift U hU) S.totEquiv
      (S.descend hL.zz hU hd).totEquiv (U.unfold hU.typed) (unfold_ok hU)
      (S.descData_lift hL hU hd) hW'

end FCT.Truss
