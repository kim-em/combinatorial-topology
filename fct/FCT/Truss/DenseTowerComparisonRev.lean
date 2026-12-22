module

public import FCT.Truss.DenseTowerComparisonNormal

/-!
# The reverse translation: a dense tower determines its tower (B4; `wt/briefs/N-fct-tower.md`)

`FCT.Truss.DenseTowerComparisonCanon` attaches to every fibrewise-open labelled tower `A` over a
finite poset its dense tower `A.denseZ hA`.  This file proves the converse uniqueness: towers with
the same dense tower are isomorphic, by an isomorphism of labelled towers (a labelled coarsening
with an inverse coarsening).  With the forward direction this classifies fibrewise-open labelled
towers over a finite poset, up to isomorphism, by their dense towers.  As a consequence a tower is
normal iff its dense tower is a fixed point of diagram's normal form `NF`.

The proof compares presentations.  If two bundles have shapes over one diagram bundle `O`, along
vertex bijections `pt` and `pt'` related by a monotone base map `m`, then sending the element at
each vertex of the total graph to the element at the same vertex is a map over `m`
(`Bundle.Shape.homOver`).  It is monotone because the total graph generates both total orders
(`Bundle.Shape.tot_le_iff`), and it is fibrewise the composite of the coordinate isomorphisms, so
a coarsening.  At height one the labels agree on the arrows of the total graph, since both are
read off the same dense bundle, and so everywhere (`Bundle.DensePres.label_transfer`).  At
height `n + 2` the upper towers are presented by the same unfolding along the two vertex
bijections of the total graph, which the total map relates, and the recursion closes in cons form
(`STower.IsCoarseningOver.cons`).

## Main declarations

* `Bundle.Shape.transfer`, `homOver`, `isCoarsening_homOver`.
* `Bundle.DensePres.label_transfer`.
* **`TPres.exists_coarseningOver`**: two towers presented by one dense tower along vertex
  bijections related by `m` have a labelled coarsening over `m`.
* **`LSTower.nonempty_coarsening_of_tPres`**, `LSTower.exists_isIso_of_tPres`.
* **`LSTower.exists_isIso_of_denseZ_eq`**: towers with the same dense tower are isomorphic.
* **`LSTower.exists_isIso_iff_denseZ_eq`**: and conversely, for bases in `PartOrd.{0}`.
* **`LSTower.isNormal_iff_NF_denseZ`**: a tower is normal iff its dense tower is a fixed point of
  `NF`, the converse of `LSTower.IsNormal.NF_denseZ`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.ZBundle
  Coord

universe u

/-! ### Maps between bundles with shapes over one diagram bundle -/

namespace Bundle.Shape

variable {B B' E E' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]
  [PartialOrder E'] {p : Bundle B E} {p' : Bundle B' E'} {O : OBundle} {pt : Fin O.n ≃ B}
  {pt' : Fin O.n ≃ B'} (S : p.Shape O pt) (S' : p'.Shape O pt')

/-- The total map between two bundles with shapes over one diagram bundle: the element at a
vertex of the total graph goes to the element at the same vertex. -/
def transfer : E →o E' where
  toFun e := S'.tot (S.coord e)
  monotone' e e' h := by
    rw [← S.totEquiv.apply_symm_apply e, ← S.totEquiv.apply_symm_apply e'] at h
    exact (S'.tot_le_iff _ _).2 ((S.tot_le_iff _ _).1 h)

lemma transfer_tot (v : Fin O.nV) : S.transfer S' (S.tot v) = S'.tot v :=
  congrArg S'.tot (S.totEquiv.symm_apply_apply v)

lemma transfer_totEquiv (v : Fin O.nV) : S.transfer S' (S.totEquiv v) = S'.totEquiv v :=
  S.transfer_tot S' v

lemma transfer_elt (b : Fin O.n) (c : Open (O.len b)) :
    S.transfer S' (S.elt b c).1 = (S'.elt b c).1 := by
  have h := S.transfer_tot S' (O.vtx b c.idx)
  rw [tot_vtx, tot_vtx] at h
  exact h

lemma transfer_fib (b : Fin O.n) (s : {e : E // p.proj e = pt b}) :
    S.transfer S' s.1 = (S'.elt b ((S.ps b).toOrderIso s)).1 := by
  have e : s = S.elt b ((S.ps b).toOrderIso s) := ((S.ps b).toOrderIso.symm_apply_apply s).symm
  exact (congrArg (fun x : {e : E // p.proj e = pt b} => S.transfer S' x.1) e).trans
    (S.transfer_elt S' b _)

variable (m : B →o B') (hm : ∀ b, m (pt b) = pt' b)

/-- The fibre isomorphism of `transfer`: the composite of the coordinate isomorphisms. -/
def fibIso (b : Fin O.n) : (p.fibre (pt b)).Iso (p'.fibre (m (pt b))) :=
  (S.ps b).trans ((S'.ps b).symm.trans (p'.fibreTrussIsoOfEq (hm b).symm))

lemma fibIso_val (b : Fin O.n) (s : {e : E // p.proj e = pt b}) :
    ((S.fibIso S' m hm b).toOrderIso s).1 = S.transfer S' s.1 := by
  rw [transfer_fib]
  exact p'.fibreTrussIsoOfEq_apply _ _

/-- **Bundles with shapes over one diagram bundle**, along vertex bijections related by `m`:
`transfer` is a map over `m`. -/
def homOver : HomOver p p' m where
  toFun := S.transfer S'
  proj_toFun e := by
    have h1 := S'.proj_tot (S.coord e)
    have h2 := S.proj_tot (S.coord e)
    rw [show S.tot (S.coord e) = e from S.totEquiv.apply_symm_apply e] at h2
    exact h1.trans ((hm _).symm.trans (congrArg m h2.symm))
  frame_mono x s t h := by
    obtain ⟨b, rfl⟩ := pt.surjective x
    have key : ∀ u v u' v' : {e : E' // p'.proj e = m (pt b)}, u = u' → v = v' →
        (p'.fibre (m (pt b))).FLE u' v' → (p'.fibre (m (pt b))).FLE u v := by
      rintro _ _ _ _ rfl rfl h
      exact h
    exact key _ _ _ _ (Subtype.ext (S.fibIso_val S' m hm b s).symm)
      (Subtype.ext (S.fibIso_val S' m hm b t).symm) (((S.fibIso S' m hm b).frame_iff s t).2 h)

@[simp] lemma homOver_toFun : (S.homOver S' m hm).toFun = S.transfer S' := rfl

/-- `homOver` is fibrewise an isomorphism, so a coarsening. -/
lemma isCoarsening_homOver : (S.homOver S' m hm).IsCoarsening := by
  intro x
  obtain ⟨b, rfl⟩ := pt.surjective x
  have hf : ∀ s, ((S.homOver S' m hm).fib (pt b)).toFun s = (S.fibIso S' m hm b).toOrderIso s :=
    fun s => Subtype.ext (S.fibIso_val S' m hm b s).symm
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · rw [hf]
    exact ((S.fibIso S' m hm b).dim_eq s).trans hs
  · obtain ⟨s, rfl⟩ := (S.fibIso S' m hm b).toOrderIso.surjective t
    exact ⟨s, hf s⟩

end Bundle.Shape

/-! ### Labels at height one -/

lemma catLevel_mor_eq {C : Type} [Category.{0} C] {a a' b b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : (⟨a, b, f⟩ : (catLevel C).Mor) = ⟨a', b', f'⟩) (ea : a = a') (eb : b = b') :
    f = eqToHom ea ≫ f' ≫ eqToHom eb.symm := by
  subst ea eb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact catLevel_mor_inj h

namespace Bundle.DensePres

variable {B B' E E' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]
  [PartialOrder E'] {C : Type} [Category.{0} C] {p : Bundle B E} {p' : Bundle B' E'}
  {L : E ⥤ C} {L' : E' ⥤ C} {G : Graph} {pt : Fin G.n ≃ B} {pt' : Fin G.n ≃ B'}
  {Z : ZBundle G (catLevel C)} {hZ : Z.Typed}

/-- **Labels read off one dense bundle agree**: for dense presentations of `(p, L)` and
`(p', L')` by the same dense bundle, `transfer` carries `L'` to `L`. -/
theorem label_transfer (D : p.DensePres L pt Z hZ) (D' : p'.DensePres L' pt' Z hZ) :
    (D.S.transfer D'.S).monotone.functor ⋙ L' = L := by
  set g := D.S.transfer D'.S
  have hobj : ∀ e, L'.obj (g e) = L.obj e := by
    intro e
    obtain ⟨v, rfl⟩ := D.S.totEquiv.surjective e
    change L'.obj (g (D.S.tot v)) = L.obj (D.S.tot v)
    rw [D.S.transfer_tot D'.S, ← (Z.toO hZ).vtx_vdec v]
    generalize (Z.toO hZ).vdec v = r
    obtain ⟨b, k⟩ := r
    rw [Shape.tot_vtx, Shape.tot_vtx]
    exact (D'.obj b k).symm.trans (D.obj b k)
  have gen : ∀ v w, totRel (Z.toO hZ) v w → ∀ h : D.S.tot v ≤ D.S.tot w,
      lmor L' (g.monotone h) = lmor L h := by
    rintro _ _ ⟨e, rfl, rfl⟩
    rw [← (Z.toO hZ).enc_dec e]
    generalize (Z.toO hZ).dec e = t
    rw [OBundle.total_src, OBundle.total_tgt]
    cases t with
    | fwd b j =>
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Shape.tot_vtx]
      intro h
      exact (lmor_congr L' _ (D'.S.fwd_le b j) (D.S.transfer_elt D'.S b _)
        (D.S.transfer_elt D'.S b _)).trans ((D'.fwd b j).symm.trans (D.fwd b j))
    | bwd b j =>
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Shape.tot_vtx]
      intro h
      exact (lmor_congr L' _ (D'.S.bwd_le b j) (D.S.transfer_elt D'.S b _)
        (D.S.transfer_elt D'.S b _)).trans ((D'.bwd b j).symm.trans (D.bwd b j))
    | sc a j =>
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Shape.tot_vtx]
      intro h
      exact (lmor_congr L' _ (D'.S.sing_le a j) (D.S.transfer_elt D'.S _ _)
        (D.S.transfer_elt D'.S _ _)).trans ((D'.singC a j).symm.trans (D.singC a j))
    | rc a i =>
      simp only [OBundle.TArr.src, OBundle.TArr.tgt, Shape.tot_vtx]
      intro h
      exact (lmor_congr L' _ (D'.S.rc_le a i) (D.S.transfer_elt D'.S _ _)
        (D.S.transfer_elt D'.S _ _)).trans ((D'.regC a i).symm.trans (D.regC a i))
  have hQ : ∀ v w, Relation.ReflTransGen (totRel (Z.toO hZ)) v w →
      ∀ h : D.S.tot v ≤ D.S.tot w, lmor L' (g.monotone h) = lmor L h := by
    intro v w hp
    induction hp with
    | refl =>
      intro h
      rw [lmor_refl, lmor_refl, hobj]
    | tail hp hs ih =>
      intro h
      have h1 := (D.S.tot_le_iff _ _).2 hp
      have h2 := D.S.tot_le_of_tRel hs
      calc lmor L' (g.monotone h)
          = (catLevel C).comp (lmor L' (g.monotone h1)) (lmor L' (g.monotone h2)) :=
            (lmor_trans L' _ _).symm
        _ = (catLevel C).comp (lmor L h1) (lmor L h2) :=
            congrArg₂ (catLevel C).comp (ih h1) (gen _ _ hs h2)
        _ = lmor L h := lmor_trans L _ _
  refine CategoryTheory.Functor.ext hobj fun x y f => ?_
  obtain ⟨v, rfl⟩ := D.S.totEquiv.surjective x
  obtain ⟨w, rfl⟩ := D.S.totEquiv.surjective y
  have hle : D.S.tot v ≤ D.S.tot w := leOfHom f
  rw [show f = homOfLE hle from Subsingleton.elim _ _]
  exact catLevel_mor_eq (hQ v w ((D.S.tot_le_iff v w).1 hle) hle) (hobj _) (hobj _)

end Bundle.DensePres

/-! ### Towers presented by one dense tower -/

/-- **Coarsenings of cons towers over a base map** from a coarsening of the first bundles over the
base map and a coarsening of the upper towers over its total map. -/
theorem STower.IsCoarseningOver.cons {B B' E E' : PartOrd.{u}} {m : B →o B'} {p : Bundle B E}
    {p' : Bundle B' E'} {c : Bundle.HomOver p p' m} (hc : c.IsCoarsening) :
    ∀ {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'},
      T.IsCoarseningOver T' c.toFun f → (STower.cons p T).IsCoarseningOver (STower.cons p' T') m f
  | 0, _, _, .base, .base, _, h => ⟨m, rfl, c, h.symm, hc⟩
  | _ + 1, _, _, .snoc _ _, .snoc _ _, _, h => by
    obtain ⟨a, ha, d, hd, hd'⟩ := h
    exact ⟨a, IsCoarseningOver.cons hc ha, d, hd, hd'⟩

variable {C : Type} [Category.{0} C]

/-- **Towers presented by one dense tower are related by a labelled coarsening**: if `Z` presents
`(T, L)` along `pt` and `(T', L')` along `pt'`, and `m` relates the vertex bijections, there is a
coarsening of `T` to `T'` over `m` carrying `L'` to `L`. -/
theorem TPres.exists_coarseningOver : ∀ (n : ℕ) {B B' F F' : PartOrd.{u}}
    (T : STower B (n + 1) F) (T' : STower B' (n + 1) F') (L : F ⥤ C) (L' : F' ⥤ C) {G : Graph}
    (pt : Fin G.n ≃ B) (pt' : Fin G.n ≃ B') (m : B →o B') (_ : ∀ b, m (pt b) = pt' b)
    (Z : ZBundle G ((catLevel C).iter n)) (hZ : Z.OK),
    TPres n T L pt Z hZ → TPres n T' L' pt' Z hZ →
      ∃ f : F →o F', T.IsCoarseningOver T' m f ∧ f.monotone.functor ⋙ L' = L
  | 0, _, _, _, _, T, T', L, L', _, pt, pt', m, hm, Z, hZ, P, P' => by
    cases T with | snoc T₀ p =>
    cases T₀
    cases T' with | snoc T₀' p' =>
    cases T₀'
    have D : p.DensePres L pt Z hZ.typed := P
    have D' : p'.DensePres L' pt' Z hZ.typed := P'
    exact ⟨_, ⟨m, rfl, D.S.homOver D'.S m hm, rfl, D.S.isCoarsening_homOver D'.S m hm⟩,
      D.label_transfer D'⟩
  | n + 1, _, _, _, _, T, T', L, L', _, pt, pt', m, hm, Z, hZ, P, P' => by
    obtain ⟨f, hf, hL⟩ := TPres.exists_coarseningOver n T.uncons.2.2 T'.uncons.2.2 L L'
      P.shape.totEquiv P'.shape.totEquiv (P.shape.transfer P'.shape)
      (P.shape.transfer_totEquiv P'.shape) (Z.unfold hZ.typed) (unfold_ok hZ) P.upper P'.upper
    refine ⟨f, ?_, hL⟩
    rw [← STower.cons_uncons T, ← STower.cons_uncons T']
    exact STower.IsCoarseningOver.cons (P.shape.isCoarsening_homOver P'.shape m hm) hf

namespace LSTower

variable {n : ℕ} {B : PartOrd.{u}}

/-- **Towers presented by one dense tower along one vertex bijection have a labelled coarsening
between them.** -/
theorem nonempty_coarsening_of_tPres {A D : LSTower B (n + 1) C} {G : Graph} {pt : Fin G.n ≃ B}
    {Z : ZBundle G ((catLevel C).iter n)} {hZ : Z.OK} (P : TPres n A.tower A.label pt Z hZ)
    (Q : TPres n D.tower D.label pt Z hZ) : Nonempty (Coarsening A D) := by
  obtain ⟨f, hf, hL⟩ := TPres.exists_coarseningOver n A.tower D.tower A.label D.label pt pt
    OrderHom.id (fun _ => rfl) Z hZ P Q
  exact ⟨⟨f, STower.isCoarseningOver_id_iff.1 hf, hL⟩⟩

/-- **Towers presented by one dense tower along one vertex bijection are isomorphic.** -/
theorem exists_isIso_of_tPres {A D : LSTower B (n + 1) C} {G : Graph} {pt : Fin G.n ≃ B}
    {Z : ZBundle G ((catLevel C).iter n)} {hZ : Z.OK} (P : TPres n A.tower A.label pt Z hZ)
    (Q : TPres n D.tower D.label pt Z hZ) : ∃ c : Coarsening A D, c.IsIso := by
  obtain ⟨c⟩ := nonempty_coarsening_of_tPres P Q
  obtain ⟨d⟩ := nonempty_coarsening_of_tPres Q P
  exact ⟨c, Coarsening.isIso_of_comp_eq_id (d := d) (Coarsening.eq_id _)⟩

variable [Finite B]

/-- **A dense tower determines its tower**: fibrewise-open labelled towers over a finite poset
with the same dense tower are isomorphic. -/
theorem exists_isIso_of_denseZ_eq {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) (h : A.denseZ hA = D.denseZ hD) : ∃ c : Coarsening A D, c.IsIso := by
  obtain ⟨Q⟩ := TPres.nonempty_of_eqZ h.symm (hZ' := A.denseZ_ok hA) ⟨D.denseP hD⟩
  exact exists_isIso_of_tPres (A.denseP hA) Q

/-- A coarsening between towers with the same dense tower. -/
theorem nonempty_coarsening_of_denseZ_eq {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) (h : A.denseZ hA = D.denseZ hD) : Nonempty (Coarsening A D) :=
  let ⟨c, _⟩ := exists_isIso_of_denseZ_eq hA hD h
  ⟨c⟩

end LSTower

/-! ### The classification and normality -/

namespace LSTower

variable {n : ℕ} {B : PartOrd.{0}} [Finite B]

/-- **Isomorphic towers have the same dense tower.** -/
theorem denseZ_eq_of_isIso {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) {c : Coarsening A D} (hc : c.IsIso) : A.denseZ hA = D.denseZ hD := by
  classical
  obtain ⟨d, hcd, -⟩ := hc
  let R : Out A := ⟨D, c⟩
  have hR : Out.toTCn (A.denseP hA) R = Out.toTCn (A.denseP hA) (Out.refl A) :=
    le_antisymm ((Out.toTCn_le_iff _ _ _).2 (Out.le_def.2 ⟨d, hcd⟩))
      ((Out.toTCn_le_iff _ _ _).2 (Out.refl_le R))
  obtain ⟨P⟩ := Out.nonempty_tPres_toTCn (A.denseP hA) R
  obtain ⟨P₀⟩ := Out.nonempty_tPres_toTCn (A.denseP hA) (Out.refl A)
  rw [hR] at P
  exact (eq_denseZ hA P₀).symm.trans (eq_denseZ hD P)

/-- **Dense towers classify fibrewise-open labelled towers over a finite poset up to
isomorphism.** -/
theorem exists_isIso_iff_denseZ_eq {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) : (∃ c : Coarsening A D, c.IsIso) ↔ A.denseZ hA = D.denseZ hD :=
  ⟨fun ⟨_, hc⟩ => denseZ_eq_of_isIso hA hD hc, exists_isIso_of_denseZ_eq hA hD⟩

open scoped IterDec

variable [DecidableEq (catLevel C).Obj] [DecidableEq (catLevel C).Mor]
  {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)

/-- **A tower whose dense tower is a fixed point of `NF` is normal**: its normal form has the same
dense tower, so it coarsens back onto the tower and the identity is terminal. -/
theorem isNormal_of_NF_denseZ (h : NF n (A.denseZ hA) (A.denseZ_ok hA) = A.denseZ hA) :
    A.IsNormal := by
  obtain ⟨R, hR⟩ := exists_isTop' A
  obtain ⟨d⟩ := nonempty_coarsening_of_denseZ_eq (Out.isFibOpen_tgt hA R) hA
    ((Out.denseZ_tgt_of_isTop hA hR).trans h)
  have hle : R ≤ Out.refl A := Out.le_def.2 ⟨d, Coarsening.eq_id _⟩
  exact fun R' => (hR R').trans hle

/-- **A tower is normal iff its dense tower is a fixed point of diagram's normal form.** -/
theorem isNormal_iff_NF_denseZ :
    A.IsNormal ↔ NF n (A.denseZ hA) (A.denseZ_ok hA) = A.denseZ hA :=
  ⟨IsNormal.NF_denseZ hA, isNormal_of_NF_denseZ hA⟩

end LSTower

end FCT.Truss
