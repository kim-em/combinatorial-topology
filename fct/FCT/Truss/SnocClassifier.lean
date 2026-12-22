module

public import FCT.Truss.TowerNormalForm
public import FCT.Truss.StratifiedNormalForm
public import FCT.Truss.ZIter

/-!
# The snoc-form classifier of an open labelled tower

`OLTower.cl` (`FCT.Truss.ZIter`) classifies an open labelled tower in cons form, bottom bundle
first, and B2 identifies towers with their classifiers only up to concordance.  This file sets up
the classifier of a fibrewise-open labelled **snoc** tower, top bundle first, and proves that it
determines the tower up to labelled isomorphism, strictly.

The key point is that the coordinate zigzag `Zig.ofOpen P` of an open labelled 1-truss is
canonical: 1-truss isomorphisms are unique, so strictly isomorphic labelled 1-trusses have
*equal* coordinate zigzags (`Zig.ofOpen_eq_of_strict`).  Reading a functor into open labelled
1-trusses through `ofOpen` (`Zig.ofOpenFunctor`, in place of the chosen inverse of
`Zig.equivalence`) therefore turns strict natural isomorphisms into equalities
(`Zig.ofOpenFunctor_eq`).

## Main declarations

* `Zig.ofOpen_eq_of_iso`, `Zig.ofOpen_toLT`, `Zig.ofOpen_eq_of_strict`.
* `Zig.ofOpenFunctor F h : B ⥤ Zig D`, with the strict natural isomorphism
  `Zig.ofOpenFunctorIso : F ≅ ofOpenFunctor F h ⋙ Zig.incl`, **`Zig.ofOpenFunctor_eq`** (a strict
  natural isomorphism `F ≅ G ⋙ F'` gives `ofOpenFunctor F = G ⋙ ofOpenFunctor F'`) and
  `Zig.ofOpenFunctor_incl`.
* `Bundle.strictIsoOver`: a map of total posets over a base map that restricts to 1-truss
  isomorphisms on fibres, reflects the order and preserves labels gives a strict natural
  isomorphism of classifying functors.  `Bundle.totalInvHom`, the inverse of `Bundle.totalHom`.
* `LSTower.lastLayer A hA : LSTower B n (Zig C)` (the lower tower labelled by the classifier of
  the top bundle) and `LSTower.unLast A' : LSTower B (n + 1) C`, with `lastLayer_unLast`,
  `Coarsening.unLast` (functoriality), `exists_isIso_unLast_lastLayer` and
  `exists_isIso_lastLayer` (isomorphisms descend).
* `ZIter' n C`, with `ZIter' 0 C = C` and `ZIter' (n + 1) C = ZIter' n (Zig C)` by `rfl`.
* **`LSTower.clS`** and **`LSTower.totS`**, with `clS_totS`, `exists_isIso_totS_clS`, and
  **`LSTower.isIso_iff_clS_eq`**: two fibrewise-open labelled snoc towers are isomorphic iff their
  snoc classifiers are equal.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe w u₁ v₁ u₂ v₂

/-- Composites of monotone maps of preorders, as functors. -/
lemma monotone_functor_comp_eq {X : Type*} {Y : Type*} {Z : Type*} [Preorder X] [Preorder Y]
    [Preorder Z] {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) (e : ∀ x, g (f x) = h x) : hf.functor ⋙ hg.functor = hh.functor :=
  CategoryTheory.Functor.ext e fun _ _ _ => Subsingleton.elim _ _

/-! ### Coordinate zigzags are canonical -/

namespace Zig

variable {D : Type u₁} [Category.{v₁} D]

/-- The coordinate zigzag of an open labelled 1-truss, read through any coordinate
isomorphism. -/
lemma ofOpen_eq_of_iso (P : LTBord.{0} D) (h : P.truss.str.IsOpen) {k : ℕ}
    (f : P.truss.str.Iso (Coord.str (2 * k + 1) 1)) :
    ofOpen P h = ⟨k, f.symm.toOrderIso.monotone.functor ⋙ P.label⟩ := by
  have key : ∀ (m : ℕ) (g : P.truss.str.Iso (Coord.str (2 * m + 1) 1)), m = k →
      (⟨m, g.symm.toOrderIso.monotone.functor ⋙ P.label⟩ : Zig D) =
        ⟨k, f.symm.toOrderIso.monotone.functor ⋙ P.label⟩ := by
    rintro m g rfl
    rw [Subsingleton.elim g f]
  refine key _ h.iso ?_
  have := (Coord.eq_of_iso (h.iso.symm.trans f)).1
  omega

/-- The coordinate zigzag of a zigzag is the zigzag. -/
lemma ofOpen_toLT (X : Zig D) (h : X.toLT.truss.str.IsOpen) : ofOpen X.toLT h = X :=
  ofOpen_eq_of_iso X.toLT h (OneTrussStr.Iso.refl _)

/-- **Strictly isomorphic open labelled 1-trusses have equal coordinate zigzags.** -/
lemma ofOpen_eq_of_strict {P Q : LTBord.{0} D} (e : P.truss.str.Iso Q.truss.str)
    (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label) (hP : P.truss.str.IsOpen)
    (hQ : Q.truss.str.IsOpen) : ofOpen P hP = ofOpen Q hQ := by
  rw [ofOpen_eq_of_iso Q hQ hQ.iso, ofOpen_eq_of_iso P hP (e.trans hQ.iso)]
  congr 1
  rw [← he, ← Functor.assoc]
  congr 1
  exact monotone_functor_comp_eq _ _ _ fun a => OrderIso.apply_symm_apply _ _

/-! ### Functors into open labelled 1-trusses, read in `Zig` -/

section OfOpenFunctor

variable {B : Type u₂} [Category.{v₂} B] (F : B ⥤ LTBord.{0} D)
  (h : ∀ x, (F.obj x).truss.str.IsOpen)

/-- **A functor into open labelled 1-trusses, read in `Zig`** through the canonical coordinate
zigzags `ofOpen`. -/
noncomputable def ofOpenFunctor : B ⥤ Zig D where
  obj x := ofOpen (F.obj x) (h x)
  map {x y} f := show (ofOpen (F.obj x) (h x)).toLT ⟶ (ofOpen (F.obj y) (h y)).toLT from
    (isoOfOpen _ (h x)).inv ≫ F.map f ≫ (isoOfOpen _ (h y)).hom
  map_id x := by
    change (isoOfOpen _ (h x)).inv ≫ F.map (𝟙 x) ≫ (isoOfOpen _ (h x)).hom = 𝟙 _
    simp
  map_comp {x y z} f g := by
    change (isoOfOpen _ (h x)).inv ≫ F.map (f ≫ g) ≫ (isoOfOpen _ (h z)).hom =
      ((isoOfOpen _ (h x)).inv ≫ F.map f ≫ (isoOfOpen _ (h y)).hom) ≫
        ((isoOfOpen _ (h y)).inv ≫ F.map g ≫ (isoOfOpen _ (h z)).hom)
    simp

lemma ofOpenFunctor_map {x y : B} (f : x ⟶ y) :
    Zig.incl.map ((ofOpenFunctor F h).map f) =
      (isoOfOpen _ (h x)).inv ≫ F.map f ≫ (isoOfOpen _ (h y)).hom := rfl

/-- The comparison `F ≅ ofOpenFunctor F h ⋙ incl`; its components are strict. -/
noncomputable def ofOpenFunctorIso : F ≅ ofOpenFunctor F h ⋙ Zig.incl :=
  NatIso.ofComponents (fun x => isoOfOpen _ (h x)) fun {x y} f => by
    change F.map f ≫ (isoOfOpen _ (h y)).hom =
      (isoOfOpen _ (h x)).hom ≫ ((isoOfOpen _ (h x)).inv ≫ F.map f ≫ (isoOfOpen _ (h y)).hom)
    simp

lemma isStrict_ofOpenFunctorIso (x : B) : LTBord.IsStrict ((ofOpenFunctorIso F h).app x) :=
  LTBord.isStrict_isoOfIso _ _

lemma eq_eqToHom_of_toLT {X X' Y Y' : Zig D} (hX : X = X') (hY : Y = Y') (f : X.toLT ⟶ Y.toLT)
    (g : X'.toLT ⟶ Y'.toLT)
    (H : f ≫ eqToHom (congrArg toLT hY) = eqToHom (congrArg toLT hX) ≫ g) :
    (f : X ⟶ Y) = eqToHom hX ≫ (g : X' ⟶ Y') ≫ eqToHom hY.symm := by
  subst hX hY
  have e₁ : ∀ e : X.toLT = X.toLT, eqToHom e = 𝟙 _ := fun _ => rfl
  have e₂ : ∀ e : Y.toLT = Y.toLT, eqToHom e = 𝟙 _ := fun _ => rfl
  rw [e₁, e₂, Category.comp_id, Category.id_comp] at H
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact H

/-- **Strict natural isomorphisms become equalities**: if `F ≅ G ⋙ F'` with strict components,
then `ofOpenFunctor F = G ⋙ ofOpenFunctor F'`. -/
theorem ofOpenFunctor_eq {B' : Type*} [Category B'] {F' : B' ⥤ LTBord.{0} D}
    (h' : ∀ x, (F'.obj x).truss.str.IsOpen) (G : B ⥤ B') (η : F ≅ G ⋙ F')
    (hη : ∀ x, LTBord.IsStrict (η.app x)) :
    ofOpenFunctor F h = G ⋙ ofOpenFunctor F' h' := by
  have hobj : ∀ x, ofOpen (F.obj x) (h x) = ofOpen (F'.obj (G.obj x)) (h' (G.obj x)) := fun x => by
    obtain ⟨e, he, -⟩ := hη x
    exact ofOpen_eq_of_strict e he _ _
  have hiso : ∀ x, ((isoOfOpen _ (h x)).symm ≪≫ η.app x ≪≫ isoOfOpen _ (h' (G.obj x))) =
      eqToIso (congrArg Zig.toLT (hobj x)) := fun x =>
    (Iso.trans_assoc _ _ _).symm.trans ((((LTBord.isStrict_isoOfIso _ _).symm.trans (hη x)).trans
      (LTBord.isStrict_isoOfIso _ _)).eq (LTBord.isStrict_eqToIso _))
  fapply CategoryTheory.Functor.ext
  · exact hobj
  · intro x y f
    refine eq_eqToHom_of_toLT (hobj x) (hobj y) _ _ ?_
    change ((isoOfOpen _ (h x)).inv ≫ F.map f ≫ (isoOfOpen _ (h y)).hom) ≫ _ = _ ≫
      ((isoOfOpen _ (h' (G.obj x))).inv ≫ F'.map (G.map f) ≫ (isoOfOpen _ (h' (G.obj y))).hom)
    have hx := congrArg Iso.hom (hiso x)
    have hy := congrArg Iso.hom (hiso y)
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom] at hx hy
    rw [← hx, ← hy]
    have hn := η.hom.naturality f
    simp only [Functor.comp_map] at hn
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.app_hom]
    rw [reassoc_of% hn]

/-- `ofOpenFunctor` of a functor read from `Zig` is the functor. -/
theorem ofOpenFunctor_incl (M : B ⥤ Zig D) (hM : ∀ x, ((M ⋙ incl).obj x).truss.str.IsOpen) :
    ofOpenFunctor (M ⋙ incl) hM = M := by
  have hobj : ∀ x, ofOpen (M.obj x).toLT (hM x) = M.obj x := fun x => ofOpen_toLT _ _
  have hiso : ∀ x, isoOfOpen (M.obj x).toLT (hM x) = eqToIso (congrArg Zig.toLT (hobj x)).symm :=
    fun x =>
    (LTBord.isStrict_isoOfIso _ _).eq (LTBord.isStrict_eqToIso _)
  fapply CategoryTheory.Functor.ext
  · exact hobj
  · intro x y f
    refine eq_eqToHom_of_toLT (hobj x) (hobj y) _ _ ?_
    change ((isoOfOpen (M.obj x).toLT (hM x)).inv ≫ M.map f ≫
      (isoOfOpen (M.obj y).toLT (hM y)).hom) ≫ _ = _
    rw [hiso, hiso]
    simp

end OfOpenFunctor

end Zig

/-! ### Strict natural isomorphisms of classifying functors -/

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {B B' E E' : Type w} [PartialOrder B] [PartialOrder B']
  [PartialOrder E] [PartialOrder E']

/-- **A fibrewise isomorphism over a base map gives a strict natural isomorphism of classifying
functors.**  A monotone map `φ` of total posets over `j : B → B'`, restricting to isomorphisms of
1-trusses `e x` on the fibres, reflecting the order and preserving labels strictly. -/
noncomputable def strictIsoOver (p : Bundle B E) (L : E ⥤ C) (p' : Bundle B' E') (L' : E' ⥤ C)
    (j : B →o B') (φ : E →o E') (e : ∀ x, (p.fibre x).Iso (p'.fibre (j x)))
    (he : ∀ x a, ((e x).toOrderIso a).1 = φ a.1) (hL : φ.monotone.functor ⋙ L' = L)
    (hrefl : ∀ a b, p.proj a ≤ p.proj b → φ a ≤ φ b → a ≤ b) :
    p.toLFunctor L ≅ j.monotone.functor ⋙ p'.toLFunctor L' := by
  have hlab : ∀ x, (e x).toOrderIso.monotone.functor ⋙ p'.fibreLabel L' (j x) =
      p.fibreLabel L x := fun x => by
    have h1 : (e x).toOrderIso.monotone.functor ⋙ (p'.fibreIncl (j x)).monotone.functor =
        (p.fibreIncl x).monotone.functor ⋙ φ.monotone.functor :=
      CategoryTheory.Functor.ext (fun a => he x a) fun _ _ _ => Subsingleton.elim _ _
    change (e x).toOrderIso.monotone.functor ⋙ (p'.fibreIncl (j x)).monotone.functor ⋙ L' =
      (p.fibreIncl x).monotone.functor ⋙ L
    rw [← Functor.assoc, h1, Functor.assoc, hL]
  let α : ∀ x, (p.toLFunctor L).obj x ≅ (p'.toLFunctor L').obj (j x) := fun x =>
    LTBord.isoOfIso (P := (p.toLFunctor L).obj x) (Q := (p'.toLFunctor L').obj (j x)) (e x)
      (hlab x)
  have hα : ∀ x, LTBord.IsStrict (α x) := fun x => LTBord.isStrict_isoOfIso _ _
  have w : ∀ {x y : B} (f : x ⟶ y),
      (p.toLFunctor L).map f ≫ (α y).hom =
        (α x).hom ≫ (p'.toLFunctor L').map (j.monotone.functor.map f) := by
    intro x y f
    have hxy : x ≤ y := leOfHom f
    have h0 : (p.arrowBordism hxy).comp (Bordism.ofIso (e y)) =
        (Bordism.ofIso (e x)).comp (p'.arrowBordism (j.monotone hxy)) := by
      refine Bordism.ext <| funext fun a => funext fun c => propext ⟨?_, ?_⟩
      · rintro ⟨b, hab, hbc⟩
        refine ⟨(e x).toOrderIso a, le_rfl, ?_⟩
        change ((e x).toOrderIso a).1 ≤ c.1
        rw [he]
        refine (φ.monotone hab).trans ?_
        rw [← he]
        exact hbc
      · rintro ⟨a', haa', hac⟩
        refine ⟨(e y).toOrderIso.symm c, ?_, ?_⟩
        · change a.1 ≤ ((e y).toOrderIso.symm c).1
          refine hrefl _ _ (by rw [a.2, ((e y).toOrderIso.symm c).2]; exact hxy) ?_
          rw [← he, ← he, OrderIso.apply_symm_apply]
          exact (show ((e x).toOrderIso a).1 ≤ a'.1 from haa').trans hac
        · change (e y).toOrderIso ((e y).toOrderIso.symm c) ≤ c
          rw [OrderIso.apply_symm_apply]
    refine Sigma.ext h0 (LBordism.heq_of_crossLabel h0 fun a c h₁ h₂ => ?_)
    have hb : (p.arrowBordism hxy).rel a ((e y).toOrderIso.symm c) := by
      obtain ⟨b, hab, hbc⟩ := h₁
      change a.1 ≤ ((e y).toOrderIso.symm c).1
      refine hab.trans ?_
      change b ≤ (e y).toOrderIso.symm c
      rw [← (e y).toOrderIso.le_iff_le, OrderIso.apply_symm_apply]
      exact hbc
    have hc : (Bordism.ofIso (e y)).rel ((e y).toOrderIso.symm c) c :=
      (Bordism.ofIso_rel _).2 (by rw [OrderIso.apply_symm_apply])
    have ha' : (p'.arrowBordism (j.monotone hxy)).rel ((e x).toOrderIso a) c := by
      obtain ⟨a', haa', hac⟩ := h₂
      exact (show ((e x).toOrderIso a).1 ≤ a'.1 from haa').trans hac
    change ((p.arrowLBordism L hxy).comp (LBordism.ofIso (e y) (hlab y))).crossLabel h₁ =
      ((LBordism.ofIso (e x) (hlab x)).comp (p'.arrowLBordism L' (j.monotone hxy))).crossLabel h₂
    rw [LBordism.comp_crossLabel _ _ h₁ hb hc,
      LBordism.comp_crossLabel _ _ h₂ ((Bordism.ofIso_rel _).2 le_rfl) ha',
      LBordism.ofIso_crossLabel_self, arrowLBordism_crossLabel, arrowLBordism_crossLabel,
      LBordism.ofIso_crossLabel]
    exact map_comp_eqToHom_map φ L L' hL _ (he y _).symm _ (he x a).symm _ _ _
  exact NatIso.ofComponents α w

lemma isStrict_strictIsoOver (p : Bundle B E) (L : E ⥤ C) (p' : Bundle B' E') (L' : E' ⥤ C)
    (j : B →o B') (φ : E →o E') (e : ∀ x, (p.fibre x).Iso (p'.fibre (j x)))
    (he : ∀ x a, ((e x).toOrderIso a).1 = φ a.1) (hL : φ.monotone.functor ⋙ L' = L)
    (hrefl : ∀ a b, p.proj a ≤ p.proj b → φ a ≤ φ b → a ≤ b) (x : B) :
    LTBord.IsStrict ((strictIsoOver p L p' L' j φ e he hL hrefl).app x) :=
  LTBord.isStrict_isoOfIso _ _

/-- The inverse of `totalIso` as a fixed-base bundle map `ofFunctor p.toFunctor → p`. -/
noncomputable def totalInvHom (p : Bundle B E) : Hom (ofFunctor p.toFunctor) p where
  toFun := p.totalIso.symm.toOrderEmbedding.toOrderHom
  proj_toFun e := e.pt.2
  frame_mono x s t h := by
    rcases s with ⟨⟨x₁, a⟩, rfl⟩
    rcases t with ⟨⟨x₂, b⟩, hb⟩
    change x₂ = x₁ at hb
    subst hb
    exact h

theorem isLabelledCoarsening_totalInvHom (p : Bundle B E) (L : E ⥤ C) :
    p.totalInvHom.IsLabelledCoarsening (ofLFunctorLabel (p.toLFunctor L)) L := by
  refine ⟨(Hom.isCoarsening_iff _).2 ⟨p.totalIso.symm.surjective, fun e he => ?_⟩, ?_⟩
  · obtain ⟨e, rfl⟩ := p.totalIso.surjective e
    change p.dim (p.totalIso.symm (p.totalIso e)) = 1
    rw [OrderIso.symm_apply_apply]
    exact (p.totalIso_dim e).symm.trans he
  · change p.totalIso.symm.monotone.functor ⋙ L = _
    refine (congrArg (fun K : E ⥤ C => p.totalIso.symm.monotone.functor ⋙ K)
      (p.totalIso_label L)).symm.trans ?_
    change (p.totalIso.symm.monotone.functor ⋙ p.totalIso.monotone.functor) ⋙
      ofLFunctorLabel (p.toLFunctor L) = _
    rw [monotone_functor_comp_eq _ _ monotone_id fun e => OrderIso.apply_symm_apply _ _]
    rfl

end Bundle

end FCT.Truss

namespace FCT.Truss

open CategoryTheory

universe w u₁ v₁

/-! ### The last layer of a fibrewise-open labelled snoc tower -/

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

lemma isOpen_topBundle {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (x : A.tower.lowerTop) : (A.tower.topBundle.fibre x).IsOpen := by
  have h := hA
  rw [← STower.snoc_unsnoc A.tower] at h
  exact h.2 x

lemma isFibOpen_lower {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen) :
    A.tower.lower.IsFibOpen := by
  have h := hA
  rw [← STower.snoc_unsnoc A.tower] at h
  exact h.1

/-- **The top classifier** of a fibrewise-open labelled tower: its top bundle, labelled, read in
`Zig C`. -/
noncomputable def topCl (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    A.tower.lowerTop ⥤ Zig C :=
  Zig.ofOpenFunctor (A.tower.topBundle.toLFunctor A.label) (isOpen_topBundle hA)

/-- **The last layer**: the lower tower labelled by the top classifier. -/
noncomputable def lastLayer (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    LSTower B n (Zig C) :=
  ⟨A.tower.lowerTop, A.tower.lower, topCl A hA⟩

lemma isFibOpen_lastLayer {A : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen) :
    (lastLayer A hA).tower.IsFibOpen :=
  isFibOpen_lower hA

/-- **Totalising the last layer**: the bundle of a functor into zigzags on top of a tower. -/
noncomputable def unLast (A : LSTower B n (Zig C)) : LSTower B (n + 1) C :=
  ⟨PartOrd.of (Bundle.Total ((A.label ⋙ Zig.incl) ⋙ LTBord.forget)),
    .snoc A.tower (Bundle.ofLFunctor (A.label ⋙ Zig.incl)),
    Bundle.ofLFunctorLabel (A.label ⋙ Zig.incl)⟩

lemma isFibOpen_unLast {A : LSTower B n (Zig C)} (hA : A.tower.IsFibOpen) :
    (unLast A).tower.IsFibOpen :=
  ⟨hA, fun x => (Zig.isOpen_toLT _).of_iso (Bundle.fibreTrussIso _ x)⟩

/-- **The last layer of a totalisation is the tower.** -/
theorem lastLayer_unLast (A : LSTower B n (Zig C)) (h : (unLast A).tower.IsFibOpen) :
    lastLayer (unLast A) h = A := by
  obtain ⟨E, T, M⟩ := A
  have key : topCl (unLast ⟨E, T, M⟩) h = M := by
    refine (Zig.ofOpenFunctor_eq _ _ (fun x => Zig.isOpen_toLT (M.obj x)) (𝟭 _)
      (Bundle.toLFunctorOfLFunctorIso (M ⋙ Zig.incl) ≪≫ (Functor.leftUnitor _).symm)
      fun x => ?_).trans (Zig.ofOpenFunctor_incl M _)
    exact (LTBord.isStrict_isoOfIso _ _).trans (LTBord.isStrict_refl _)
  change (⟨E, T, topCl (unLast ⟨E, T, M⟩) h⟩ : LSTower B n (Zig C)) = ⟨E, T, M⟩
  rw [key]

/-- **Coarsenings totalise**: a labelled coarsening of towers labelled in `Zig C` gives a labelled
coarsening of their totalisations. -/
noncomputable def Coarsening.unLast {X Y : LSTower B n (Zig C)} (c : Coarsening X Y) :
    Coarsening (LSTower.unLast X) (LSTower.unLast Y) :=
  have hc : c.toFun.monotone.functor ⋙ (Y.label ⋙ Zig.incl) = X.label ⋙ Zig.incl := by
    rw [← Functor.assoc, c.label]
  { toFun := (Bundle.pullbackFst (Bundle.ofLFunctor (Y.label ⋙ Zig.incl)) c.toFun).toFun.comp
      (Bundle.classifierPullback' hc).toFun
    isCoarsening := STower.IsCoarsening.of_factor c.isCoarsening
      (Bundle.isLabelledCoarsening_classifierPullback' hc).1
    label := Bundle.isLabelled_pullLabel_iff.1
      (Bundle.isLabelledCoarsening_classifierPullback' hc).2 }

/-- Coarsenings in both directions are inverse isomorphisms. -/
lemma Coarsening.isIso_of_coarsening {m : ℕ} {X Y : LSTower B m C} (c : Coarsening X Y)
    (d : Coarsening Y X) : c.IsIso :=
  Coarsening.isIso_of_comp_eq_id (d := d) (Coarsening.eq_id _)

/-- **A tower is isomorphic to the totalisation of its last layer.** -/
theorem exists_isIso_unLast_lastLayer (A : LSTower B (n + 1) C) (hA : A.tower.IsFibOpen) :
    ∃ c : Coarsening A (unLast (lastLayer A hA)), c.IsIso := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀ with
  | snoc T p =>
    have ho : ∀ x, (p.fibre x).IsOpen := hA.2
    let M : _ ⥤ Zig C := Zig.ofOpenFunctor (p.toLFunctor L) ho
    let η : p.toLFunctor L ≅ M ⋙ Zig.incl := Zig.ofOpenFunctorIso (p.toLFunctor L) ho
    let k : Bundle.Hom p (Bundle.ofLFunctor (M ⋙ Zig.incl)) :=
      p.totalHom.comp (Bundle.natHom η (Zig.isStrict_ofOpenFunctorIso _ ho))
    have hk : k.IsLabelledCoarsening L (Bundle.ofLFunctorLabel (M ⋙ Zig.incl)) :=
      (Bundle.isLabelledCoarsening_totalHom p L).comp
        (Bundle.isLabelledCoarsening_natHom η (Zig.isStrict_ofOpenFunctorIso _ ho))
    let k' : Bundle.Hom (Bundle.ofLFunctor (M ⋙ Zig.incl)) p :=
      (Bundle.natHom η.symm fun x => (Zig.isStrict_ofOpenFunctorIso _ ho x).symm).comp
        p.totalInvHom
    have hk' : k'.IsLabelledCoarsening (Bundle.ofLFunctorLabel (M ⋙ Zig.incl)) L :=
      (Bundle.isLabelledCoarsening_natHom η.symm
        fun x => (Zig.isStrict_ofOpenFunctorIso _ ho x).symm).comp
        (Bundle.isLabelledCoarsening_totalInvHom p L)
    let D : LSTower B (n + 1) C := ⟨PartOrd.of (Bundle.Total ((M ⋙ Zig.incl) ⋙ LTBord.forget)),
      .snoc T (Bundle.ofLFunctor (M ⋙ Zig.incl)), Bundle.ofLFunctorLabel (M ⋙ Zig.incl)⟩
    let c : Coarsening ⟨F, .snoc T p, L⟩ D :=
      ⟨k.toFun, ⟨OrderHom.id, STower.IsCoarsening.id T, k.toHomOver, rfl, hk.1⟩, hk.2⟩
    let d : Coarsening D ⟨F, .snoc T p, L⟩ :=
      ⟨k'.toFun, ⟨OrderHom.id, STower.IsCoarsening.id T, k'.toHomOver, rfl, hk'.1⟩, hk'.2⟩
    exact ⟨c, Coarsening.isIso_of_coarsening c d⟩

/-- A coarsening with a retraction descends to the last layers: its fibre restrictions are
isomorphisms of 1-trusses, so the top classifiers agree along the lower map. -/
theorem exists_coarsening_lastLayer {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) (c : Coarsening A D) (d : Coarsening D A) :
    (∀ e, d.toFun (c.toFun e) = e) → Nonempty (Coarsening (lastLayer A hA) (lastLayer D hD)) := by
  obtain ⟨F, A₀, L⟩ := A
  obtain ⟨F', D₀, L'⟩ := D
  cases A₀ with | snoc T p =>
  cases D₀ with | snoc T' p' =>
  obtain ⟨cf, cc, cl⟩ := c
  obtain ⟨df, dc, dl⟩ := d
  obtain ⟨a, ha, hc, rfl, hcc⟩ := cc
  obtain ⟨b, -, hd, rfl, hdc⟩ := dc
  intro hcd
  change ∀ e, hd.toFun (hc.toFun e) = e at hcd
  -- `hd` is regular on totals.
  have hdreg : ∀ e', p'.dim e' = 1 → p.dim (hd.toFun e') = 1 := fun e' he' => by
    have := (hdc (p'.proj e')).1 ⟨e', rfl⟩ ((Bundle.dim_val p' ⟨e', rfl⟩).symm.trans he')
    exact (Bundle.dim_val p _).trans this
  -- So `hc` reflects regularity, and its fibre restrictions retain every singular element.
  have hret : ∀ x, (OneTrussStr.Hom.id (p.fibre x)).ret = (hc.fib x).ret := fun x => by
    ext s
    refine ⟨fun hs => ⟨hs.1, ?_⟩, fun hs => ⟨hs.1, hs.1⟩⟩
    have h0 := hs.1
    rcases OneTrussStr.fin2_eq_zero_or_one ((p'.fibre (a x)).dim ((hc.fib x).toFun s)) with h | h
    · exact h
    · exfalso
      have h1 := hdreg _ ((Bundle.dim_val p' ((hc.fib x).toFun s)).trans h)
      change p.dim (hd.toFun (hc.toFun s.1)) = 1 at h1
      rw [hcd, Bundle.dim_val p s, h0] at h1
      exact absurd h1 (by decide)
  let e : ∀ x, (p.fibre x).Iso (p'.fibre (a x)) := fun x =>
    OneTrussStr.Hom.isoOfRetEq (OneTrussStr.Hom.isCoarsening_id _) (hcc x) (hret x)
  have he : ∀ x s, ((e x).toOrderIso s).1 = hc.toFun s.1 := fun x s =>
    congrArg Subtype.val (OneTrussStr.Hom.isoOfRetEq_apply (OneTrussStr.Hom.isCoarsening_id _)
      (hcc x) (hret x) s)
  have hrefl : ∀ s t, p.proj s ≤ p.proj t → hc.toFun s ≤ hc.toFun t → s ≤ t := fun s t _ h => by
    have := hd.toFun.monotone h
    rwa [hcd, hcd] at this
  let η := Bundle.strictIsoOver p L p' L' a hc.toFun e he cl hrefl
  have hlab : a.monotone.functor ⋙ topCl ⟨F', .snoc T' p', L'⟩ hD = topCl ⟨F, .snoc T p, L⟩ hA :=
    (Zig.ofOpenFunctor_eq _ _ _ _ η (Bundle.isStrict_strictIsoOver p L p' L' a hc.toFun e he cl
      hrefl)).symm
  exact ⟨⟨a, ha, hlab⟩⟩

/-- **Isomorphisms descend to the last layers.** -/
theorem exists_isIso_lastLayer {A D : LSTower B (n + 1) C} (hA : A.tower.IsFibOpen)
    (hD : D.tower.IsFibOpen) {c : Coarsening A D} (hc : c.IsIso) :
    ∃ c' : Coarsening (lastLayer A hA) (lastLayer D hD), c'.IsIso := by
  obtain ⟨d, hcd, hdc⟩ := hc
  have e₁ : ∀ e, d.toFun (c.toFun e) = e := fun e =>
    congrArg (fun k : Coarsening A A => k.toFun e) hcd
  have e₂ : ∀ e, c.toFun (d.toFun e) = e := fun e =>
    congrArg (fun k : Coarsening D D => k.toFun e) hdc
  obtain ⟨c'⟩ := exists_coarsening_lastLayer hA hD c d e₁
  obtain ⟨d'⟩ := exists_coarsening_lastLayer hD hA d c e₂
  exact ⟨c', Coarsening.isIso_of_coarsening c' d'⟩

end LSTower

end FCT.Truss

namespace FCT.Truss

open CategoryTheory

universe w

/-! ### Iterated zigzags, innermost first -/

/-- The iterated zigzag categories nested innermost first:
`zIterCat' 0 C = C` and `zIterCat' (n + 1) C = zIterCat' n (Zig C)`. -/
noncomputable def zIterCat' : ℕ → Cat.{w, w} → Cat.{w, w}
  | 0, C => C
  | n + 1, C => zIterCat' n (Cat.of (Zig C))

/-- **`ZIter' n C`**: `ZIter' 0 C = C` and `ZIter' (n + 1) C = ZIter' n (Zig C)`, by `rfl`.  As a
type it is `Zig^n C`, like `ZIter n C`; the nesting matches the snoc form of towers, the top
bundle being classified first. -/
def ZIter' (n : ℕ) (C : Type w) [Category.{w} C] : Type w := zIterCat' n (Cat.of C)

noncomputable instance ZIter'.category (n : ℕ) (C : Type w) [Category.{w} C] :
    Category.{w} (ZIter' n C) :=
  (zIterCat' n (Cat.of C)).str

example (C : Type w) [Category.{w} C] : ZIter' 0 C = C := rfl
example (n : ℕ) (C : Type w) [Category.{w} C] : ZIter' (n + 1) C = ZIter' n (Zig C) := rfl

/-! ### The snoc classifier -/

namespace LSTower

variable {B : PartOrd.{0}}

/-- **The snoc classifier** `B ⥤ ZIter' n C` of a fibrewise-open labelled snoc tower: classify
the top bundle, then the lower tower labelled by it. -/
noncomputable def clS {C : Type w} [Category.{w} C] : (n : ℕ) → (A : LSTower B n C) →
    A.tower.IsFibOpen → (B ⥤ ZIter' n C)
  | 0, ⟨_, .base, L⟩, _ => L
  | n + 1, A, hA => clS (C := Zig C) n (lastLayer A hA) (isFibOpen_lastLayer hA)

/-- **The reconstruction** of a labelled snoc tower from a functor `B ⥤ ZIter' n C`. -/
noncomputable def totS {C : Type w} [Category.{w} C] : (n : ℕ) → (B ⥤ ZIter' n C) →
    LSTower B n C
  | 0, F => ⟨B, .base, F⟩
  | n + 1, F => unLast (totS (C := Zig C) n F)

lemma isFibOpen_totS {C : Type w} [Category.{w} C] : ∀ (n : ℕ) (F : B ⥤ ZIter' n C),
    (totS n F).tower.IsFibOpen
  | 0, _ => trivial
  | n + 1, F => isFibOpen_unLast (isFibOpen_totS (C := Zig C) n F)

lemma clS_congr {n : ℕ} {C : Type w} [Category.{w} C] {A A' : LSTower B n C} (e : A = A')
    (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen) : clS n A hA = clS n A' hA' := by
  subst e; rfl

/-- **Classifying the reconstruction gives back the functor.** -/
theorem clS_totS {C : Type w} [Category.{w} C] : ∀ (n : ℕ) (F : B ⥤ ZIter' n C)
    (h : (totS n F).tower.IsFibOpen), clS n (totS n F) h = F
  | 0, _, _ => rfl
  | n + 1, F, h =>
    (clS_congr (lastLayer_unLast _ h) _ (isFibOpen_totS (C := Zig C) n F)).trans
      (clS_totS (C := Zig C) n F _)

/-- **A tower is isomorphic to the reconstruction of its classifier.** -/
theorem exists_isIso_totS_clS {C : Type w} [Category.{w} C] : ∀ (n : ℕ) (A : LSTower B n C)
    (hA : A.tower.IsFibOpen), ∃ c : Coarsening A (totS n (clS n A hA)), c.IsIso
  | 0, ⟨_, .base, L⟩, _ => ⟨Coarsening.id _, Coarsening.isIso_of_coarsening _ (Coarsening.id _)⟩
  | n + 1, A, hA => by
    obtain ⟨c₁, d₁, -, -⟩ := exists_isIso_unLast_lastLayer A hA
    obtain ⟨c₂, d₂, -, -⟩ :=
      exists_isIso_totS_clS (C := Zig C) n (lastLayer A hA) (isFibOpen_lastLayer hA)
    exact ⟨c₁.comp c₂.unLast, Coarsening.isIso_of_coarsening _ (d₂.unLast.comp d₁)⟩

/-- **Isomorphic towers have equal classifiers.** -/
theorem clS_eq_of_isIso {C : Type w} [Category.{w} C] : ∀ {n : ℕ} {A D : LSTower B n C}
    (hA : A.tower.IsFibOpen) (hD : D.tower.IsFibOpen) {c : Coarsening A D}, c.IsIso →
    clS n A hA = clS n D hD
  | 0, ⟨_, .base, L⟩, ⟨_, .base, L'⟩, _, _, c, _ => by
    have hc : c.toFun = OrderHom.id := c.isCoarsening
    have := c.label
    rw [hc] at this
    exact this.symm
  | n + 1, A, D, hA, hD, _, hc => by
    obtain ⟨c', hc'⟩ := exists_isIso_lastLayer hA hD hc
    exact clS_eq_of_isIso (C := Zig C) (isFibOpen_lastLayer hA) (isFibOpen_lastLayer hD) hc'

/-- The identity coarsening along an equality of towers. -/
def Coarsening.ofEq {n : ℕ} {C : Type w} [Category.{w} C] {A A' : LSTower B n C} (e : A = A') :
    Coarsening A A' :=
  e ▸ Coarsening.id A

/-- **The snoc classifier determines the tower**: two fibrewise-open labelled snoc towers are
isomorphic iff their classifiers are equal. -/
theorem isIso_iff_clS_eq {n : ℕ} {C : Type w} [Category.{w} C] {A D : LSTower B n C}
    (hA : A.tower.IsFibOpen) (hD : D.tower.IsFibOpen) :
    (∃ c : Coarsening A D, c.IsIso) ↔ clS n A hA = clS n D hD := by
  refine ⟨fun ⟨_, hc⟩ => clS_eq_of_isIso hA hD hc, fun h => ?_⟩
  obtain ⟨c, c', -, -⟩ := exists_isIso_totS_clS n A hA
  obtain ⟨d, d', -, -⟩ := exists_isIso_totS_clS n D hD
  have e := congrArg (totS n) h
  exact ⟨c.comp ((Coarsening.ofEq e).comp d'),
    Coarsening.isIso_of_coarsening _ (d.comp ((Coarsening.ofEq e.symm).comp c'))⟩

/-! ### Checks -/

section Checks

/-- In height zero the classifier is the labelling. -/
example {C : Type w} [Category.{w} C] (L : B ⥤ C) : clS 0 ⟨B, .base, L⟩ trivial = L := rfl

/-- In height one the classifier is the top classifier, read in `Zig C`. -/
example {C : Type w} [Category.{w} C] (A : LSTower B 1 C) (hA : A.tower.IsFibOpen) :
    clS 1 A hA = clS (C := Zig C) 0 (lastLayer A hA) (isFibOpen_lastLayer hA) := rfl

/-- Reconstruction followed by classification is the identity, at every height. -/
example {C : Type w} [Category.{w} C] (n : ℕ) (F : B ⥤ ZIter' n C) :
    clS n (totS n F) (isFibOpen_totS n F) = F := clS_totS n F _

end Checks

end LSTower

end FCT.Truss
