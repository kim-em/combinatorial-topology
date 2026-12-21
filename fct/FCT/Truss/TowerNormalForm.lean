module

public import FCT.Truss.TopReflection
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Normal forms of labelled towers (Construction 2.48)

Every labelled snoc tower `A` (`LSTower B n C`) has a **normal form**: a terminal element of the
preorder `Out A` of outgoing labelled coarsenings (`LSTower.exists_isTop'`).  This is Wei's
Construction 2.48 (TN `RecursiveNorm.lean` `towerNormalise`, `towerNormalise_isNormalising`;
`docs/ReferenceResults.md` row CN6), proved by induction on the height.

For `A = (T, p, L)` of height `n + 1`, Thm. 2.45 (`LSTower.exists_isTop_iff`,
`FCT.Truss.TopReflection`) reduces a top of `Out A` to a top of `LowerOut A`, the coarsenings of
the top normal form `A*` with top-normal target.  These are compared with the coarsenings of the
height-`n` tower `(T, χ*L)`, labelled by the classifier of the top normal form `p*`, by a monotone
map `Ψ` such that every element of `LowerOut A` lies below some `Ψ R`; so `Ψ` carries tops to tops.
For `Ψ` to be well defined, the labels must live in a category in which labelled 1-trusses that
are isomorphic (strictly, by `LTBord.isoOfIso`) become equal: the descent of `p*` along a lower
coarsening `j` is only an isomorphism `p* ≅ j^* q`.  We therefore label by the **strict skeleton**
`LTBord.Sk C` of `LTBord C`.

## Main declarations

* `LTBord.IsStrict`: isomorphisms of `LTBord C` of the form `isoOfIso`; they are unique
  (`IsStrict.eq`), closed under composition (`isoOfIso_trans`), inverses and `eqToIso`.
* `LTBord.Sk C`: labelled 1-trusses up to strict isomorphism, with the morphisms of chosen
  representatives; `LTBord.toSk : LTBord C ⥤ Sk C`, `LTBord.fromSk`, `toSkFromSkIso`, and the
  invariance `toSk_map_eq` (`f ≫ β = α ≫ g` with `α`, `β` strict gives `toSk f = toSk g` up to
  `eqToHom`).
* `Bundle.skClassifier p L = p.toLFunctor L ⋙ toSk : B ⥤ Sk C`, the strict classifier;
  `Bundle.comp_skClassifier_eq` (invariance under fibrewise isomorphisms over a base map),
  `comp_skClassifier_pullback` (`j ⋙ χ q = χ (j^* q)`), `skClassifier_eq_of_isNormal` (a labelled
  coarsening between normal bundles preserves the classifier).
* `Bundle.natHom`, `Bundle.skHom q M : q → R(χ q)`: labelled isomorphisms from strict natural
  isomorphisms, and the reconstruction `R(N) = ofSk N` of a functor `N : V ⥤ Sk C`.
* Fixed-base normality: `Bundle.Hom.eq_of_isNormal` (labelled coarsenings into a normal target are
  unique), `IsNormal.of_isLabelledCoarsening`, `IsNormal.of_pullback` (descent along surjective
  open maps).
* `LSTower.Coarsening.eq_of_proj_eq`: coarsenings into a top-normal tower are determined by their
  lower maps.
* `LSTower.lowerSk A = (T, χ*L)`, `LSTower.psi : Out A.lowerSk → LowerOut A` (via Lemma 2.43),
  `psi_mono`, `exists_le_psi`, `exists_isTop_lowerOut`.
* **`LSTower.exists_isTop`** (labels in a universe closed under `C ↦ Sk C`) and
  **`LSTower.exists_isTop'`** (any `C`, via `AsSmall`): every labelled tower has a terminal
  outgoing coarsening.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory

universe u u₁ v₁

namespace OneTrussStr

variable {T : Type*} [PartialOrder T] {X : OneTrussStr T}

/-- The identity isomorphism of a 1-truss. -/
def Iso.refl (X : OneTrussStr T) : X.Iso X where
  toOrderIso := OrderIso.refl T
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- Every self-isomorphism of a 1-truss is the identity. -/
lemma Iso.apply_eq_self (e : X.Iso X) (a : T) : e.toOrderIso a = a := by
  rw [Subsingleton.elim e (Iso.refl X)]
  rfl

end OneTrussStr

/-! ### Strict isomorphisms of labelled 1-trusses -/

namespace LTBord

variable {C : Type u₁} [Category.{v₁} C]

/-- An isomorphism of `LTBord C` is **strict** if it comes from an isomorphism of 1-trusses
preserving labels strictly (`isoOfIso`). -/
def IsStrict {P Q : LTBord.{u} C} (i : P ≅ Q) : Prop :=
  ∃ (e : P.truss.str.Iso Q.truss.str) (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label),
    i = isoOfIso e he

lemma isStrict_isoOfIso {P Q : LTBord.{u} C} (e : P.truss.str.Iso Q.truss.str)
    (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label) : IsStrict (isoOfIso e he) :=
  ⟨e, he, rfl⟩

/-- **Strict isomorphisms are unique.** -/
theorem IsStrict.eq {P Q : LTBord.{u} C} {i i' : P ≅ Q} (hi : IsStrict i) (hi' : IsStrict i') :
    i = i' := by
  obtain ⟨e, he, rfl⟩ := hi
  obtain ⟨e', he', rfl⟩ := hi'
  obtain rfl : e = e' := Subsingleton.elim _ _
  rfl

lemma trans_label {P Q R : LTBord.{u} C} (e : P.truss.str.Iso Q.truss.str)
    (e' : Q.truss.str.Iso R.truss.str) (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label)
    (he' : e'.toOrderIso.monotone.functor ⋙ R.label = Q.label) :
    (e.trans e').toOrderIso.monotone.functor ⋙ R.label = P.label := by
  rw [← he, ← he']
  rfl

/-- Composites of `isoOfIso` are `isoOfIso` of the composite. -/
theorem isoOfIso_trans {P Q R : LTBord.{u} C} (e : P.truss.str.Iso Q.truss.str)
    (e' : Q.truss.str.Iso R.truss.str) (he : e.toOrderIso.monotone.functor ⋙ Q.label = P.label)
    (he' : e'.toOrderIso.monotone.functor ⋙ R.label = Q.label) :
    isoOfIso e he ≪≫ isoOfIso e' he' = isoOfIso (e.trans e') (trans_label e e' he he') := by
  refine Iso.ext ?_
  have h0 : (Bordism.ofIso e).comp (Bordism.ofIso e') = Bordism.ofIso (e.trans e') :=
    Bordism.ext <| funext fun a => funext fun c => propext
      ⟨fun ⟨b, h1, h2⟩ => (e'.toOrderIso.monotone h1).trans h2,
       fun h => ⟨e.toOrderIso a, le_rfl, h⟩⟩
  refine Sigma.ext h0 (LBordism.heq_of_crossLabel h0 fun a c h₁ h₂ => ?_)
  change ((LBordism.ofIso e he).comp (LBordism.ofIso e' he')).crossLabel h₁ =
    (LBordism.ofIso (e.trans e') (trans_label e e' he he')).crossLabel h₂
  rw [LBordism.comp_crossLabel _ _ h₁ (b := e.toOrderIso a) ((Bordism.ofIso_rel e).2 le_rfl)
      ((Bordism.ofIso_rel e').2 ((Bordism.ofIso_rel (e.trans e')).1 h₂)),
    LBordism.ofIso_crossLabel_self, LBordism.ofIso_crossLabel, LBordism.ofIso_crossLabel,
    eqToHom_trans_assoc]
  rfl

lemma IsStrict.trans {P Q R : LTBord.{u} C} {i : P ≅ Q} {i' : Q ≅ R} (hi : IsStrict i)
    (hi' : IsStrict i') : IsStrict (i ≪≫ i') := by
  obtain ⟨e, he, rfl⟩ := hi
  obtain ⟨e', he', rfl⟩ := hi'
  exact ⟨_, _, isoOfIso_trans e e' he he'⟩

lemma IsStrict.symm {P Q : LTBord.{u} C} {i : P ≅ Q} (hi : IsStrict i) : IsStrict i.symm := by
  obtain ⟨e, he, rfl⟩ := hi
  exact ⟨e.symm, LBordism.symm_label e he, rfl⟩

lemma isStrict_refl (P : LTBord.{u} C) : IsStrict (Iso.refl P) := by
  have hl : (OneTrussStr.Iso.refl P.truss.str).toOrderIso.monotone.functor ⋙ P.label = P.label :=
    rfl
  set i := isoOfIso (OneTrussStr.Iso.refl P.truss.str) hl
  have hii : i ≪≫ i = i := (IsStrict.trans (isStrict_isoOfIso _ hl) (isStrict_isoOfIso _ hl)).eq
    (isStrict_isoOfIso _ hl)
  have : i = Iso.refl P := by
    refine Iso.ext ?_
    have h := congrArg Iso.hom hii
    simp only [Iso.trans_hom] at h
    have := congrArg (fun f => i.inv ≫ f) h
    simpa using this
  rw [← this]
  exact isStrict_isoOfIso _ hl

lemma isStrict_eqToIso {P Q : LTBord.{u} C} (h : P = Q) : IsStrict (eqToIso h) := by
  subst h
  exact isStrict_refl P

/-! ### The strict skeleton -/

variable (C)

/-- Labelled 1-trusses up to strict isomorphism. -/
def strictSetoid : Setoid (LTBord.{u} C) where
  r P Q := ∃ i : P ≅ Q, IsStrict i
  iseqv := ⟨fun P => ⟨_, isStrict_refl P⟩, fun ⟨_, hi⟩ => ⟨_, hi.symm⟩,
    fun ⟨_, hi⟩ ⟨_, hi'⟩ => ⟨_, hi.trans hi'⟩⟩

/-- **The strict skeleton `B(C)` of `LTBord C`**: labelled 1-trusses up to strict isomorphism,
with the morphisms of chosen representatives.  Strictly isomorphic labelled 1-trusses become
equal objects; this is what makes the classifier of a labelled bundle invariant under labelled
isomorphism, strictly. -/
def Sk : Type (max (u + 1) u₁ v₁) := Quotient (strictSetoid.{u} C)

variable {C}

/-- The chosen representative of a class. -/
noncomputable def Sk.out (s : Sk.{u} C) : LTBord.{u} C := Quotient.out s

noncomputable instance : Category.{max u u₁ v₁} (Sk.{u} C) where
  Hom s t := s.out ⟶ t.out
  id s := 𝟙 s.out
  comp f g := (f ≫ g : _ ⟶ _)
  id_comp f := Category.id_comp (obj := LTBord.{u} C) f
  comp_id f := Category.comp_id (obj := LTBord.{u} C) f
  assoc f g h := Category.assoc (obj := LTBord.{u} C) f g h

/-- The class of a labelled 1-truss. -/
def Sk.mk (P : LTBord.{u} C) : Sk.{u} C := Quotient.mk _ P

lemma Sk.mk_eq_mk {P Q : LTBord.{u} C} {i : P ≅ Q} (hi : IsStrict i) : Sk.mk P = Sk.mk Q :=
  Quotient.sound ⟨i, hi⟩

lemma Sk.exists_rep (P : LTBord.{u} C) : ∃ i : (Sk.mk P).out ≅ P, IsStrict i :=
  Quotient.mk_out (s := strictSetoid.{u} C) P

/-- The chosen strict isomorphism from the representative of the class of `P` to `P`. -/
noncomputable def Sk.rep (P : LTBord.{u} C) : (Sk.mk P).out ≅ P := (Sk.exists_rep P).choose

lemma Sk.isStrict_rep (P : LTBord.{u} C) : IsStrict (Sk.rep P) := (Sk.exists_rep P).choose_spec

/-- A morphism of representatives as a morphism of `Sk C`. -/
def Sk.homMk {s t : Sk.{u} C} (f : s.out ⟶ t.out) : s ⟶ t := f

lemma Sk.homMk_comp {s t r : Sk.{u} C} (f : s.out ⟶ t.out) (g : t.out ⟶ r.out) :
    Sk.homMk f ≫ Sk.homMk g = Sk.homMk (f ≫ g) := rfl

lemma Sk.eqToHom_def {s t : Sk.{u} C} (h : s = t) :
    eqToHom h = Sk.homMk (eqToHom (congrArg Sk.out h)) := by
  subst h; rfl

/-- **The skeleton functor** `LTBord C ⥤ Sk C`, conjugating by the chosen strict isomorphisms. -/
noncomputable def toSk : LTBord.{u} C ⥤ Sk.{u} C where
  obj := Sk.mk
  map {P Q} f := Sk.homMk ((Sk.rep P).hom ≫ f ≫ (Sk.rep Q).inv)
  map_id P := by
    change Sk.homMk ((Sk.rep P).hom ≫ 𝟙 P ≫ (Sk.rep P).inv) = Sk.homMk (𝟙 _)
    simp
  map_comp {P Q R} f g := by
    rw [Sk.homMk_comp]
    congr 1
    simp

lemma toSk_map {P Q : LTBord.{u} C} (f : P ⟶ Q) :
    toSk.map f = Sk.homMk ((Sk.rep P).hom ≫ f ≫ (Sk.rep Q).inv) := rfl

/-- The inclusion of the skeleton, sending a class to its representative. -/
noncomputable def fromSk : Sk.{u} C ⥤ LTBord.{u} C where
  obj := Sk.out
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `toSk ⋙ fromSk ≅ 𝟭` with strict components. -/
noncomputable def toSkFromSkIso : toSk.{u} (C := C) ⋙ fromSk ≅ 𝟭 (LTBord.{u} C) :=
  NatIso.ofComponents Sk.rep fun {P Q} f => by
    change ((Sk.rep P).hom ≫ f ≫ (Sk.rep Q).inv) ≫ (Sk.rep Q).hom = (Sk.rep P).hom ≫ f
    simp

/-- **Invariance of the skeleton functor under strict isomorphism**: if `f ≫ β = α ≫ g` for strict
isomorphisms `α`, `β`, then `toSk f` and `toSk g` agree up to the object equalities. -/
theorem toSk_map_eq {P P' Q Q' : LTBord.{u} C} {α : P ≅ P'} {β : Q ≅ Q'} (hα : IsStrict α)
    (hβ : IsStrict β) {f : P ⟶ Q} {g : P' ⟶ Q'} (w : f ≫ β.hom = α.hom ≫ g) :
    toSk.map f = eqToHom (Sk.mk_eq_mk hα) ≫ toSk.map g ≫ eqToHom (Sk.mk_eq_mk hβ).symm := by
  change Sk.homMk ((Sk.rep P).hom ≫ f ≫ (Sk.rep Q).inv) =
    eqToHom _ ≫ Sk.homMk ((Sk.rep P').hom ≫ g ≫ (Sk.rep Q').inv) ≫ eqToHom _
  simp only [Sk.eqToHom_def, Sk.homMk_comp]
  congr 1
  have hP : Sk.rep P = eqToIso (congrArg Sk.out (Sk.mk_eq_mk hα)) ≪≫ Sk.rep P' ≪≫ α.symm :=
    (Sk.isStrict_rep P).eq ((isStrict_eqToIso _).trans ((Sk.isStrict_rep P').trans hα.symm))
  have hQ : Sk.rep Q = eqToIso (congrArg Sk.out (Sk.mk_eq_mk hβ)) ≪≫ Sk.rep Q' ≪≫ β.symm :=
    (Sk.isStrict_rep Q).eq ((isStrict_eqToIso _).trans ((Sk.isStrict_rep Q').trans hβ.symm))
  rw [hP, hQ]
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  rw [reassoc_of% w]
  simp

end LTBord

lemma map_eqToHom_map {C : Type u₁} [Category.{v₁} C] {T : Type*} [Preorder T] (F : T ⥤ C)
    {a b b' c : T} (h₁ : a ≤ b) (hb : b = b') (hh : F.obj b = F.obj b') (h₂ : b' ≤ c)
    (h : a ≤ c) : F.map (homOfLE h₁) ≫ eqToHom hh ≫ F.map (homOfLE h₂) = F.map (homOfLE h) := by
  subst hb
  rw [eqToHom_refl, Category.id_comp, ← F.map_comp]
  rfl

lemma map_comp_eqToHom_map {C : Type u₁} [Category.{v₁} C] {T T' : Type*} [Preorder T]
    [Preorder T'] (φ : T →o T') (L : T ⥤ C) (L' : T' ⥤ C) (hL : φ.monotone.functor ⋙ L' = L)
    {a b : T} {a' b' c : T'} (hab : a ≤ b) (hb : φ b = b') (hbc : b' ≤ c) (ha : φ a = a')
    (hac : a' ≤ c) (X : L.obj b = L'.obj b') (Y : L.obj a = L'.obj a') :
    L.map (homOfLE hab) ≫ eqToHom X ≫ L'.map (homOfLE hbc) = eqToHom Y ≫ L'.map (homOfLE hac) := by
  subst hb ha hL
  simp only [eqToHom_refl, Category.id_comp]
  change L'.map (homOfLE (φ.monotone hab)) ≫ _ = _
  rw [← Functor.map_comp]
  rfl

lemma eq_eqToHom_of_eq {D : Type*} [Category D] {X X' Y Y' : D} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : f = eqToHom hX ≫ g ≫ eqToHom hY.symm) :
    g = eqToHom hX.symm ≫ f ≫ eqToHom hY := by
  subst hX hY
  simpa using h.symm

lemma eq_eqToHom_of_comp_eq {D : Type*} [Category D] {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y')
    (hX : X' = X) (hY : Y' = Y) (u : Y ⟶ Y') (v : X ⟶ X') (hu : u = eqToHom hY.symm)
    (hv : v = eqToHom hX.symm) (key : f ≫ u = v ≫ g) : g = eqToHom hX ≫ f ≫ eqToHom hY.symm := by
  subst hX hY hu hv
  simpa using key.symm

/-! ### The strict classifier of a labelled bundle -/

namespace Bundle

variable {C : Type u₁} [Category.{v₁} C] {B B' E E' : Type u} [PartialOrder B] [PartialOrder B']
  [PartialOrder E] [PartialOrder E']

/-- **The strict classifier** `χ(p, L) : B ⥤ B(C)` of a labelled bundle: its labelled fibres and
arrow-fibre bordisms, read in the strict skeleton. -/
noncomputable def skClassifier (p : Bundle B E) (L : E ⥤ C) : B ⥤ LTBord.Sk.{u} C :=
  p.toLFunctor L ⋙ LTBord.toSk

/-- **Strict classifiers along a fibrewise isomorphism.**  A monotone map `φ` of total posets over
`j : B → B'`, restricting to isomorphisms of 1-trusses on the fibres, reflecting the order and
preserving labels strictly, identifies the classifier of `(p, L)` with that of `(p', L')`
pulled back along `j`. -/
theorem comp_skClassifier_eq (p : Bundle B E) (L : E ⥤ C) (p' : Bundle B' E') (L' : E' ⥤ C)
    (j : B →o B') (φ : E →o E') (e : ∀ x, (p.fibre x).Iso (p'.fibre (j x)))
    (he : ∀ x a, ((e x).toOrderIso a).1 = φ a.1) (hL : φ.monotone.functor ⋙ L' = L)
    (hrefl : ∀ a b, p.proj a ≤ p.proj b → φ a ≤ φ b → a ≤ b) :
    j.monotone.functor ⋙ p'.skClassifier L' = p.skClassifier L := by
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
  fapply CategoryTheory.Functor.ext
  · exact fun x => (LTBord.Sk.mk_eq_mk (hα x)).symm
  · intro x y f
    have := LTBord.toSk_map_eq (hα x) (hα y) (w f)
    exact eq_eqToHom_of_eq _ _ this

/-! ### Bundles of naturally isomorphic classifiers -/

section NatHom

variable {V : Type u} [PartialOrder V] {F G : V ⥤ LTBord.{u} C} (η : F ≅ G)
  (hη : ∀ x, LTBord.IsStrict (η.app x))

/-- The truss isomorphism underlying a strict component. -/
noncomputable def natIsoFib (x : V) : (F.obj x).truss.str.Iso (G.obj x).truss.str :=
  (hη x).choose

lemma natIsoFib_label (x : V) :
    (natIsoFib η hη x).toOrderIso.monotone.functor ⋙ (G.obj x).label = (F.obj x).label :=
  (hη x).choose_spec.choose

lemma natIso_app_eq (x : V) :
    η.app x = LTBord.isoOfIso (natIsoFib η hη x) (natIsoFib_label η hη x) :=
  (hη x).choose_spec.choose_spec

lemma natIso_naturality {x y : V} (f : x ⟶ y) :
    F.map f ≫ (LTBord.isoOfIso (natIsoFib η hη y) (natIsoFib_label η hη y)).hom =
      (LTBord.isoOfIso (natIsoFib η hη x) (natIsoFib_label η hη x)).hom ≫ G.map f := by
  rw [← natIso_app_eq, ← natIso_app_eq]
  exact η.hom.naturality f

lemma natIso_rel {x y : V} (f : x ⟶ y) {a : (F.obj x).truss.carrier}
    {b : (F.obj y).truss.carrier} (r : (F.map f).1.rel a b) :
    (G.map f).1.rel ((natIsoFib η hη x).toOrderIso a) ((natIsoFib η hη y).toOrderIso b) := by
  have h0 := congrArg Sigma.fst (natIso_naturality η hη f)
  have : ((F.map f).1.comp (Bordism.ofIso (natIsoFib η hη y))).rel a
      ((natIsoFib η hη y).toOrderIso b) := ⟨b, r, le_rfl⟩
  change ((F.map f ≫ (LTBord.isoOfIso (natIsoFib η hη y) (natIsoFib_label η hη y)).hom).1).rel
    a ((natIsoFib η hη y).toOrderIso b) at this
  rw [h0] at this
  obtain ⟨a', haa', r'⟩ := this
  exact (G.map f).1.isBordism.mono haa' le_rfl r'

/-- **The bundle map of a strict natural isomorphism** `F ≅ G : V ⥤ LTBord C`:
`(x, a) ↦ (x, η_x a)` from `ofLFunctor F` to `ofLFunctor G`. -/
noncomputable def natHom : Hom (ofLFunctor F) (ofLFunctor G) where
  toFun := ⟨fun z => ⟨z.base, (natIsoFib η hη z.base).toOrderIso z.pt⟩,
    fun _ _ ⟨h, r⟩ => ⟨h, natIso_rel η hη (homOfLE h) r⟩⟩
  proj_toFun _ := rfl
  frame_mono x s t h := by
    rcases s with ⟨⟨x₁, a⟩, rfl⟩
    rcases t with ⟨⟨x₂, b⟩, hb⟩
    change x₂ = x₁ at hb
    subst hb
    exact ((natIsoFib η hη x₂).frame_iff a b).2 h

theorem isLabelledCoarsening_natHom :
    (natHom η hη).IsLabelledCoarsening (ofLFunctorLabel F) (ofLFunctorLabel G) := by
  refine ⟨(Hom.isCoarsening_iff _).2 ⟨fun z => ?_, fun z hz => ?_⟩, ?_⟩
  · exact ⟨⟨z.base, (natIsoFib η hη z.base).toOrderIso.symm z.pt⟩,
      congrArg (Total.mk z.base) (OrderIso.apply_symm_apply _ _)⟩
  · exact ((natIsoFib η hη z.base).dim_eq z.pt).trans hz
  · fapply CategoryTheory.Functor.ext
    · rintro ⟨x, a⟩
      exact Functor.congr_obj (natIsoFib_label η hη x) a
    · rintro ⟨x, a⟩ ⟨y, b⟩ f
      obtain ⟨hxy, r⟩ := leOfHom f
      have hnat := natIso_naturality η hη (homOfLE hxy)
      have r₁ : (F.map (homOfLE hxy) ≫ (LTBord.isoOfIso (natIsoFib η hη y)
          (natIsoFib_label η hη y)).hom).1.rel a ((natIsoFib η hη y).toOrderIso b) :=
        ⟨b, r, le_rfl⟩
      have r₂ : ((LTBord.isoOfIso (natIsoFib η hη x) (natIsoFib_label η hη x)).hom ≫
          G.map (homOfLE hxy)).1.rel a ((natIsoFib η hη y).toOrderIso b) :=
        ⟨(natIsoFib η hη x).toOrderIso a, le_rfl, natIso_rel η hη _ r⟩
      have hc := LTBord.crossLabel_congr hnat r₁ r₂
      have e₁ := LBordism.comp_crossLabel (F.map (homOfLE hxy)).2
        (LBordism.ofIso _ (natIsoFib_label η hη y)) r₁ r ((Bordism.ofIso_rel _).2 le_rfl)
      have e₂ := LBordism.comp_crossLabel (LBordism.ofIso _ (natIsoFib_label η hη x))
        (G.map (homOfLE hxy)).2 r₂ ((Bordism.ofIso_rel _).2 le_rfl) (natIso_rel η hη _ r)
      have key := e₁.symm.trans (hc.trans e₂)
      exact eq_eqToHom_of_comp_eq _ _ (Functor.congr_obj (natIsoFib_label η hη x) a)
        (Functor.congr_obj (natIsoFib_label η hη y) b) _ _ (LBordism.ofIso_crossLabel_self _ _ _ _)
        (LBordism.ofIso_crossLabel_self _ _ _ _) key

end NatHom

/-! ### The reconstruction of a labelled bundle from its strict classifier -/

variable {V X : Type u} [PartialOrder V] [PartialOrder X]

/-- The labelled bundle `R(N)` of a functor `N : V ⥤ B(C)`. -/
noncomputable abbrev ofSk (N : V ⥤ LTBord.Sk.{u} C) :
    Bundle V (Total ((N ⋙ LTBord.fromSk) ⋙ LTBord.forget)) :=
  ofLFunctor (N ⋙ LTBord.fromSk)

/-- The labelling of `R(N)`. -/
noncomputable abbrev ofSkLabel (N : V ⥤ LTBord.Sk.{u} C) :
    Total ((N ⋙ LTBord.fromSk) ⋙ LTBord.forget) ⥤ C :=
  ofLFunctorLabel (N ⋙ LTBord.fromSk)

/-- The strict natural isomorphism `F ≅ F ⋙ toSk ⋙ fromSk`. -/
noncomputable def skIso (F : V ⥤ LTBord.{u} C) : F ≅ (F ⋙ LTBord.toSk) ⋙ LTBord.fromSk :=
  Functor.isoWhiskerLeft F LTBord.toSkFromSkIso.symm

lemma isStrict_skIso (F : V ⥤ LTBord.{u} C) (x : V) : LTBord.IsStrict ((skIso F).app x) :=
  (LTBord.Sk.isStrict_rep (F.obj x)).symm

/-- **A labelled bundle maps to the reconstruction of its strict classifier**, by a labelled
isomorphism-coarsening `q → R(χ q)`. -/
noncomputable def skHom (q : Bundle V X) (M : X ⥤ C) : Hom q (ofSk (q.skClassifier M)) :=
  q.totalHom.comp (natHom (skIso (q.toLFunctor M)) (isStrict_skIso _))

theorem isLabelledCoarsening_skHom (q : Bundle V X) (M : X ⥤ C) :
    (q.skHom M).IsLabelledCoarsening M (ofSkLabel (q.skClassifier M)) :=
  (q.isLabelledCoarsening_totalHom M).comp (isLabelledCoarsening_natHom _ _)

/-! ### Fixed-base normality lemmas -/

section Normal

variable {E E' : Type u} [PartialOrder E] [PartialOrder E'] {p : Bundle B E} {p' : Bundle B E'}
  {L : E ⥤ C} {L' : E' ⥤ C}

/-- **Labelled coarsenings into a normal target are unique.** -/
theorem Hom.eq_of_isNormal {c c' : Hom p p'} (hc : c.IsLabelledCoarsening L L')
    (hc' : c'.IsLabelledCoarsening L L') (hN : p'.IsNormal L') : c = c' := by
  have r := (Hom.isNormalising_iff_retFam_eq_closure hc).1 (Hom.isNormalising_of_isNormal hc hN)
  have r' := (Hom.isNormalising_iff_retFam_eq_closure hc').1
    (Hom.isNormalising_of_isNormal hc' hN)
  refine Hom.ext fun e => ?_
  have hret : (c.fib (p.proj e)).ret = (c'.fib (p.proj e)).ret := (r _).trans (r' _).symm
  have key := OneTrussStr.Hom.isoOfRetEq_apply (hc.1 _) (hc'.1 _) hret ⟨e, rfl⟩
  rw [OneTrussStr.Iso.apply_eq_self] at key
  exact congrArg Subtype.val key

/-- **The target of a labelled coarsening out of a normal bundle is normal.** -/
theorem IsNormal.of_isLabelledCoarsening {c : Hom p p'} (hc : c.IsLabelledCoarsening L L')
    (hP : p.IsNormal L) : p'.IsNormal L' := by
  obtain ⟨h, ⟨hh, he⟩, -⟩ := hP.2 _ _ _ c hc
  refine isNormal_of_comp_eq_id (Hom.isNormalising_of_isNormal hh hP) hc fun y => ?_
  obtain ⟨a, rfl⟩ := hc.1.surjective y
  exact congrArg c.toFun (he a)

/-- **Normality descends along a surjective open base map.** -/
theorem IsNormal.of_pullback {B' : Type u} [PartialOrder B'] {G : B' →o B}
    (hG : ∀ (x' : B') (x : B), x ≤ G x' → ∃ y', y' ≤ x' ∧ G y' = x)
    (hs : Function.Surjective G) (h : (p.pullback G).IsNormal (p.pullLabel G L)) :
    p.IsNormal L := by
  rw [isNormal_iff] at h ⊢
  intro y
  refine Set.ext fun t => ⟨fun ht => dim_eq_zero_of_mem_closure ht, fun ht => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  have hN : (p.pullback G).nonTriv (p.pullLabel G L) =
      fun y' => pullFibreIso G p y' ⁻¹' p.nonTriv L (G y') :=
    funext fun y' => Set.ext fun a => mem_nonTriv_pullback G a
  have h1 : (pullFibreIso G p x).symm t ∈
      (p.pullback G).closure ((p.pullback G).nonTriv (p.pullLabel G L)) x := by
    rw [h x]
    show (p.fibre (G x)).dim (pullFibreIso G p x ((pullFibreIso G p x).symm t)) = 0
    rw [OrderIso.apply_symm_apply]
    exact ht
  rw [hN] at h1
  have := (mem_closure_pullback G hG _ _).1 h1
  rwa [OrderIso.apply_symm_apply] at this

end Normal

/-- The fibres of a pullback are those of the bundle, as 1-trusses. -/
def pullFibreTrussIso {V : Type u} [PartialOrder V] (q : Bundle V X) (j : B →o V) (x : B) :
    ((q.pullback j).fibre x).Iso (q.fibre (j x)) where
  toOrderIso := pullFibreIso j q x
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- **The classifier of a pullback is the pulled-back classifier.** -/
theorem comp_skClassifier_pullback {V : Type u} [PartialOrder V] (q : Bundle V X) (M : X ⥤ C)
    (j : B →o V) :
    j.monotone.functor ⋙ q.skClassifier M = (q.pullback j).skClassifier (q.pullLabel j M) :=
  comp_skClassifier_eq (q.pullback j) (q.pullLabel j M) q M j
    ⟨fun z => z.1.2, fun _ _ h => h.2⟩ (pullFibreTrussIso q j) (fun _ _ => rfl) rfl
    fun _ _ h h' => ⟨h, h'⟩

lemma orderHomId_functor_comp {D : Type*} [Category D] (N : B ⥤ D) :
    (OrderHom.id : B →o B).monotone.functor ⋙ N = N :=
  rfl

/-- **Labelled coarsenings between normal bundles have equal classifiers.** -/
theorem skClassifier_eq_of_isNormal {E E' : Type u} [PartialOrder E] [PartialOrder E']
    {p : Bundle B E} {p' : Bundle B E'} {L : E ⥤ C} {L' : E' ⥤ C} {c : Hom p p'}
    (hc : c.IsLabelledCoarsening L L') (hP : p.IsNormal L) (hP' : p'.IsNormal L') :
    p'.skClassifier L' = p.skClassifier L := by
  have hret : (Hom.id p).retFam = c.retFam := funext fun x => by
    rw [Hom.retFam_id, (Hom.isNormalising_iff_retFam_eq_closure hc).1
      (Hom.isNormalising_of_isNormal hc hP'), (isNormal_iff _ _).1 hP x]
  obtain ⟨⟨k, k'⟩, ⟨-, -, -, hk'⟩, -⟩ :=
    (Hom.existsUnique_iso_iff Hom.isCoarsening_id hc.1).2 hret
  have := comp_skClassifier_eq p L p' L' OrderHom.id c.toFun
    (fun x => OneTrussStr.Hom.isoOfRetEq (Hom.isCoarsening_id x) (hc.1 x) (congrFun hret x))
    (fun x a => congrArg Subtype.val
      (OneTrussStr.Hom.isoOfRetEq_apply (Hom.isCoarsening_id x) (hc.1 x) (congrFun hret x) a))
    hc.2 fun a b _ h => by
      have := k'.toFun.monotone h
      rwa [hk', hk'] at this
  rwa [orderHomId_functor_comp] at this

end Bundle

/-! ### The lower tower labelled by the strict classifier -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- **Uniqueness of coarsenings into top-normal towers**: two labelled coarsenings into a
top-normal tower with the same composite to the lower tower are equal. -/
theorem Coarsening.eq_of_proj_eq {D W : LSTower B (n + 1) C} (hW : W.TopNormal)
    (f f' : Coarsening D W)
    (h : ∀ e, W.tower.topBundle.proj (f.toFun e) = W.tower.topBundle.proj (f'.toFun e)) :
    f = f' := by
  obtain ⟨F, D₀, L⟩ := D
  obtain ⟨F', W₀, M⟩ := W
  cases D₀ with | snoc T p =>
  cases W₀ with | snoc V q =>
  obtain ⟨f, hf, hfL⟩ := f
  obtain ⟨f', hf', hfL'⟩ := f'
  obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
  obtain ⟨a', c₁', ha', hc₁', -, -, rfl⟩ := hf'.factor
  obtain rfl : a = a' := by
    refine OrderHom.ext _ _ (funext fun x => ?_)
    obtain ⟨e, rfl⟩ := Bundle.proj_surjective p x
    exact ((congrArg a (c₁.proj_toFun e)).symm.trans
      ((Bundle.pullbackFst q a).proj_toFun _).symm).trans ((h e).trans
        (((Bundle.pullbackFst q a').proj_toFun _).trans (congrArg a' (c₁'.proj_toFun e))))
  have hN : (q.pullback a).IsNormal (q.pullLabel a M) :=
    Bundle.IsNormal.pullback (fun _ _ h => ha.exists_le_of_le_map h) hW
  obtain rfl := Bundle.Hom.eq_of_isNormal ⟨hc₁, Bundle.isLabelled_pullLabel_iff.2 hfL⟩
    ⟨hc₁', Bundle.isLabelled_pullLabel_iff.2 hfL'⟩ hN
  rfl

variable (A : LSTower B (n + 1) C)

/-- **The lower tower of `A` labelled by the strict classifier of its top normal form**:
`(T, χ*L)` with `χ*L : E ⥤ B(C)`, the input of the recursion (Construction 2.48). -/
noncomputable def lowerSk : LSTower B n (LTBord.Sk.{u} C) where
  top := A.tower.lowerTop
  tower := A.tower.lower
  label := (A.tower.topBundle.NF A.label).skClassifier (A.tower.topBundle.normalLabel A.label)

variable {A}

/-- The target `(V, R(N))` of `Ψ R` for `R : (T, χ*L) → (V, N)`. -/
noncomputable def psiTgt (R : Out A.lowerSk) : LSTower B (n + 1) C where
  top := PartOrd.of (Bundle.Total ((R.tgt.label ⋙ LTBord.fromSk) ⋙ LTBord.forget))
  tower := .snoc R.tgt.tower (Bundle.ofSk R.tgt.label)
  label := Bundle.ofSkLabel R.tgt.label

lemma psi_label_eq (R : Out A.lowerSk) :
    R.map.toFun.monotone.functor ⋙ (R.tgt.label ⋙ LTBord.fromSk) =
      (A.tower.topBundle.NF A.label).skClassifier (A.tower.topBundle.normalLabel A.label) ⋙
        LTBord.fromSk := by
  rw [← Functor.assoc, R.map.label]
  rfl

/-- The fixed-base part of `Ψ R`: `p* → R(χ p*) = R(j ⋙ N) → j^* R(N)`. -/
noncomputable def psiHom (R : Out A.lowerSk) :
    Bundle.Hom (A.tower.topBundle.NF A.label) ((Bundle.ofSk R.tgt.label).pullback R.map.toFun) :=
  ((A.tower.topBundle.NF A.label).skHom (A.tower.topBundle.normalLabel A.label)).comp
    (Bundle.classifierPullback' (psi_label_eq R))

theorem isLabelledCoarsening_psiHom (R : Out A.lowerSk) :
    (psiHom R).IsLabelledCoarsening (A.tower.topBundle.normalLabel A.label)
      ((Bundle.ofSk R.tgt.label).pullLabel R.map.toFun (Bundle.ofSkLabel R.tgt.label)) :=
  (Bundle.isLabelledCoarsening_skHom _ _).comp
    (Bundle.isLabelledCoarsening_classifierPullback' (psi_label_eq R))

/-- **`Ψ R`, the lift of a coarsening of `(T, χ*L)`** (Lemma 2.43): `A* → (V, R(N))`. -/
noncomputable def psiMap (R : Out A.lowerSk) : Coarsening A.topNF (psiTgt R) where
  toFun := (Bundle.pullbackFst (Bundle.ofSk R.tgt.label) R.map.toFun).toFun.comp (psiHom R).toFun
  isCoarsening := STower.IsCoarsening.of_factor R.map.isCoarsening (isLabelledCoarsening_psiHom R).1
  label := Bundle.isLabelled_pullLabel_iff.1 (isLabelledCoarsening_psiHom R).2

lemma psiMap_proj (R : Out A.lowerSk) (e : A.topNF.top) :
    (Bundle.ofSk R.tgt.label).proj ((psiMap R).toFun e) =
      R.map.toFun ((A.tower.topBundle.NF A.label).proj e) :=
  ((Bundle.pullbackFst _ _).proj_toFun _).trans (congrArg _ ((psiHom R).proj_toFun e))

theorem psiTgt_topNormal (R : Out A.lowerSk) : (psiTgt R).TopNormal :=
  Bundle.IsNormal.of_pullback (fun _ _ h => R.map.isCoarsening.exists_le_of_le_map h)
    R.map.surjective (Bundle.IsNormal.of_isLabelledCoarsening (isLabelledCoarsening_psiHom R)
      (Bundle.isNormal_NF _ _))

/-- `Ψ : Out (T, χ*L) → LowerOut A`. -/
noncomputable def psi (R : Out A.lowerSk) : A.LowerOut := ⟨⟨psiTgt R, psiMap R⟩, psiTgt_topNormal R⟩

theorem psi_mono {R R' : Out A.lowerSk} (hRR : R ≤ R') : psi R ≤ psi R' := by
  obtain ⟨h, eh⟩ := hRR
  have hl : h.toFun.monotone.functor ⋙ (R'.tgt.label ⋙ LTBord.fromSk) =
      R.tgt.label ⋙ LTBord.fromSk := by
    rw [← Functor.assoc, h.label]
  have hk := Bundle.isLabelledCoarsening_classifierPullback' hl
  refine ⟨⟨(Bundle.pullbackFst _ h.toFun).toFun.comp (Bundle.classifierPullback' hl).toFun,
    STower.IsCoarsening.of_factor h.isCoarsening hk.1, Bundle.isLabelled_pullLabel_iff.1 hk.2⟩,
    Coarsening.eq_of_proj_eq (psiTgt_topNormal R') _ _ fun e => ?_⟩
  refine (((Bundle.pullbackFst _ _).proj_toFun _).trans (congrArg _
    (((Bundle.classifierPullback' hl).proj_toFun _).trans (psiMap_proj R e)))).trans
    (Eq.trans ?_ (psiMap_proj R' e).symm)
  exact congrArg (fun c : Coarsening A.lowerSk R'.tgt => c.toFun _) eh

/-- **Every lower outgoing coarsening is below some `Ψ R`.** -/
theorem exists_le_psi (J : A.LowerOut) : ∃ R : Out A.lowerSk, J ≤ psi R := by
  obtain ⟨⟨⟨F', W₀, M⟩, f⟩, hW⟩ := J
  cases W₀ with | snoc V q =>
  obtain ⟨f, hf, hfL⟩ := f
  obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
  have hN : (q.pullback a).IsNormal (q.pullLabel a M) :=
    Bundle.IsNormal.pullback (fun _ _ h => ha.exists_le_of_le_map h) hW
  have hlab : a.monotone.functor ⋙ q.skClassifier M =
      (A.tower.topBundle.NF A.label).skClassifier (A.tower.topBundle.normalLabel A.label) :=
    (Bundle.comp_skClassifier_pullback q M a).trans
      (Bundle.skClassifier_eq_of_isNormal ⟨hc₁, Bundle.isLabelled_pullLabel_iff.2 hfL⟩
        (Bundle.isNormal_NF _ _) hN)
  let R : Out A.lowerSk := ⟨⟨_, V, q.skClassifier M⟩, ⟨a, ha, hlab⟩⟩
  have hs := Bundle.isLabelledCoarsening_skHom q M
  refine ⟨R, ⟨⟨(q.skHom M).toFun, STower.IsCoarsening.append (F' := (psiTgt R).top)
    (p' := Bundle.ofSk R.tgt.label) (STower.IsCoarsening.id V)
    ((Bundle.Hom.isCoarsening_toHomOver_iff _).2 hs.1), hs.2⟩,
    Coarsening.eq_of_proj_eq (psiTgt_topNormal R) _ _ fun e => ?_⟩⟩
  refine ((q.skHom M).proj_toFun _).trans (Eq.trans ?_ (psiMap_proj R e).symm)
  exact ((Bundle.pullbackFst q a).proj_toFun _).trans (congrArg a (c₁.proj_toFun e))

/-- **Recursion step of Construction 2.48**: a terminal coarsening of `(T, χ*L)` gives a
terminal lower coarsening of `A`. -/
theorem exists_isTop_lowerOut {R : Out A.lowerSk} (hR : IsTop R) : IsTop (psi R) := fun J => by
  obtain ⟨R', hR'⟩ := exists_le_psi J
  exact hR'.trans (psi_mono (hR R'))

/-- **Height zero**: the identity is the terminal outgoing coarsening. -/
theorem isTop_refl_zero (A : LSTower B 0 C) : IsTop (Out.refl A) := by
  obtain ⟨F, A₀, L⟩ := A
  cases A₀
  rintro ⟨⟨F', W₀, M⟩, ⟨f, hf, hfL⟩⟩
  cases W₀
  obtain rfl : f = OrderHom.id := hf
  exact ⟨⟨OrderHom.id, STower.IsCoarsening.id _, hfL.symm⟩, Coarsening.ext fun _ => rfl⟩

universe w

/-- **Construction 2.48: every labelled tower has a normal form**, a terminal outgoing labelled
coarsening, by induction on the height: `Out A` has a top element iff `LowerOut A` has one
(Thm. 2.45), and `Ψ` sends a top of `Out (T, χ*L)`, which exists by induction (labels in the
strict skeleton `B(C)`), to a top of `LowerOut A`.  The label category ranges over a universe
closed under `C ↦ B(C)`. -/
theorem exists_isTop : ∀ {n : ℕ} {C : Type (max (u + 1) w)} [Category.{max (u + 1) w} C]
    (A : LSTower B n C), ∃ R : Out A, IsTop R
  | 0, _, _, A => ⟨_, isTop_refl_zero A⟩
  | _ + 1, _, _, A =>
    (exists_isTop_iff A).2 <| by
      obtain ⟨R, hR⟩ := exists_isTop A.lowerSk
      exact ⟨_, exists_isTop_lowerOut hR⟩

/-- **Normal forms exist for labels in any category** (Construction 2.48), by moving the labels
into `AsSmall C` and back. -/
theorem exists_isTop' (A : LSTower B n C) : ∃ R : Out A, IsTop R := by
  obtain ⟨R, hR⟩ := exists_isTop.{u, max u₁ v₁} (C := AsSmall.{u + 1} C)
    ⟨A.top, A.tower, A.label ⋙ AsSmall.up⟩
  refine ⟨⟨⟨R.tgt.top, R.tgt.tower, R.tgt.label ⋙ AsSmall.down⟩,
    ⟨R.map.toFun, R.map.isCoarsening, ?_⟩⟩, fun R' => ?_⟩
  · rw [← Functor.assoc, R.map.label]
    rfl
  · obtain ⟨h, eh⟩ := hR ⟨⟨R'.tgt.top, R'.tgt.tower, R'.tgt.label ⋙ AsSmall.up⟩,
      ⟨R'.map.toFun, R'.map.isCoarsening, by rw [← Functor.assoc, R'.map.label]⟩⟩
    refine ⟨⟨h.toFun, h.isCoarsening, ?_⟩, Coarsening.ext fun e => ?_⟩
    · show _ ⋙ (R.tgt.label ⋙ AsSmall.down) = R'.tgt.label
      rw [← Functor.assoc, h.label]
      rfl
    · exact DFunLike.congr_fun (congrArg Coarsening.toFun eh) e

end LSTower

end FCT.Truss
