module

public import FCT.Truss.TowerCoarsening
public import FCT.Truss.LabelledBundleFunctor

/-!
# Top normalisation of labelled towers (Construction 2.41, Lemmas 2.42 and 2.43)

Fix a labelled snoc tower `A = (T, p, L)` of height `n + 1`: a lower tower `T` with top total
poset `E`, a top bundle `p : Bundle E F` and a labelling `L : F ⥤ C`.  Wei's normalisation chapter
(`docs/ReferenceResults.md` row CN6; TN `TopReflection.lean`) normalises `A` in two steps: first
the top bundle over the **fixed** base `E` (Construction 2.41, using the fixed-base normal form of
CN5), then the lower tower.  This file supplies the first step and its two compatibility lemmas.

## Main declarations

Fixed-base lemmas (`Bundle`):

* `Hom.IsNormalising.isNormal_tgt`: the target of a normal form is normal.
* `Hom.isNormalising_of_isNormal`: **a labelled coarsening into a normal target is a normal form.**
* `IsNormal.pullback`: normality is stable under pullback along an open base map (Wei 2.38).
* `isNormal_of_comp_eq_id`: a source whose normal form has a labelled retraction is normal.

Towers (`LSTower`):

* `LSTower.topNF A`, `LSTower.topNormalise A : Coarsening A A.topNF`: **Construction 2.41**, the
  tower coarsening `τ_A = (id, ν_A)` with `ν_A` the fixed-base normal form of the top bundle
  (`Bundle.normalMap`); `LSTower.TopNormal A` (the top bundle is normal) and `topNF_topNormal`.
* `LSTower.exists_comp_topNormalise`: every outgoing coarsening `R : A → W` with top-normal target
  factors uniquely as `τ_A ≫ g`.
* **Lemma 2.42**, `Bundle.isNormalising_comp_pullback`: for a coarsening `A → D` with lower map
  `a` and fixed-base part `c₁ : p → a^* p'`, the composite of `c₁` with the pullback of the normal
  form of `D`'s top is a normal form of `A`'s top: the top normal form commutes with reindexing
  along lower coarsenings.  Its tower form `LSTower.exists_comp_topNormalise_comp`:
  `R ≫ τ_D = τ_A ≫ g` for a unique `g`.
* **Lemma 2.43**, `LSTower.liftCoarsening`: a coarsening `j` of the lower tower together with a
  labelled coarsening of the normal form `ν_A`'s target into `j^* q` lifts to a labelled tower
  coarsening `A → (V, q, M)` over `j`.  `LSTower.exists_lift_of_classifier` is the form with
  labels in `B(C) = LTBord C` (via BU9, `Bundle.ofLFunctor`): a lower coarsening `j` and
  `N : V ⥤ LTBord C` with `j ⋙ N = χ*L` strictly lift to a tower coarsening into
  `(V, ofLFunctor N)`.

## Labels in `B(C)`

`LTBord C` has *all* labelled 1-trusses as objects, so the strict equation `j ⋙ N = χ*L` of
Lemma 2.43 can only hold when the fibres of the two bundles are literally equal; in particular it
cannot express that the normal form of `A` descends along an arbitrary lower coarsening.  The
reflection (`FCT.Truss.TopReflection`) therefore uses the intrinsic form: lower coarsenings
together with a labelled bundle over the target whose pullback is the top normal form.  The
recursion of Construction 2.48 (`FCT.Truss.TowerNormalForm`) instead labels the lower tower in the
strict skeleton of `LTBord C`, where strictly isomorphic labelled 1-trusses are equal.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Fixed-base lemmas -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {E E' E'' : Type u} [PartialOrder E] [PartialOrder E']
  [PartialOrder E''] {C : Type u₁} [Category.{v₁} C] {p : Bundle B E} {p' : Bundle B E'}
  {p'' : Bundle B E''} {L : E ⥤ C} {L' : E' ⥤ C} {L'' : E'' ⥤ C}

lemma Hom.isLabelled_id : (Hom.id p).IsLabelled L L := rfl

lemma Hom.IsLabelled.comp {c : Hom p p'} {d : Hom p' p''} (hc : c.IsLabelled L L')
    (hd : d.IsLabelled L' L'') : (c.comp d).IsLabelled L L'' := by
  unfold IsLabelled at *
  rw [← hc, ← hd, ← Functor.assoc]
  rfl

lemma Hom.IsLabelledCoarsening.comp {c : Hom p p'} {d : Hom p' p''}
    (hc : c.IsLabelledCoarsening L L') (hd : d.IsLabelledCoarsening L' L'') :
    (c.comp d).IsLabelledCoarsening L L'' :=
  ⟨hc.1.comp hd.1, hc.2.comp hd.2⟩

/-- **The target of a normal form is normal.** -/
theorem Hom.IsNormalising.isNormal_tgt {q : Hom p p'} (hq : q.IsNormalising L L') :
    p'.IsNormal L' := by
  refine ⟨⟨Hom.isCoarsening_id, Hom.isLabelled_id⟩, fun D _ pD LD r hr => ?_⟩
  obtain ⟨h, ⟨hh, he⟩, huniq⟩ := hq.2 D pD LD (q.comp r) (hq.1.comp hr)
  refine ⟨h, ⟨hh, fun y => ?_⟩, fun h' ⟨hh', he'⟩ => huniq h' ⟨hh', fun a => he' (q.toFun a)⟩⟩
  obtain ⟨a, rfl⟩ := hq.1.1.surjective y
  exact he a

/-- **A labelled coarsening into a normal target is a normal form.** -/
theorem Hom.isNormalising_of_isNormal {g : Hom p p''} (hg : g.IsLabelledCoarsening L L'')
    (hN : p''.IsNormal L'') : g.IsNormalising L L'' := by
  refine ⟨hg, fun D _ pD LD r hr => ?_⟩
  have hν := p.normalMap_isNormalising L
  obtain ⟨h₁, ⟨hh₁, he₁⟩, -⟩ := hν.2 D pD LD r hr
  obtain ⟨k, ⟨hk, hek⟩, -⟩ := hν.2 _ p'' L'' g hg
  obtain ⟨k', ⟨hk', hek'⟩, -⟩ := hN.2 _ _ _ k hk
  refine ⟨h₁.comp k', ⟨hh₁.comp hk', fun a => ?_⟩, fun h' ⟨_, he'⟩ =>
    Hom.factor_unique hr.1 he' fun a => ?_⟩
  · show k'.toFun (h₁.toFun (r.toFun a)) = g.toFun a
    rw [he₁, ← hek, hek']; rfl
  · show k'.toFun (h₁.toFun (r.toFun a)) = g.toFun a
    rw [he₁, ← hek, hek']; rfl

/-- The pullback of the identity is the identity. -/
lemma Hom.pullback_id {B' : Type u} [PartialOrder B'] (G : B' →o B) :
    (Hom.id p).pullback G = Hom.id (p.pullback G) :=
  Hom.ext fun _ => rfl

/-- **Normality is stable under pullback along an open base map** (Wei 2.38). -/
theorem IsNormal.pullback {B' : Type u} [PartialOrder B'] {G : B' →o B}
    (hG : ∀ (x' : B') (x : B), x ≤ G x' → ∃ y', y' ≤ x' ∧ G y' = x) (h : p.IsNormal L) :
    (p.pullback G).IsNormal (p.pullLabel G L) := by
  have := Hom.IsNormalising.pullback G hG h
  rwa [Hom.pullback_id] at this

/-- A source whose normal form has a labelled retraction is normal. -/
theorem isNormal_of_comp_eq_id {q : Hom p p'} (hq : q.IsNormalising L L') {k : Hom p' p}
    (hk : k.IsLabelledCoarsening L' L) (hkq : ∀ a, k.toFun (q.toFun a) = a) : p.IsNormal L := by
  refine ⟨⟨Hom.isCoarsening_id, Hom.isLabelled_id⟩, fun D _ pD LD r hr => ?_⟩
  obtain ⟨h₁, ⟨hh₁, he₁⟩, -⟩ := hq.2 D pD LD r hr
  refine ⟨h₁.comp k, ⟨hh₁.comp hk, fun a => ?_⟩, fun h' ⟨_, he'⟩ =>
    Hom.factor_unique hr.1 he' fun a => ?_⟩
  · show k.toFun (h₁.toFun (r.toFun a)) = a
    rw [he₁, hkq]
  · show k.toFun (h₁.toFun (r.toFun a)) = a
    rw [he₁, hkq]

/-- The fixed-base normal form of `(p, L)` as a bundle (the target of `normalMap`). -/
noncomputable abbrev NF (p : Bundle B E) (L : E ⥤ C) :
    Bundle B (Bundle.Total (p.quotFunctor _ (closure_isForwardStable (p.nonTriv L)))) :=
  p.quot (p.closure (p.nonTriv L)) (closure_isForwardStable _)

/-- The fixed-base normal form is normal. -/
theorem isNormal_NF (p : Bundle B E) (L : E ⥤ C) : (p.NF L).IsNormal (p.normalLabel L) :=
  (p.normalMap_isNormalising L).isNormal_tgt

/-- A fixed-base map is the identity on `B`-fibres' indices: convert a map over the identity. -/
def HomOver.toHom {F : Type u} [PartialOrder F] {q : Bundle B F} (c : HomOver p q OrderHom.id) :
    Hom p q :=
  ⟨c.toFun, c.proj_toFun, c.frame_mono⟩

@[simp] lemma HomOver.toHom_toFun {F : Type u} [PartialOrder F] {q : Bundle B F}
    (c : HomOver p q OrderHom.id) : c.toHom.toFun = c.toFun := rfl

lemma HomOver.isCoarsening_toHom_iff {F : Type u} [PartialOrder F] {q : Bundle B F}
    (c : HomOver p q OrderHom.id) : c.toHom.IsCoarsening ↔ c.IsCoarsening := Iff.rfl

end Bundle

namespace Bundle

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {C : Type u₁} [Category.{v₁} C] {p : Bundle E F} {q : Bundle E' F'}
  {a : E →o E'} {L : F ⥤ C} {M : F' ⥤ C}

/-- A fixed-base map into the pullback is labelled by the pulled-back labelling iff its composite
with the pullback projection is labelled. -/
lemma isLabelled_pullLabel_iff {c₁ : Hom p (q.pullback a)} :
    c₁.IsLabelled L (q.pullLabel a M) ↔
      ((pullbackFst q a).toFun.comp c₁.toFun).monotone.functor ⋙ M = L := by
  have e : c₁.functor ⋙
      (show Monotone (fun z : PullTotal q a => z.1.2) from fun _ _ h => h.2).functor =
      ((pullbackFst q a).toFun.comp c₁.toFun).monotone.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  unfold Hom.IsLabelled pullLabel
  rw [← Functor.assoc, e]

/-- **Lemma 2.42 (top normal forms commute with reindexing along lower coarsenings).**  Let
`c₁ : p → a^* q` be the fixed-base part of a labelled coarsening of towers with lower map `a`
(`STower.IsCoarsening.factor`).  Then `c₁` followed by the pullback `a^* ν_q` of the normal form
of `(q, M)` is a normal form of `(p, L)`: `ν_p ≅ a^* ν_q ∘ c₁`, by a unique isomorphism under `p`
(`Bundle.Hom.existsUnique_iso_iff`). -/
theorem isNormalising_comp_pullback
    (ha : ∀ (x' : E) (x : E'), x ≤ a x' → ∃ y', y' ≤ x' ∧ a y' = x)
    {c₁ : Hom p (q.pullback a)} (hc₁ : c₁.IsLabelledCoarsening L (q.pullLabel a M)) :
    (c₁.comp ((q.normalMap M).pullback a)).IsNormalising L
      ((q.NF M).pullLabel a (q.normalLabel M)) := by
  have hν := q.normalMap_isNormalising M
  exact Hom.isNormalising_of_isNormal
    (hc₁.comp ⟨hν.1.1.pullback a, hν.1.2.pullback a⟩) ((q.isNormal_NF M).pullback ha)

end Bundle

/-! ### Construction 2.41: the top normaliser of a labelled tower -/

namespace STower

variable {B : PartOrd.{u}}

lemma IsCoarsening.of_unsnoc {n : ℕ} {F F' : PartOrd.{u}} {T : STower B (n + 1) F}
    {T' : STower B (n + 1) F'} {f : F →o F'}
    (h : (snoc T.lower T.topBundle).IsCoarsening T' f) : T.IsCoarsening T' f := by
  cases T; exact h

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- A labelled tower is **top-normal** if its top bundle is normal over the fixed base. -/
def TopNormal (A : LSTower B (n + 1) C) : Prop := A.tower.topBundle.IsNormal A.label

/-- The target `A* = (T, p*, L*)` of the top normaliser. -/
noncomputable def topNF (A : LSTower B (n + 1) C) : LSTower B (n + 1) C where
  top := PartOrd.of (Bundle.Total (A.tower.topBundle.quotFunctor _
    (Bundle.closure_isForwardStable (A.tower.topBundle.nonTriv A.label))))
  tower := .snoc A.tower.lower (A.tower.topBundle.NF A.label)
  label := A.tower.topBundle.normalLabel A.label

/-- **Construction 2.41: the top normaliser** `τ_A = (id, ν_A) : A → A*`, the fixed-base normal
form of the top bundle with the identity on the lower tower. -/
noncomputable def topNormalise (A : LSTower B (n + 1) C) : Coarsening A A.topNF where
  toFun := (A.tower.topBundle.normalMap A.label).toFun
  isCoarsening := STower.IsCoarsening.of_unsnoc <| by
    show (STower.snoc A.tower.lower A.tower.topBundle).IsCoarsening A.topNF.tower
      (A.tower.topBundle.normalMap A.label).toHomOver.toFun
    exact STower.IsCoarsening.append (F' := A.topNF.top) (p' := A.tower.topBundle.NF A.label)
      (STower.IsCoarsening.id A.tower.lower)
      ((Bundle.Hom.isCoarsening_toHomOver_iff _).2
        (A.tower.topBundle.isCoarsening_normalMap A.label))
  label := (A.tower.topBundle.normalMap_isNormalising A.label).1.2

/-- The target of the top normaliser is top-normal. -/
theorem topNF_topNormal (A : LSTower B (n + 1) C) : A.topNF.TopNormal :=
  Bundle.isNormal_NF A.tower.topBundle A.label

/-- **Outgoing coarsenings with top-normal targets factor through the top normaliser**,
uniquely (`Coarsening.cancel`). -/
theorem exists_comp_topNormalise {A : LSTower B (n + 1) C} (R : Out A) (hR : R.tgt.TopNormal) :
    ∃ g : Coarsening A.topNF R.tgt, A.topNormalise.comp g = R.map := by
  obtain ⟨F, T₀, L⟩ := A
  obtain ⟨⟨F', T₀', M⟩, ⟨f, hf, hfL⟩⟩ := R
  cases T₀ with | snoc T p =>
  cases T₀' with | snoc V q =>
  obtain ⟨a, c₁, ha, hc₁, -, -, rfl⟩ := hf.factor
  have hc₁L : c₁.IsLabelled L (q.pullLabel a M) := Bundle.isLabelled_pullLabel_iff.2 hfL
  have hNpb : (q.pullback a).IsNormal (q.pullLabel a M) :=
    Bundle.IsNormal.pullback (fun _ _ h => ha.exists_le_of_le_map h) hR
  obtain ⟨k, ⟨hk, hek⟩, -⟩ := (p.normalMap_isNormalising L).2 _ _ _ c₁ ⟨hc₁, hc₁L⟩
  obtain ⟨k', ⟨hk', hek'⟩, -⟩ := hNpb.2 _ _ _ k hk
  have hcomp : ∀ e, k'.toFun ((p.normalMap L).toFun e) = c₁.toFun e := fun e => by
    rw [← hek, hek']; rfl
  refine ⟨⟨(Bundle.pullbackFst q a).toFun.comp k'.toFun, STower.IsCoarsening.of_factor ha hk'.1,
    ?_⟩, Coarsening.ext fun e => ?_⟩
  · refine Bundle.Hom.descend_unique (p.isCoarsening_normalMap L) ?_
      (p.normalMap_isNormalising L).1.2
    have e : (p.normalMap L).functor ⋙
        ((Bundle.pullbackFst q a).toFun.comp k'.toFun).monotone.functor =
        ((Bundle.pullbackFst q a).toFun.comp c₁.toFun).monotone.functor :=
      CategoryTheory.Functor.ext (fun e => by
        exact congrArg (fun z => z.1.2) (hcomp e)) fun _ _ _ => Subsingleton.elim _ _
    exact (congrArg (· ⋙ M) e).trans hfL
  · show (k'.toFun ((p.normalMap L).toFun e)).1.2 = (c₁.toFun e).1.2
    rw [hcomp]

/-- **Lemma 2.42, tower form.**  For every outgoing coarsening `R : A → D`, the composite
`R ≫ τ_D` factors through `τ_A`. -/
theorem exists_comp_topNormalise_comp {A : LSTower B (n + 1) C} (R : Out A) :
    ∃ g : Coarsening A.topNF R.tgt.topNF, A.topNormalise.comp g = R.map.comp R.tgt.topNormalise :=
  exists_comp_topNormalise ⟨_, R.map.comp R.tgt.topNormalise⟩ (topNF_topNormal _)

/-! ### Lemma 2.43: lifting lower coarsenings -/

section Lift

variable {E F V F'' : PartOrd.{u}} {T : STower B n E} {p : Bundle E F} {L : F ⥤ C}
  {V' : STower B n V} {j : E →o V}

/-- **Lemma 2.43 (lifting).**  A coarsening `j : T → V'` of the lower tower and a labelled
coarsening `k` of the top normal form `p*` into `j^* q` lift to a labelled tower coarsening
`(T, p, L) → (V', q, M)`, whose top map is `π ∘ k ∘ ν`, lying over `j`. -/
noncomputable def liftCoarsening (hj : T.IsCoarsening V' j) {q : Bundle V F''} {M : F'' ⥤ C}
    (k : Bundle.Hom (p.NF L) (q.pullback j))
    (hk : k.IsLabelledCoarsening (p.normalLabel L) (q.pullLabel j M)) :
    Coarsening ⟨F, .snoc T p, L⟩ ⟨F'', .snoc V' q, M⟩ where
  toFun := (Bundle.pullbackFst q j).toFun.comp ((p.normalMap L).comp k).toFun
  isCoarsening := STower.IsCoarsening.of_factor hj ((p.isCoarsening_normalMap L).comp hk.1)
  label := Bundle.isLabelled_pullLabel_iff.1 ((p.normalMap_isNormalising L).1.2.comp hk.2)

lemma liftCoarsening_proj (hj : T.IsCoarsening V' j) {q : Bundle V F''} {M : F'' ⥤ C}
    (k : Bundle.Hom (p.NF L) (q.pullback j))
    (hk : k.IsLabelledCoarsening (p.normalLabel L) (q.pullLabel j M)) (e : F) :
    q.proj ((liftCoarsening hj k hk).toFun e) = j (p.proj e) :=
  ((Bundle.pullbackFst q j).proj_toFun _).trans
    (congrArg j (((p.normalMap L).comp k).proj_toFun e))

/-- `τ_A` followed by the lift is the lift: the lift factors through the top normaliser. -/
lemma topNormalise_comp_lift (hj : T.IsCoarsening V' j) {q : Bundle V F''} {M : F'' ⥤ C}
    (k : Bundle.Hom (p.NF L) (q.pullback j))
    (hk : k.IsLabelledCoarsening (p.normalLabel L) (q.pullLabel j M)) :
    ∃ g : Coarsening (LSTower.topNF ⟨F, .snoc T p, L⟩) ⟨F'', .snoc V' q, M⟩,
      (LSTower.topNormalise ⟨F, .snoc T p, L⟩).comp g = liftCoarsening hj k hk :=
  ⟨⟨(Bundle.pullbackFst q j).toFun.comp k.toFun, STower.IsCoarsening.of_factor hj hk.1,
    Bundle.isLabelled_pullLabel_iff.1 hk.2⟩, Coarsening.ext fun _ => rfl⟩

end Lift

end LSTower

/-! ### Lemma 2.43 with labels in `B(C) = LTBord C` -/

namespace Bundle

variable {E V X : Type u} [PartialOrder E] [PartialOrder V] [PartialOrder X]
  {C : Type u₁} [Category.{v₁} C]

/-- The total poset of `j ⋙ N` maps into the pullback along `j` of the total poset of `N`. -/
noncomputable def classifierPullback (j : E →o V) (N : V ⥤ LTBord.{u} C) :
    Hom (ofLFunctor (j.monotone.functor ⋙ N)) ((ofLFunctor N).pullback j) where
  toFun := ⟨fun e => ⟨(e.base, ⟨j e.base, e.pt⟩), rfl⟩,
    fun _ _ h => ⟨h.1, j.monotone h.1, h.2⟩⟩
  proj_toFun _ := rfl
  frame_mono x s t h := by
    rcases s with ⟨⟨x₁, a⟩, rfl⟩
    rcases t with ⟨⟨x₂, b⟩, hb⟩
    change x₂ = x₁ at hb
    subst hb
    exact h

theorem isCoarsening_classifierPullback (j : E →o V) (N : V ⥤ LTBord.{u} C) :
    (classifierPullback j N).IsCoarsening := by
  rw [Hom.isCoarsening_iff]
  refine ⟨fun z => ?_, fun e he => he⟩
  obtain ⟨⟨x, ⟨y, b⟩⟩, hy⟩ := z
  obtain rfl : j x = y := hy
  exact ⟨⟨x, b⟩, rfl⟩

theorem isLabelled_classifierPullback (j : E →o V) (N : V ⥤ LTBord.{u} C) :
    (classifierPullback j N).IsLabelled (ofLFunctorLabel (j.monotone.functor ⋙ N))
      ((ofLFunctor N).pullLabel j (ofLFunctorLabel N)) :=
  rfl

/-- `classifierPullback` transported along an equation `j ⋙ N = χ`. -/
noncomputable def classifierPullback' {j : E →o V} {N : V ⥤ LTBord.{u} C}
    {χ : E ⥤ LTBord.{u} C} (h : j.monotone.functor ⋙ N = χ) :
    Hom (ofLFunctor χ) ((ofLFunctor N).pullback j) := by
  subst h; exact classifierPullback j N

theorem isLabelledCoarsening_classifierPullback' {j : E →o V} {N : V ⥤ LTBord.{u} C}
    {χ : E ⥤ LTBord.{u} C} (h : j.monotone.functor ⋙ N = χ) :
    (classifierPullback' h).IsLabelledCoarsening (ofLFunctorLabel χ)
      ((ofLFunctor N).pullLabel j (ofLFunctorLabel N)) := by
  subst h
  exact ⟨isCoarsening_classifierPullback j N, isLabelled_classifierPullback j N⟩

lemma fibreIso_totalIso (p : Bundle E X) {e : X} {x : E} (h : p.proj e = x) :
    fibreIso p.toFunctor x ⟨p.totalIso e, h⟩ = (⟨e, h⟩ : {e : X // p.proj e = x}) := by
  subst h; rfl

/-- `totalIso` as a fixed-base bundle map `p → ofFunctor p.toFunctor`. -/
noncomputable def totalHom (p : Bundle E X) : Hom p (ofFunctor p.toFunctor) where
  toFun := p.totalIso.toOrderEmbedding.toOrderHom
  proj_toFun _ := rfl
  frame_mono x s t h := by
    rcases s with ⟨e, rfl⟩
    rcases t with ⟨e', he'⟩
    exact (congrArg₂ (p.fibre (p.proj e)).FLE (fibreIso_totalIso p (e := e) rfl)
      (fibreIso_totalIso p he')).mpr h

theorem isLabelledCoarsening_totalHom (p : Bundle E X) (L : X ⥤ C) :
    p.totalHom.IsLabelledCoarsening L (ofLFunctorLabel (p.toLFunctor L)) :=
  ⟨(Hom.isCoarsening_iff _).2 ⟨p.totalIso.surjective, fun _ he => he⟩, totalIso_label p L⟩

end Bundle

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]
  {E F V : PartOrd.{u}} {T : STower B n E} {p : Bundle E F} {L : F ⥤ C}
  {V' : STower B n V} {j : E →o V}

/-- **Lemma 2.43 with labels in `B(C)`.**  Let `χ*L = (p*).toLFunctor L* : E ⥤ LTBord C` classify
the top normal form of `A = (T, p, L)`.  A coarsening `j : T → V'` of the lower tower and a functor
`N : V ⥤ LTBord C` with `j ⋙ N = χ*L` lift to a labelled tower coarsening of `A` into
`(V', ofLFunctor N, ofLFunctorLabel N)` lying over `j`. -/
theorem exists_lift_of_classifier (hj : T.IsCoarsening V' j) (N : V ⥤ LTBord.{u} C)
    (h : j.monotone.functor ⋙ N = (p.NF L).toLFunctor (p.normalLabel L)) :
    ∃ g : Coarsening ⟨F, .snoc T p, L⟩
        ⟨PartOrd.of (Bundle.Total (N ⋙ LTBord.forget)), .snoc V' (Bundle.ofLFunctor N),
          Bundle.ofLFunctorLabel N⟩,
      ∀ e, (Bundle.ofLFunctor N).proj (g.toFun e) = j (p.proj e) :=
  ⟨liftCoarsening hj ((p.NF L).totalHom.comp (Bundle.classifierPullback' h))
      (((p.NF L).isLabelledCoarsening_totalHom _).comp
        (Bundle.isLabelledCoarsening_classifierPullback' h)),
    liftCoarsening_proj (F'' := PartOrd.of (Bundle.Total (N ⋙ LTBord.forget)))
      (q := Bundle.ofLFunctor N) (M := Bundle.ofLFunctorLabel N) hj _ _⟩

end LSTower

end FCT.Truss
