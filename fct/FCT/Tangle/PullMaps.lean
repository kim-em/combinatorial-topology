module

public import FCT.Tangle.RawGlobular

/-!
# Functoriality of pullbacks of towers

Pullbacks of snoc towers (`STower.pull`) satisfy their universal property up to the strictness of
the encoding: a map of towers over a base map `G ∘ m'` factors through the pullback along `G` by a
map over `m'` (`STower.IsCoarseningOver.lift`).  So labelled coarsenings pull back
(`LSTower.Coarsening.exists_pull`), and iterated pullbacks and pullbacks along the identity are
isomorphic to pullbacks along the composite and to the tower itself (`LSTower.exists_pullComp`,
`LSTower.exists_pullId`).  Wei states these as equalities (TT `ArrowGlobularityPullback.lean`
`pullLabelled_comp`, `pullLabelled_id`); here they are labelled isomorphisms.

## Main declarations

* `STower.IsCoarseningOver W U m f`: `f` is the top map of a ladder of fibrewise coarsenings
  over the base map `m`; over the identity these are the coarsenings (`isCoarseningOver_id_iff`).
* `STower.isCoarseningOver_pullMap`: the top map of a pullback lies over the base map.
* **`STower.IsCoarseningOver.lift`**, the universal property of the pullback.
* `LSTower.Coarsening.exists_pull`, `LSTower.exists_pullComp`, `LSTower.exists_pullId`.
* **`LSTower.IsNormal.pull_of_isLowerOpen`**: pullbacks of normal towers along open maps are
  normal (Wei `TowerPullback.normal_of_open`), by induction through `isNormal_iff_blocks`.
* `LSTower.LocallyRawTrivial.locallyTrivial` and the converse of Lemma 4.15,
  `LSTower.boundaryGlobular_of_boundaryRawGlobular`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁ w

namespace Bundle

variable {X Y : Type*} [PartialOrder X] [PartialOrder Y] (q : Bundle X Y)

/-- Frame order transported between fibres over equal points. -/
lemma fLE_transport {y y' : X} (h : y = y') {a b : {e : Y // q.proj e = y}}
    (hab : (q.fibre y).FLE a b) : (q.fibre y').FLE ⟨a.1, a.2.trans h⟩ ⟨b.1, b.2.trans h⟩ := by
  subst h
  exact hab

/-- Dimensions transported between fibres over equal points. -/
lemma dim_transport {y y' : X} (h : y = y') (a : {e : Y // q.proj e = y}) :
    (q.fibre y').dim ⟨a.1, a.2.trans h⟩ = (q.fibre y).dim a := by
  subst h
  rfl

end Bundle

namespace STower

/-- `f` is the top map of a **coarsening over the base map** `m`: a ladder of maps of bundles over
the maps below, each a fibrewise coarsening. -/
def IsCoarseningOver : {k : ℕ} → {E E' F F' : PartOrd.{u}} → STower E k F → STower E' k F' →
    (E →o E') → (F →o F') → Prop
  | 0, _, _, _, _, base, base, m, f => f = m
  | _ + 1, _, _, _, _, snoc T p, snoc T' p', m, f =>
    ∃ a, IsCoarseningOver T T' m a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ c.IsCoarsening

/-- Over the identity, coarsenings over the base map are the coarsenings. -/
theorem isCoarseningOver_id_iff : ∀ {k : ℕ} {E F F' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E k F'} {f : F →o F'}, T.IsCoarseningOver T' OrderHom.id f ↔ T.IsCoarsening T' f
  | 0, _, _, _, base, base, _ => Iff.rfl
  | _ + 1, _, _, _, snoc _ _, snoc _ _, _ =>
    exists_congr fun _ => and_congr isCoarseningOver_id_iff Iff.rfl

/-- **The top map of a pullback lies over the base map**, fibrewise by `pullFibreIso`. -/
theorem isCoarseningOver_pullMap : ∀ {k : ℕ} {E F E' : PartOrd.{u}} (U : STower E k F)
    (G : E' →o E), (U.pull G).IsCoarseningOver U G (pullMap U G)
  | 0, _, _, _, base, _ => rfl
  | _ + 1, _, _, _, snoc U q, G =>
    ⟨pullMap U G, isCoarseningOver_pullMap U G, Bundle.pullbackFst q (pullMap U G), rfl,
      Bundle.isCoarsening_pullbackFst q _⟩

/-- Coarsenings over base maps compose. -/
theorem IsCoarseningOver.comp : ∀ {k : ℕ} {E E' E'' F F' F'' : PartOrd.{u}} {T : STower E k F}
    {T' : STower E' k F'} {T'' : STower E'' k F''} {m : E →o E'} {m' : E' →o E''} {f : F →o F'}
    {f' : F' →o F''}, T.IsCoarseningOver T' m f → T'.IsCoarseningOver T'' m' f' →
      T.IsCoarseningOver T'' (m'.comp m) (f'.comp f)
  | 0, _, _, _, _, _, _, base, base, base, _, _, _, _, hf, hf' => by
    change _ = _ at hf hf'
    subst hf hf'
    rfl
  | _ + 1, _, _, _, _, _, _, snoc _ _, snoc _ _, snoc _ _, _, _, _, _, hf, hf' => by
    obtain ⟨_, ha, c, hcf, hc⟩ := hf
    obtain ⟨_, hb, d, hdf, hd⟩ := hf'
    subst hcf hdf
    exact ⟨_, ha.comp hb, c.comp d, rfl, hc.comp hd⟩

/-- **The universal property of the pullback**: a coarsening over `m = G ∘ m'` factors through
the top map of the pullback along `G` by a coarsening over `m'`. -/
theorem IsCoarseningOver.lift : ∀ {k : ℕ} {E₁ E F₁ F : PartOrd.{u}} {W : STower E₁ k F₁}
    {U : STower E k F} {m : E₁ →o E} {f : F₁ →o F}, W.IsCoarseningOver U m f →
    ∀ {E' : PartOrd.{u}} (G : E' →o E) (m' : E₁ →o E'), G.comp m' = m →
      ∃ f' : F₁ →o pullTop U G, W.IsCoarseningOver (U.pull G) m' f' ∧ (pullMap U G).comp f' = f
  | 0, _, _, _, _, base, base, _, _, hf, _, _, m', hm => ⟨m', rfl, hm.trans hf.symm⟩
  | _ + 1, _, _, _, _, snoc W p, snoc U q, _, _, hf, _, G, m', hm => by
    obtain ⟨a, ha, c, hcf, hc⟩ := hf
    subst hcf
    obtain ⟨a', ha', haa⟩ := ha.lift G m' hm
    have hpt : ∀ x, pullMap U G (a' x) = a x := fun x => DFunLike.congr_fun haa x
    let f' : _ →o Bundle.PullTotal q (pullMap U G) :=
      ⟨fun e => ⟨(a' (p.proj e), c.toFun e), (hpt _).trans (c.proj_toFun e).symm⟩,
        fun _ _ h => ⟨a'.monotone (p.proj.monotone h), c.toFun.monotone h⟩⟩
    let c' : Bundle.HomOver p (q.pullback (pullMap U G)) a' :=
      ⟨f', fun _ => rfl, fun x _ _ hst => q.fLE_transport (hpt x).symm (c.frame_mono x hst)⟩
    refine ⟨f', ⟨a', ha', c', rfl, fun x => ⟨fun s hs => ?_, fun β => ?_⟩⟩, rfl⟩
    · exact (q.dim_transport (hpt x).symm _).trans ((hc x).1 s hs)
    · obtain ⟨s, hs⟩ := (hc x).2 ⟨β.1.1.2, β.1.2.symm.trans ((congrArg _ β.2).trans (hpt x))⟩
      refine ⟨s, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · exact (congrArg a' s.2).trans β.2.symm
      · exact congrArg Subtype.val hs

end STower

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C] {k : ℕ} {E E' E'' : PartOrd.{u}}

/-- Labels pulled back along monotone maps with the same values agree. -/
lemma comp_label_eq {X W : PartOrd.{u}} {F₁ F₂ : X ⥤ W} (h : ∀ x, F₁.obj x = F₂.obj x)
    (L : W ⥤ C) : F₁ ⋙ L = F₂ ⋙ L := by
  have : F₁ = F₂ := CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _
  rw [this]

/-- **Labelled coarsenings pull back.** -/
theorem Coarsening.exists_pull {A D : LSTower E k C} (c : Coarsening A D) (G : E' →o E) :
    ∃ c' : Coarsening (A.pull G) (D.pull G),
      (STower.pullMap D.tower G).comp c'.toFun = c.toFun.comp (STower.pullMap A.tower G) := by
  obtain ⟨f', hf', he⟩ := ((STower.isCoarseningOver_pullMap A.tower G).comp
    (STower.isCoarseningOver_id_iff.2 c.isCoarsening)).lift G OrderHom.id rfl
  refine ⟨⟨f', STower.isCoarseningOver_id_iff.1 hf', ?_⟩, he⟩
  refine (comp_label_eq (F₁ := f'.monotone.functor ⋙ (STower.pullMap D.tower G).monotone.functor)
    (F₂ := (STower.pullMap A.tower G).monotone.functor ⋙ c.toFun.monotone.functor)
    (fun x => DFunLike.congr_fun he x) D.label).trans ?_
  change (STower.pullMap A.tower G).monotone.functor ⋙ c.toFun.monotone.functor ⋙ D.label = _
  rw [c.label]
  rfl

/-- **Iterated pullbacks are pullbacks along the composite**, up to labelled isomorphism (Wei
`pullLabelled_comp`, an equality). -/
theorem exists_pullComp (A : LSTower E k C) (G : E' →o E) (H : E'' →o E') :
    ∃ c : Coarsening ((A.pull G).pull H) (A.pull (G.comp H)), c.IsIso := by
  obtain ⟨f, hf, hfe⟩ := ((STower.isCoarseningOver_pullMap (A.tower.pull G) H).comp
    (STower.isCoarseningOver_pullMap A.tower G)).lift (G.comp H) OrderHom.id rfl
  obtain ⟨g₁, hg₁, hg₁e⟩ := (STower.isCoarseningOver_pullMap A.tower (G.comp H)).lift G H rfl
  obtain ⟨g, hg, hge⟩ := hg₁.lift H OrderHom.id rfl
  let c : Coarsening ((A.pull G).pull H) (A.pull (G.comp H)) :=
    ⟨f, STower.isCoarseningOver_id_iff.1 hf, comp_label_eq
      (F₁ := f.monotone.functor ⋙ (STower.pullMap A.tower (G.comp H)).monotone.functor)
      (F₂ := (STower.pullMap (A.tower.pull G) H).monotone.functor ⋙
        (STower.pullMap A.tower G).monotone.functor) (fun x => DFunLike.congr_fun hfe x) A.label⟩
  let d : Coarsening (A.pull (G.comp H)) ((A.pull G).pull H) :=
    ⟨g, STower.isCoarseningOver_id_iff.1 hg, comp_label_eq
      (F₁ := g.monotone.functor ⋙ (STower.pullMap (A.tower.pull G) H).monotone.functor ⋙
        (STower.pullMap A.tower G).monotone.functor)
      (F₂ := (STower.pullMap A.tower (G.comp H)).monotone.functor)
      (fun x => (congrArg (STower.pullMap A.tower G) (DFunLike.congr_fun hge x)).trans
        (DFunLike.congr_fun hg₁e x)) A.label⟩
  exact ⟨c, d, Coarsening.eq_id _, Coarsening.eq_id _⟩

/-- **The pullback along the identity is the tower**, up to labelled isomorphism (Wei
`pullLabelled_id`, an equality). -/
theorem exists_pullId (A : LSTower E k C) : ∃ c : Coarsening (A.pull OrderHom.id) A, c.IsIso := by
  obtain ⟨g, hg, hge⟩ := (STower.isCoarseningOver_id_iff.2 (STower.IsCoarsening.id A.tower)).lift
    OrderHom.id OrderHom.id rfl
  let c : Coarsening (A.pull OrderHom.id) A :=
    ⟨STower.pullMap A.tower OrderHom.id,
      STower.isCoarseningOver_id_iff.1 (STower.isCoarseningOver_pullMap A.tower _), rfl⟩
  let d : Coarsening A (A.pull OrderHom.id) :=
    ⟨g, STower.isCoarseningOver_id_iff.1 hg, comp_label_eq
      (F₁ := g.monotone.functor ⋙ (STower.pullMap A.tower OrderHom.id).monotone.functor)
      (F₂ := (OrderHom.id : A.top →o A.top).monotone.functor)
      (fun x => DFunLike.congr_fun hge x) A.label⟩
  exact ⟨c, d, Coarsening.eq_id _, Coarsening.eq_id _⟩

/-! ### Normality along open maps -/

/-- The universe-restricted form of `IsNormal.pull_of_isLowerOpen`. -/
theorem isNormal_pull_of_isLowerOpen_aux : ∀ {k : ℕ} {C : Type (max (u + 1) w)}
    [Category.{max (u + 1) w} C] {E E' : PartOrd.{u}} (A : LSTower E k C) {G : E' →o E},
    IsLowerOpen G → A.IsNormal → (A.pull G).IsNormal
  | 0, _, _, _, _, _, _, _, _ => isTop_refl_zero _
  | k + 1, _, _, _, _, A, G, hG, hA => by
    have hb := (isNormal_iff_blocks A).1 hA
    have hT := hb.1.pull_of_isLowerOpen hG
    have := isNormal_pull_of_isLowerOpen_aux A.lowerSk hG hb.2
    rw [← lowerSk_pull A G hb.1 hT] at this
    exact (isNormal_iff_blocks _).2 ⟨hT, this⟩

/-- **Normality is stable under pullback along open maps** (Wei `TowerPullback.normal_of_open`). -/
theorem IsNormal.pull_of_isLowerOpen {A : LSTower E k C} (hA : A.IsNormal) {G : E' →o E}
    (hG : IsLowerOpen G) : (A.pull G).IsNormal :=
  isNormal_toSmall_iff.1 (isNormal_pull_of_isLowerOpen_aux.{u, max u₁ v₁} A.toSmall hG
    (isNormal_toSmall_iff.2 hA))

/-- **Local raw triviality implies local triviality** (Wei `locallyTrivial_of_locallyRawTrivial`):
the normal form of a constant family is the constant family of the normal form. -/
theorem LocallyRawTrivial.locallyTrivial {U : LSTower E k C} {x y : E} {h : x ≤ y}
    (hr : U.LocallyRawTrivial h) : U.LocallyTrivial h := by
  obtain ⟨F, c, -⟩ := hr
  obtain ⟨N, hN⟩ := exists_isTop' F
  obtain ⟨c', -⟩ := N.map.exists_pull (toPoint arrowPoset.{u})
  exact ⟨⟨_, c.comp c'⟩, (isTop_iff_isNormal_tgt _).2
    ((isNormal_tgt_of_isTop hN).pull_of_isLowerOpen (isLowerOpen_toPoint _)), isConst_const _ _⟩

/-- **Boundary raw globular towers are boundary globular** (Wei
`boundaryGlobular_of_boundaryRawGlobular`). -/
theorem boundaryGlobular_of_boundaryRawGlobular {B : PartOrd.{u}} {N : ℕ} {A : LSTower B N C}
    (hA : A.tower.IsFibOpen) (hr : A.BoundaryRawGlobular hA) : A.BoundaryGlobular hA :=
  fun n k h e _ _ hab => (hr n k h e hab).locallyTrivial

end LSTower

end FCT.Truss
