module

public import FCT.Truss.ZIter
public import FCT.Truss.LabelledBundleCoarsening
public import FCT.Truss.TowerNormalForm

/-!
# Base change of the classifier (PLAN B1, rows TW3, BU6)

The classifier of open labelled towers (`OLTower.cl`, `FCT.Truss.ZIter`) commutes with base
change: for a monotone `G : B' →o B`, the classifier of the pullback of a tower along `G` is the
classifier of the tower precomposed with `G`.

## Main declarations

* `Bundle.pullFibreTrussIso` (from `FCT.Truss.TowerNormalForm`): the fibre of `G^* p` over `x'`
  is the fibre of `p` over `G x'`, as 1-trusses; `pullFibreTrussIso_label`: labels agree
  strictly.
* `Bundle.pullbackLFunctorIso`: **level one**, `(G^* p).toLFunctor (G^* L) ≅ G ⋙ p.toLFunctor L`,
  componentwise `LTBord.isoOfIso` of the fibre isomorphisms; naturality is a computation of cross
  labels, both sides being `L` of the comparison in the total poset of `p`.
* `Tower.pull G`, `Tower.pullTop G`: the pullback of an `n`-tower, level by level (the first
  bundle along `G`, the rest along the second projection of its pulled-back total poset), and the
  map of top total posets.  `OLTower.pull G` pulls back the top label too; openness is preserved
  (`Tower.isOpen_pull`).
* **`OLTower.clPull : cl n (T.pull G) ≅ G ⋙ cl n T`**, by induction on `n`: `toLFunctorIso` of the
  induction hypothesis, `pullbackLFunctorIso`, and the lift into open labelled 1-trusses read in
  `Zig` (`OLTower.liftCompIso`).

* **`OLTowers.pullFunctor G : OLTowers n B C ⥤ OLTowers n B' C`**, base change on concordance
  categories: classify, precompose with `G`, totalize.  `pullFunctorClassifyIso` gives
  `pull_G ⋙ classify ≅ classify ⋙ (G ⋙ -)`.  `pullFunctorObjIso` says that on objects it is
  the pullback `OLTower.pull G`, through `clPull`.
* Coherence: `pullFunctorId : pull_id ≅ 𝟭` and `pullFunctorComp : pull_(G ∘ H) ≅ pull_G ⋙
  pull_H`, obtained from the precomposition isomorphisms `precompId` and `precompComp` by full
  faithfulness of `classify` (`isoOfClassifyIso`).

The tower-level pullbacks `T.pull id` and `(T.pull G).pull H` are not equal to `T` and
`T.pull (G ∘ H)`, so coherence is stated in `OLTowers` (up to invertible concordance), not as
equations between `clPull`s.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u w u₁ v₁

/-! ### Level one -/

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {B' : Type u}
  [PartialOrder B'] {C : Type u₁} [Category.{v₁} C] (p : Bundle B E) (G : B' →o B) (L : E ⥤ C)

/-- The second projection of the pulled-back total poset. -/
def pullSnd : PullTotal p G →o E := ⟨fun z => z.1.2, fun _ _ h => h.2⟩

lemma pullLabel_eq : p.pullLabel G L = (p.pullSnd G).monotone.functor ⋙ L := rfl

lemma pullFibreTrussIso_label (x' : B') :
    (p.pullFibreTrussIso G x').toOrderIso.monotone.functor ⋙ p.fibreLabel L (G x') =
      (p.pullback G).fibreLabel (p.pullLabel G L) x' := rfl

/-- **Base change at level one**: the labelled functor of a pulled-back labelled bundle is the
labelled functor precomposed with the base map. -/
noncomputable def pullbackLFunctorIso :
    (p.pullback G).toLFunctor (p.pullLabel G L) ≅ G.monotone.functor ⋙ p.toLFunctor L :=
  NatIso.ofComponents (fun x' => LTBord.isoOfIso
    (P := ((p.pullback G).toLFunctor (p.pullLabel G L)).obj x')
    (Q := (p.toLFunctor L).obj (G x'))
    (p.pullFibreTrussIso G x') (p.pullFibreTrussIso_label G L x')) <| by
    intro x' y' f
    have hf : x' ≤ y' := leOfHom f
    have h0 : ((p.pullback G).arrowBordism hf).comp (Bordism.ofIso (p.pullFibreTrussIso G y')) =
        (Bordism.ofIso (p.pullFibreTrussIso G x')).comp (p.arrowBordism (G.monotone hf)) := by
      refine Bordism.ext (funext fun a => funext fun c => propext ?_)
      simp only [Bordism.comp_rel]
      constructor
      · rintro ⟨b, hab, hbc⟩
        exact ⟨pullFibreIso G p x' a, le_rfl, hab.2.trans hbc⟩
      · rintro ⟨b, hab, hbc⟩
        refine ⟨(pullFibreIso G p y').symm c, ⟨show a.1.1.1 ≤ y' by have e : a.1.1.1 = x' := a.2; rw [e]; exact hf, ?_⟩, le_rfl⟩
        exact (show a.1.1.2 ≤ b.1 from hab).trans hbc
    have key : HEq (((p.pullback G).arrowLBordism (p.pullLabel G L) hf).comp
          (LBordism.ofIso _ (p.pullFibreTrussIso_label G L y')))
        ((LBordism.ofIso _ (p.pullFibreTrussIso_label G L x')).comp
          (p.arrowLBordism L (G.monotone hf))) := by
      refine LBordism.heq_of_crossLabel h0 fun a c h₁ h₂ => ?_
      have hac : a.1.1.2 ≤ c.1 := by
        obtain ⟨b, hab, hbc⟩ := h₂
        exact (show a.1.1.2 ≤ b.1 from hab).trans hbc
      refine (LBordism.comp_crossLabel _ _ h₁ (b := (pullFibreIso G p y').symm c)
          ⟨show a.1.1.1 ≤ y' by have e : a.1.1.1 = x' := a.2; rw [e]; exact hf, hac⟩
          (le_refl c)).trans ?_
      refine Eq.trans ?_ (LBordism.comp_crossLabel _ _ h₂ (b := pullFibreIso G p x' a) le_rfl
        hac).symm
      erw [arrowLBordism_crossLabel, arrowLBordism_crossLabel, LBordism.ofIso_crossLabel]
      change L.map _ ≫ 𝟙 _ ≫ L.map _ = L.map _ ≫ L.map _
      rw [Category.id_comp]
      exact (fun {a b b' c : E} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c) => by
        rw [← L.map_comp, ← L.map_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')] :
        ∀ {a b b' c : E} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c),
          L.map f ≫ L.map g = L.map f' ≫ L.map g') _ _ _ _
      all_goals exact le_rfl
    exact Sigma.ext h0 key

end Bundle

/-! ### Towers -/

namespace Tower

/-- **The pullback of a tower** along a monotone base map: the first bundle along `G`, the rest
along the second projection of its pulled-back total poset. -/
def pull : {n : ℕ} → {B B' : PartOrd.{u}} → (B' →o B) → Tower n B → Tower n B'
  | 0, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, G, ⟨_, p, t⟩ => ⟨PartOrd.of (Bundle.PullTotal p G), p.pullback G,
      pull (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t⟩

/-- The map of top total posets of a pulled-back tower. -/
def pullTop : {n : ℕ} → {B B' : PartOrd.{u}} → (G : B' →o B) → (t : Tower n B) →
    (pull G t).top →o t.top
  | 0, _, _, G, _ => G
  | _ + 1, _, _, G, ⟨_, p, t⟩ => pullTop (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t

/-- Pullbacks of open towers are open. -/
theorem isOpen_pull : {n : ℕ} → {B B' : PartOrd.{0}} → (G : B' →o B) → (t : Tower n B) →
    t.IsOpen → (pull G t).IsOpen
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, G, ⟨_, p, t⟩, ho =>
    ⟨fun x' => (ho.1 (G x')).of_iso (p.pullFibreTrussIso G x'),
      isOpen_pull (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) t ho.2⟩

end Tower

namespace OLTower

variable {C : Type w} [Category.{w} C]

/-- The pullback of an open labelled tower, with the pulled-back top label. -/
def pull {n : ℕ} {B B' : PartOrd.{0}} (G : B' →o B) (T : OLTower n B C) : OLTower n B' C :=
  ⟨T.tower.pull G, (Tower.pullTop G T.tower).monotone.functor ⋙ T.label,
    Tower.isOpen_pull G T.tower T.isOpen⟩

/-- The lift into open labelled 1-trusses, read in `Zig`, commutes with precomposition. -/
noncomputable def liftCompIso {B B' : Type} [Category B] [Category B'] {D : Type w}
    [Category.{w} D] (Φ : B' ⥤ B) (X : B' ⥤ LTBord.{0} D) (hX : ∀ x, LTBord.isOpen.{0} D (X.obj x))
    (Y : B ⥤ LTBord.{0} D) (hY : ∀ x, LTBord.isOpen.{0} D (Y.obj x)) (φ : X ≅ Φ ⋙ Y) :
    (LTBord.isOpen.{0} D).lift X hX ⋙ Zig.equivalence.inverse ≅
      Φ ⋙ ((LTBord.isOpen.{0} D).lift Y hY ⋙ Zig.equivalence.inverse) :=
  Functor.isoWhiskerRight
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight B').preimageIso
        ((LTBord.isOpen.{0} D).liftCompιIso X hX ≪≫ φ ≪≫
          Functor.isoWhiskerLeft Φ ((LTBord.isOpen.{0} D).liftCompιIso Y hY).symm ≪≫
          (Functor.associator _ _ _).symm)) _ ≪≫
    Functor.associator _ _ _

/-- **The classifier commutes with base change**: `cl (G^* T) ≅ G ⋙ cl T`. -/
noncomputable def clPull : (n : ℕ) → {B B' : PartOrd.{0}} → (G : B' →o B) →
    (T : OLTower n B C) → cl n (T.pull G) ≅ G.monotone.functor ⋙ cl n T
  | 0, _, _, _, _ => Iso.refl _
  | n + 1, _, _, G, ⟨⟨_, p, t⟩, L, ho⟩ =>
    liftCompIso (D := ZIter n C) G.monotone.functor _ _ _ _
      ((p.pullback G).toLFunctorIso (clPull n (B' := PartOrd.of (Bundle.PullTotal p G)) (p.pullSnd G) ⟨t, L, ho.2⟩) ≪≫
        p.pullbackLFunctorIso G (cl n ⟨t, L, ho.2⟩))

end OLTower

/-! ### The induced functor on concordance categories -/

namespace OLTowers

variable {C : Type w} [Category.{w} C] {n : ℕ} {B B' B'' : Type} [PartialOrder B]
  [PartialOrder B'] [PartialOrder B'']

/-- `classify` on open labelled towers is fully faithful. -/
noncomputable def classifyFF : (TrsConc.classify (K₀ := OLTower.classified n B C)
    (K₁ := OLTower.classified n (Cyl B) C)).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- Precomposition with a monotone map, on classifying functors. -/
noncomputable abbrev precomp (G : B' →o B) : (B ⥤ ZIter n C) ⥤ (B' ⥤ ZIter n C) :=
  (Functor.whiskeringLeft _ _ _).obj G.monotone.functor

/-- The pullback of an object of `OLTowers`. -/
def pullObj (G : B' →o B) (T : OLTowers n B C) : OLTowers n B' C :=
  ⟨OLTower.pull (B := PartOrd.of B) (B' := PartOrd.of B') G T.obj⟩

/-- **Base change of open labelled towers as a functor** `OLTowers n B C ⥤ OLTowers n B' C`:
classify, precompose with `G`, totalize.  On objects it is the pullback (`pullFunctorObjIso`). -/
noncomputable def pullFunctor (G : B' →o B) : OLTowers n B C ⥤ OLTowers n B' C :=
  TrsConc.classify ⋙ precomp G ⋙ (OLTowers.equivalence n B' C).inverse

/-- Classification intertwines `pullFunctor G` with precomposition. -/
noncomputable def pullFunctorClassifyIso (G : B' →o B) :
    pullFunctor (n := n) (C := C) G ⋙ TrsConc.classify ≅ TrsConc.classify ⋙ precomp G :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (OLTowers.equivalence n B' C).counitIso) ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightUnitor _)

/-- **On objects, `pullFunctor G` is the pullback of towers**, through `OLTower.clPull`. -/
noncomputable def pullFunctorObjIso (G : B' →o B) (T : OLTowers n B C) :
    (pullFunctor G).obj T ≅ pullObj G T :=
  classifyFF.preimageIso ((pullFunctorClassifyIso G).app T ≪≫
    (OLTower.clPull n (B := PartOrd.of B) (B' := PartOrd.of B') G T.obj).symm)

/-- A functor into `OLTowers n B' C` is determined up to isomorphism by its classification. -/
noncomputable def isoOfClassifyIso {A : Type*} [Category A] {F F' : A ⥤ OLTowers n B' C}
    (e : F ⋙ TrsConc.classify ≅ F' ⋙ TrsConc.classify) : F ≅ F' :=
  ((classifyFF (n := n) (B := B') (C := C)).whiskeringRight A).preimageIso e

/-- Precomposition with the identity is the identity. -/
noncomputable def precompId : precomp (n := n) (C := C) (OrderHom.id : B →o B) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F => NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    erw [Category.comp_id, Category.id_comp]
    exact congrArg F.map (Subsingleton.elim _ _)) fun _ => by
    ext
    erw [Category.comp_id, Category.id_comp]
    rfl

/-- Precomposition with a composite is the composite of precompositions. -/
noncomputable def precompComp (G : B' →o B) (H : B'' →o B') :
    precomp (n := n) (C := C) (G.comp H) ≅ precomp G ⋙ precomp H :=
  NatIso.ofComponents (fun F => NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    erw [Category.comp_id, Category.id_comp]
    exact congrArg F.map (Subsingleton.elim _ _)) fun _ => by
    ext
    erw [Category.comp_id, Category.id_comp]
    rfl

/-- **Coherence for identities**: pulling back along the identity is isomorphic to the identity
functor. -/
noncomputable def pullFunctorId :
    pullFunctor (n := n) (C := C) (OrderHom.id : B →o B) ≅ 𝟭 _ :=
  isoOfClassifyIso (pullFunctorClassifyIso _ ≪≫ Functor.isoWhiskerLeft _ precompId ≪≫
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

/-- **Coherence for composites**: `pull_(G ∘ H) ≅ pull_G ⋙ pull_H`. -/
noncomputable def pullFunctorComp (G : B' →o B) (H : B'' →o B') :
    pullFunctor (n := n) (C := C) (G.comp H) ≅ pullFunctor G ⋙ pullFunctor H :=
  isoOfClassifyIso (pullFunctorClassifyIso _ ≪≫ Functor.isoWhiskerLeft _ (precompComp G H) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullFunctorClassifyIso G).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullFunctorClassifyIso H).symm ≪≫ (Functor.associator _ _ _).symm)

end OLTowers

/-! ### Checks -/

section Checks

open Coord

/-- At height `0` base change is strict. -/
example {B B' : PartOrd.{0}} (G : B' →o B) (T : OLTower 0 B (Fin 2)) :
    OLTower.cl 0 (T.pull G) = G.monotone.functor ⋙ OLTower.cl 0 T := rfl

end Checks

end FCT.Truss
