module

public import FCT.Geometry.FaceMaps

/-!
# Regular block sets and the nerve of a framed regular cell complex

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §2.3 (block sets) and Thm 3.3.

* `IsRegularPsh`, `IsFinGenPsh`, `RegPsh`: **regular** presheaves (all faces of an element along
  distinct maps are distinct, DD Def 2.239) that are **finitely generated**
  (every element is a face of one of finitely many), and their full subcategory.
  `RegPsh.equivalence`: an equivalence of shape categories induces one of these.
* `FrCellComplex.IsFaceMap`: final-vector maps injective on every closed cell.  `FaceCplx n` is the
  category of `n`-framed regular cell complexes with these maps, `FaceCell n` its full subcategory
  of framed regular cells.
* `ClTruss.FaceBlock n`: `n`-truss blocks over a point with their face maps, the injective singular
  maps (DD's injective subcategory of blocks).  **`ClTruss.faceBlockEquivalence`**:
  `FaceBlock n ≌ FaceCell n`, by the proframed complex translation functor.
* **`BlockSet n`**: `n`-truss block sets, presheaves on `FaceBlock n` (DD Def 2.233).  **`RegBlockSet n`**: the full subcategory of regular, finitely generated block
  sets.  `regBlockCellEquivalence`: these are equivalent to regular finitely generated
  presheaves on framed regular cells and face maps.
* **`FaceCplx.nerve`**: the nerve of a framed regular cell complex, the presheaf of its face maps
  from framed regular cells, regular and finitely generated (**`FaceCplx.regNerve`**), and fully
  faithful (`FaceCplx.fullyFaithfulRegNerve`).

Finite generation is added to DD's definition: DD's framed regular cell complexes are finite, and
a regular block set with infinitely many blocks is not the nerve of one.
-/

@[expose] public section

noncomputable section

universe w u v₁ v₂ u₁ u₂

open Set CategoryTheory Opposite

namespace FCT.Geometry

/-! ### Regular finitely generated presheaves -/

section Presheaf

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]

/-- A presheaf is **regular** when the faces of each element along distinct maps are distinct. -/
def IsRegularPsh (X : 𝒞ᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃B D : 𝒞⦄ (b : X.obj (op B)), Function.Injective fun F : D ⟶ B => X.map F.op b

/-- A presheaf is **finitely generated** when every element is a face of one of finitely many
elements. -/
def IsFinGenPsh (X : 𝒞ᵒᵖ ⥤ Type w) : Prop :=
  ∃ (k : ℕ) (B : Fin k → 𝒞) (b : ∀ i, X.obj (op (B i))),
    ∀ (D : 𝒞) (d : X.obj (op D)), ∃ i, ∃ F : D ⟶ B i, X.map F.op (b i) = d

lemma IsRegularPsh.comp {X : 𝒟ᵒᵖ ⥤ Type w} (hX : IsRegularPsh X) (G : 𝒞 ⥤ 𝒟) [G.Faithful] :
    IsRegularPsh (G.op ⋙ X) :=
  fun _ _ b _ _ h => G.map_injective (hX (B := G.obj _) (D := G.obj _) b h)

lemma IsFinGenPsh.comp {X : 𝒟ᵒᵖ ⥤ Type w} (hX : IsFinGenPsh X) (e : 𝒞 ≌ 𝒟) :
    IsFinGenPsh (e.functor.op ⋙ X) := by
  obtain ⟨k, B, b, hb⟩ := hX
  refine ⟨k, fun i => e.inverse.obj (B i), fun i => X.map (e.counitIso.hom.app (B i)).op (b i),
    fun D d => ?_⟩
  obtain ⟨i, F, hF⟩ := hb (e.functor.obj D) d
  refine ⟨i, e.functor.preimage (F ≫ e.counitIso.inv.app (B i)), ?_⟩
  change X.map (e.functor.map (e.functor.preimage _)).op (X.map _ (b i)) = d
  rw [Functor.map_preimage, op_comp, ← Functor.map_comp_apply, ← Category.assoc, ← op_comp,
    Iso.inv_hom_id_app]
  simpa using hF

/-- **Regular finitely generated presheaves**, a full subcategory of presheaves. -/
abbrev RegPsh (𝒞 : Type u₁) [Category.{v₁} 𝒞] : Type _ :=
  ObjectProperty.FullSubcategory fun X : 𝒞ᵒᵖ ⥤ Type w => IsRegularPsh X ∧ IsFinGenPsh X

/-- Restriction of regular finitely generated presheaves along an equivalence. -/
def RegPsh.restrict (e : 𝒞 ≌ 𝒟) : RegPsh.{w} 𝒟 ⥤ RegPsh.{w} 𝒞 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ e.symm.op.congrLeft.functor) fun X =>
    ⟨X.property.1.comp e.functor, X.property.2.comp e⟩

instance (e : 𝒞 ≌ 𝒟) : (RegPsh.restrict.{w} e).Full :=
  Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)

instance (e : 𝒞 ≌ 𝒟) : (RegPsh.restrict.{w} e).Faithful :=
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)

instance (e : 𝒞 ≌ 𝒟) : (RegPsh.restrict.{w} e).EssSurj where
  mem_essImage Y := by
    refine ⟨⟨e.symm.op.congrLeft.inverse.obj Y.obj,
      Y.property.1.comp e.inverse, Y.property.2.comp e.symm⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact e.symm.op.congrLeft.counitIso.app Y.obj

instance (e : 𝒞 ≌ 𝒟) : (RegPsh.restrict.{w} e).IsEquivalence where

/-- **Equivalent shapes have equivalent regular finitely generated presheaves.** -/
def RegPsh.equivalence (e : 𝒞 ≌ 𝒟) : RegPsh.{w} 𝒟 ≌ RegPsh.{w} 𝒞 :=
  (RegPsh.restrict e).asEquivalence

end Presheaf

/-! ### Closed subcells -/

namespace FrCellComplex

variable {n : ℕ} (C : FrCellComplex.{u} n)

lemma isCellularMap_val (c : C.X) : IsCellularMap (Subtype.val : (C.subcell c).X → C.X) := by
  refine ⟨fun _ _ h => h, fun y => ?_⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, y.2.trans hz⟩, hz, rfl⟩

/-- **Final frame vectors of a closed subcell are final frame vectors of the complex.** -/
lemma isFinalVec_subcell_iff (c : C.X) {x a b : (C.subcell c).X}
    (h : (C.subcell c).K.IsSimplex ![a, b]) :
    (C.subcell c).IsFinalVec x h ↔ C.IsFinalVec x.1 (OrdComplex.isSimplex_induce_pair.1 h) := by
  have hl : (C.subcell c).F.lab h = C.F.lab (OrdComplex.isSimplex_induce_pair.1 h) :=
    Framing.lab_induce _ _ h _
  constructor
  · rintro ⟨hab, hxa, hxb, hmax⟩
    refine ⟨hab.imp (congrArg Subtype.val) (congrArg Subtype.val), hxa, hxb,
      fun c' d' h' hc hd => ?_⟩
    have h'' : (C.subcell c).K.IsSimplex ![⟨c', x.2.trans hc⟩, ⟨d', x.2.trans hd⟩] :=
      OrdComplex.isSimplex_induce_pair.2 h'
    have := hmax h'' hc hd
    rwa [hl, show (C.subcell c).F.lab h'' = C.F.lab h' from Framing.lab_induce _ _ h'' _] at this
  · rintro ⟨hab, hxa, hxb, hmax⟩
    refine ⟨hab.imp Subtype.ext Subtype.ext, hxa, hxb, fun c' d' h' hc hd => ?_⟩
    rw [hl, show (C.subcell c).F.lab h' = C.F.lab (OrdComplex.isSimplex_induce_pair.1 h') from
      Framing.lab_induce _ _ h' _]
    exact hmax _ hc hd

/-- **The inclusion of a closed subcell is a final-vector map.** -/
theorem isFinalVecMap_val (c : C.X) :
    IsFinalVecMap (C := C.subcell c) (D := C) Subtype.val :=
  ⟨C.isCellularMap_val c, fun _ => Or.inr fun _ _ h hx =>
    ⟨_, (C.isFinalVec_subcell_iff c h).1 hx, (Framing.lab_induce _ _ h _).symm⟩⟩

/-- **The corestriction of a final-vector map to a closed subcell is a final-vector map.** -/
theorem isFinalVecMap_corestrict {A : FrCellComplex.{u} n} {g : A.X → C.X} (hg : IsFinalVecMap g)
    {c : C.X} (hc : ∀ a, c ≤ g a) :
    IsFinalVecMap (C := A) (D := C.subcell c) fun a => ⟨g a, hc a⟩ := by
  refine ⟨⟨fun _ _ h => hg.1.1 h, fun y => ?_⟩, fun x => ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hg.1.1 hw
    · intro hz
      obtain ⟨w, hw, e⟩ := (hg.1.2 y).symm.subset (show z.1 ∈ Ici (g y) from hz)
      exact ⟨w, hw, Subtype.ext e⟩
  · rcases hg.2 x with h | h
    · exact Or.inl fun a b hab hx => Subtype.ext (h hab hx)
    · refine Or.inr fun a b hab hx => ?_
      obtain ⟨h', hax, hl⟩ := h hab hx
      have h'' : (C.subcell c).K.IsSimplex ![⟨g a, hc a⟩, ⟨g b, hc b⟩] :=
        OrdComplex.isSimplex_induce_pair.2 h'
      exact ⟨h'', (C.isFinalVec_subcell_iff c h'').2 hax,
        (Framing.lab_induce _ _ h'' h').trans hl⟩

/-! ### Face maps -/

variable {C} {D E : FrCellComplex.{u} n}

/-- A **face map** of framed regular cell complexes: a final-vector map injective on every closed cell,
so that it maps every closed cell isomorphically onto a closed cell. -/
def IsFaceMap (f : C.X → D.X) : Prop := IsFinalVecMap f ∧ ∀ x, InjOn f (Ici x)

lemma isFaceMap_id : IsFaceMap (C := C) (D := C) id :=
  ⟨isFinalVecMap_id, fun _ => injOn_id _⟩

lemma IsFaceMap.comp {f : C.X → D.X} {g : D.X → E.X} (hf : IsFaceMap f) (hg : IsFaceMap g) :
    IsFaceMap (g ∘ f) :=
  ⟨hf.1.comp hg.1, fun x _ ha _ hb e =>
    hf.2 x ha hb (hg.2 (f x) (hf.1.1.1 ha) (hf.1.1.1 hb) e)⟩

lemma IsFaceMap.injective (hC : C.IsCell) {f : C.X → D.X} (hf : IsFaceMap f) :
    Function.Injective f := by
  obtain ⟨x₀, hx₀⟩ := hC
  exact fun a b e => hf.2 x₀ (hx₀ a) (hx₀ b) e

lemma isFaceMap_of_injective {f : C.X → D.X} (hf : IsFinalVecMap f) (hinj : Function.Injective f) :
    IsFaceMap f :=
  ⟨hf, fun _ => hinj.injOn⟩

lemma isFaceMap_val (c : C.X) : IsFaceMap (C := C.subcell c) (D := C) Subtype.val :=
  isFaceMap_of_injective (C.isFinalVecMap_val c) Subtype.val_injective

end FrCellComplex

/-! ### Framed regular cell complexes and cells with face maps -/

/-- **`n`-framed regular cell complexes with face maps.** -/
structure FaceCplx (n : ℕ) : Type (u + 1) where
  /-- The framed regular cell complex. -/
  toCplx : FrCellComplex.{u} n

namespace FaceCplx

variable {n : ℕ}

instance : Category (FaceCplx.{u} n) where
  Hom C D := {f : C.toCplx.X → D.toCplx.X //
    FrCellComplex.IsFaceMap (C := C.toCplx) (D := D.toCplx) f}
  id _ := ⟨id, FrCellComplex.isFaceMap_id⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp g.2⟩

@[ext] lemma hom_ext {C D : FaceCplx.{u} n} {f g : C ⟶ D} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

@[simp] lemma comp_val {C D E : FaceCplx.{u} n} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).1 = g.1 ∘ f.1 := rfl

@[simp] lemma id_val (C : FaceCplx.{u} n) : (𝟙 C : C ⟶ C).1 = id := rfl

end FaceCplx

/-- **Framed regular cells with face maps**, a full subcategory. -/
abbrev FaceCell (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun C : FaceCplx.{u} n => C.toCplx.IsCell

namespace FaceCplx

variable {n : ℕ} (C : FaceCplx.{u} n)

/-- The closed cell of `x`, as a framed regular cell. -/
def cell (x : C.toCplx.X) : FaceCell.{u} n :=
  ⟨⟨C.toCplx.subcell x⟩, ⟨_, C.toCplx.subcell_bot x⟩⟩

/-- The bottom of the closed cell of `x`. -/
def cellBot (x : C.toCplx.X) : (C.cell x).obj.toCplx.X := ⟨x, le_rfl⟩

/-- The inclusion of the closed cell of `x`. -/
def incl (x : C.toCplx.X) : (C.cell x).obj ⟶ C :=
  ⟨Subtype.val, C.toCplx.isFaceMap_val x⟩

variable {C}

/-- The corestriction of a face map out of a cell to the closed cell of a lower bound of its
image. -/
def corestrict {B : FaceCell.{u} n} (φ : B.obj ⟶ C) (c : C.toCplx.X) (hc : ∀ y, c ≤ φ.1 y) :
    B ⟶ C.cell c :=
  ObjectProperty.homMk ⟨fun y => ⟨φ.1 y, hc y⟩, FrCellComplex.isFaceMap_of_injective
    (C.toCplx.isFinalVecMap_corestrict φ.2.1 hc)
    fun _ _ e => φ.2.injective B.property (congrArg Subtype.val e)⟩

lemma corestrict_comp_incl {B : FaceCell.{u} n} (φ : B.obj ⟶ C) (c : C.toCplx.X)
    (hc : ∀ y, c ≤ φ.1 y) : (corestrict φ c hc).hom ≫ C.incl c = φ := rfl

end FaceCplx

/-! ### Truss blocks with face maps -/

namespace ClTruss

/-- **`n`-truss blocks over a point with their face maps**, the injective singular maps (DD's
injective subcategory of blocks). -/
structure FaceBlock (n : ℕ) : Type (u + 1) where
  /-- The closed truss. -/
  toTruss : ClTruss.{u} n
  bot : ∃ x : toTruss.F, ∀ y, x ≤ y

namespace FaceBlock

variable {n : ℕ}

instance : Category (FaceBlock.{u} n) where
  Hom X Y := {f : X.toTruss.F →o Y.toTruss.F //
    X.toTruss.T.IsSingMap Y.toTruss.T f ∧ Function.Injective f}
  id X := ⟨OrderHom.id, FCT.Truss.STower.IsSingMap.id _, Function.injective_id⟩
  comp f g := ⟨g.1.comp f.1, f.2.1.comp g.2.1, g.2.2.comp f.2.2⟩

end FaceBlock

/-- **The proframed complex translation functor on blocks and face maps.** -/
def faceGradCell (n : ℕ) : FaceBlock.{u} n ⥤ FaceCell.{u} n where
  obj X := ⟨⟨(gradCell n).obj X.toTruss⟩, X.bot⟩
  map {X Y} f := ObjectProperty.homMk ⟨f.1, FrCellComplex.isFaceMap_of_injective
    (f.2.1.isFinalVecMap X.toTruss.closed Y.toTruss.closed) f.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : ℕ) : (faceGradCell.{u} n).Faithful where
  map_injective {X Y} _ _ h := Subtype.ext (OrderHom.ext _ _
    (congrArg (fun φ : (faceGradCell n).obj X ⟶ (faceGradCell n).obj Y => φ.hom.1) h))

instance (n : ℕ) : (faceGradCell.{u} n).Full where
  map_surjective {X Y} φ :=
    ⟨⟨⟨φ.hom.1, φ.hom.2.1.1.1⟩, FCT.Truss.STower.isSingMap_of_isFinalVecMap X.toTruss.T Y.toTruss.T
      X.toTruss.closed Y.toTruss.closed φ.hom.2.1, φ.hom.2.injective ((faceGradCell n).obj X).property⟩, rfl⟩

instance (n : ℕ) : (faceGradCell.{u} n).EssSurj where
  mem_essImage C := by
    obtain ⟨X, hX, ⟨e⟩⟩ := FrCellComplex.exists_iso_gradCell C.obj.toCplx C.property
    have hinj : Function.Injective e.hom.1 := Function.LeftInverse.injective (g := e.inv.1)
      fun x => congrFun (congrArg Subtype.val e.hom_inv_id) x
    have hinj' : Function.Injective e.inv.1 := Function.LeftInverse.injective (g := e.hom.1)
      fun x => congrFun (congrArg Subtype.val e.inv_hom_id) x
    refine ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact
      { hom := ⟨e.hom.1, FrCellComplex.isFaceMap_of_injective e.hom.2 hinj⟩
        inv := ⟨e.inv.1, FrCellComplex.isFaceMap_of_injective e.inv.2 hinj'⟩
        hom_inv_id := FaceCplx.hom_ext fun x => congrFun (congrArg Subtype.val e.hom_inv_id) x
        inv_hom_id := FaceCplx.hom_ext fun x => congrFun (congrArg Subtype.val e.inv_hom_id) x }

instance (n : ℕ) : (faceGradCell.{u} n).IsEquivalence where

/-- **Truss blocks and framed regular cells, with face maps** (DD Thm 3.1 on face maps). -/
def faceBlockEquivalence (n : ℕ) : FaceBlock.{u} n ≌ FaceCell.{u} n :=
  (faceGradCell n).asEquivalence

end ClTruss

/-! ### Block sets -/

/-- **`n`-truss block sets** (DD Def 2.233 sets): presheaves of sets on `n`-truss
blocks and their face maps. -/
abbrev BlockSet (n : ℕ) : Type (u + 1) := (ClTruss.FaceBlock.{u} n)ᵒᵖ ⥤ Type u

/-- **Regular block sets** (DD Def 2.239, with finite generation): the
faces of each block along distinct face maps are distinct, and every block is a face of one of
finitely many. -/
abbrev RegBlockSet (n : ℕ) : Type (u + 1) := RegPsh.{u} (ClTruss.FaceBlock.{u} n)

/-- Regular finitely generated presheaves on framed regular cells and face maps. -/
abbrev RegCellPsh (n : ℕ) : Type (u + 1) := RegPsh.{u} (FaceCell.{u} n)

/-- **Regular block sets are regular presheaves on framed regular cells.** -/
def regBlockCellEquivalence (n : ℕ) : RegBlockSet.{u} n ≌ RegCellPsh.{u} n :=
  (RegPsh.equivalence (ClTruss.faceBlockEquivalence n)).symm

/-! ### The nerve of a framed regular cell complex -/

namespace FaceCplx

variable {n : ℕ}

/-- **The nerve of a framed regular cell complex**: the presheaf of face maps from framed regular
cells. -/
def nerve (n : ℕ) : FaceCplx.{u} n ⥤ (FaceCell.{u} n)ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _).op

lemma nerve_map_apply (C : FaceCplx.{u} n) {B B' : FaceCell.{u} n} (G : B' ⟶ B)
    (φ : B.obj ⟶ C) : ((nerve n).obj C).map G.op φ = G.hom ≫ φ := rfl

lemma nerve_app_apply {C D : FaceCplx.{u} n} (f : C ⟶ D) (B : FaceCell.{u} n)
    (φ : B.obj ⟶ C) : ((nerve n).map f).app (op B) φ = φ ≫ f := rfl

/-- **The nerve is regular.** -/
theorem isRegularPsh_nerve (C : FaceCplx.{u} n) : IsRegularPsh ((nerve n).obj C) := by
  intro B D φ F F' h
  have h' : (F.hom ≫ φ).1 = (F'.hom ≫ φ).1 := congrArg Subtype.val h
  refine ObjectProperty.hom_ext _ (Subtype.ext (funext fun y => φ.2.injective B.property ?_))
  exact congrFun h' y

/-- **The nerve is finitely generated**, by the closed cells. -/
theorem isFinGenPsh_nerve (C : FaceCplx.{u} n) : IsFinGenPsh ((nerve n).obj C) := by
  let e := Finite.equivFin C.toCplx.X
  refine ⟨_, fun i => C.cell (e.symm i), fun i => C.incl (e.symm i), fun B φ => ?_⟩
  obtain ⟨b₀, hb₀⟩ := B.property
  refine ⟨e (φ.1 b₀), corestrict φ (e.symm (e (φ.1 b₀)))
    (fun y => (e.symm_apply_apply _).symm ▸ φ.2.1.1.1 (hb₀ y)), ?_⟩
  rfl

/-- **The regular nerve** of a framed regular cell complex. -/
def regNerve (n : ℕ) : FaceCplx.{u} n ⥤ RegCellPsh.{u} n :=
  ObjectProperty.lift _ (nerve n) fun C => ⟨isRegularPsh_nerve C, isFinGenPsh_nerve C⟩

instance (n : ℕ) : (regNerve.{u} n).Faithful where
  map_injective {C D} f g h := by
    ext x
    have := congrArg (fun η : (regNerve n).obj C ⟶ (regNerve n).obj D =>
      ((η.hom.app (op (C.cell x))) (C.incl x)).1 (C.cellBot x)) h
    exact this

/-- The face map of complexes underlying a map of nerves, evaluated on the closed cells. -/
def ofNerve {C D : FaceCplx.{u} n} (η : (nerve n).obj C ⟶ (nerve n).obj D) :
    C.toCplx.X → D.toCplx.X :=
  fun x => ((η.app (op (C.cell x))) (C.incl x)).1 (C.cellBot x)

/-- **A map of nerves acts by composition with its underlying map.** -/
lemma app_apply_ofNerve {C D : FaceCplx.{u} n} (η : (nerve n).obj C ⟶ (nerve n).obj D)
    (B : FaceCell.{u} n) (φ : B.obj ⟶ C) (y : B.obj.toCplx.X) :
    ((η.app (op B)) φ).1 y = ofNerve η (φ.1 y) := by
  let ιy : B.obj.cell y ⟶ B := ObjectProperty.homMk (B.obj.incl y)
  have hy : ∀ z, φ.1 y ≤ (ιy.hom ≫ φ).1 z := fun z => φ.2.1.1.1 z.2
  let θ := corestrict (ιy.hom ≫ φ) (φ.1 y) hy
  have h₁ : η.app (op (B.obj.cell y)) (ιy.hom ≫ φ) = ιy.hom ≫ η.app (op B) φ :=
    NatTrans.naturality_apply η ιy.op φ
  have h₂ : η.app (op (B.obj.cell y)) (θ.hom ≫ C.incl (φ.1 y)) =
      θ.hom ≫ η.app (op (C.cell (φ.1 y))) (C.incl (φ.1 y)) :=
    NatTrans.naturality_apply η θ.op (C.incl (φ.1 y))
  exact (congrArg (fun ψ : (B.obj.cell y).obj ⟶ D => ψ.1 (B.obj.cellBot y))
    (h₁.symm.trans h₂) :)

/-- **The underlying map of a map of nerves is a face map.** -/
theorem isFaceMap_ofNerve {C D : FaceCplx.{u} n} (η : (nerve n).obj C ⟶ (nerve n).obj D) :
    FrCellComplex.IsFaceMap (C := C.toCplx) (D := D.toCplx) (ofNerve η) := by
  let ψ : ∀ x, (C.cell x).obj ⟶ D := fun x => (η.app (op (C.cell x))) (C.incl x)
  have hψ : ∀ x (y : (C.cell x).obj.toCplx.X), (ψ x).1 y = ofNerve η y.1 := fun x y =>
    app_apply_ofNerve η (C.cell x) (C.incl x) y
  have hinj : ∀ x, Function.Injective (ψ x).1 := fun x => (ψ x).2.injective (C.cell x).property
  have himg : ∀ x, ofNerve η '' Ici x = Ici (ofNerve η x) := by
    intro x
    have hc : (ψ x).1 '' Ici (C.cellBot x) = Ici (ofNerve η x) :=
      ((ψ x).2.1.1.2 (C.cellBot x)).trans (by rw [hψ]; rfl)
    rw [← hc]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, hy, hψ x ⟨y, hy⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, hy, (hψ x y).symm⟩
  have hmono : Monotone (ofNerve η) := fun a b hab => by
    exact ((hψ a (C.cellBot a)).symm.trans_le
      ((ψ a).2.1.1.1 (show C.cellBot a ≤ (⟨b, hab⟩ : Ici a) from hab))).trans_eq (hψ a ⟨b, hab⟩)
  refine ⟨⟨⟨hmono, himg⟩, fun x => ?_⟩, fun x a ha b hb e => ?_⟩
  · rcases (ψ x).2.1.2 (C.cellBot x) with h | h
    · refine Or.inl fun a b hab hx => ?_
      have h' : (C.toCplx.subcell x).K.IsSimplex ![⟨a, hx.2.1⟩, ⟨b, hx.2.2.1⟩] :=
        OrdComplex.isSimplex_induce_pair.2 hab
      exact (hψ x ⟨a, hx.2.1⟩).symm.trans
        ((h h' ((C.toCplx.isFinalVec_subcell_iff x h').2 hx)).trans (hψ x ⟨b, hx.2.2.1⟩))
    · refine Or.inr fun a b hab hx => ?_
      have h' : (C.toCplx.subcell x).K.IsSimplex ![⟨a, hx.2.1⟩, ⟨b, hx.2.2.1⟩] :=
        OrdComplex.isSimplex_induce_pair.2 hab
      obtain ⟨h'', hax, hl⟩ := h h' ((C.toCplx.isFinalVec_subcell_iff x h').2 hx)
      obtain ⟨h₃, hax₃, hl₃⟩ := FrCellComplex.exists_isFinalVec_of_eq hax (hψ x _) (hψ x _)
        (hψ x _)
      exact ⟨h₃, hax₃, hl₃.trans (hl.trans (Framing.lab_induce _ _ h' hab))⟩
  · have := hinj x (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) ((hψ x ⟨a, ha⟩).trans (e.trans (hψ x ⟨b, hb⟩).symm))
    exact congrArg Subtype.val this

instance (n : ℕ) : (regNerve.{u} n).Full where
  map_surjective {C D} η := by
    refine ⟨⟨ofNerve η.hom, isFaceMap_ofNerve η.hom⟩, ?_⟩
    refine ObjectProperty.hom_ext _ ?_
    ext B φ
    exact FaceCplx.hom_ext fun y => (app_apply_ofNerve η.hom B.unop φ y).symm

/-- **The regular nerve is fully faithful.** -/
def fullyFaithfulRegNerve (n : ℕ) : (regNerve.{u} n).FullyFaithful :=
  .ofFullyFaithful _

end FaceCplx

end FCT.Geometry
