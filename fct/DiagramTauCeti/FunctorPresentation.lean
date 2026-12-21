module

public import TauCeti.CategoryTheory.Monoidal.Presentation.Basic
public import DiagramTauCeti.Lift

/-!
# Formal presentation of the lax and strong monoidal-functor families (PLAN §8.1)

PLAN §8.1's `LaxTensor` / `StrongTensor` sketch: "In the formal presentation, expand the four
named families and all quantified law schemas with their actual two parallel terms … For free
quotients record the relation and prove descent. For arbitrary models require the corresponding
field. No generated axiom."

`d : Names` fixes a type `A` of names of objects of a source category and a type `ι` of names of
arrows, with formal domain and codomain words `dom k, cod k : W d`
(`W d := FreeMonoidalCategory A`, the formal objects of the source).  This is the finite set of objects and arrows a goal demands; nothing
traverses all objects of a category.  `funSig d` is the Tau Ceti tensor signature
whose generating objects are the formal values `F X` (`X : W`) and whose coupons are the family
members

* `unit : 𝟙 → F 𝟙` (`ε`), `mu X Y : F X ⊗ F Y → F (X ⊗ Y)` (`μ`),
* `map e : F X → F Y` for every formal arrow `e : FArr X Y` (atoms, their tensor products and the
  structural arrows `α`, `λ`, `ρ` of the source, the arguments of `F.map` in the laws),
* only when `d.strong = true`: `counit : F 𝟙 → 𝟙` (`η`) and `delta X Y` (`δ`).

`LaxRel` expands the law schemas `slide` (naturality of `μ`), `left_unit`, `right_unit` and
`assoc` at every argument, and `StrongRel` adds the four inverse-pair laws.  Each is an inductive
family (a recorded relation, no axiom), the presented categories are Tau Ceti's `Presented`, and
**descent** (`laxDescend`, `strongDescend`) gives, for every `F : C ⥤ D` with `[F.LaxMonoidal]`
(resp. `[F.Monoidal]`) and every assignment of the names, a strong monoidal functor out of the
presented category sending each coupon to the corresponding field.  A merely lax functor has no
`counit` / `delta` coupon to interpret (the constructors need `d.strong = true`), so no inverse handle
exists in the lax presentation.
-/

open CategoryTheory MonoidalCategory TauCeti

@[expose] public section

namespace Diagram.TauCeti.FunctorPres

/-- The names a goal demands: objects `A`, arrows `ι` with formal domain and codomain words, and
whether the functor is strong. -/
structure Names where
  /-- Names of objects of the source. -/
  A : Type
  /-- Names of arrows of the source. -/
  ι : Type
  /-- Formal domain of a named arrow. -/
  dom : ι → FreeMonoidalCategory A
  /-- Formal codomain of a named arrow. -/
  cod : ι → FreeMonoidalCategory A
  /-- Strong (`true`) or merely lax (`false`). -/
  strong : Bool

variable (d : Names)

/-- Formal objects of the source category. -/
abbrev W := FreeMonoidalCategory d.A

/-- Formal arrows of the source between formal objects: the named arrows, their tensor
products and the structural arrows (the arguments of `F.map` in the law schemas). -/
inductive FArr : W d → W d → Type
  | atom (k : d.ι) : FArr (d.dom k) (d.cod k)
  | tensor {X Y X' Y' : W d} (e : FArr X Y) (e' : FArr X' Y') : FArr (X.tensor X') (Y.tensor Y')
  | assoc (X Y Z : W d) : FArr ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
  | lunit (X : W d) : FArr (FreeMonoidalCategory.unit.tensor X) X
  | runit (X : W d) : FArr (X.tensor FreeMonoidalCategory.unit) X

/-- The family members (coupons).  The strong comparison maps need `d.strong = true`. -/
inductive Coupon : Type
  | unit
  | mu (X Y : W d)
  | map {X Y : W d} (e : FArr d X Y)
  | counit (h : d.strong = true)
  | delta (X Y : W d) (h : d.strong = true)

/-- The tensor signature of the families.  Generating object `X : W d` stands for `F X`. -/
abbrev funSig : TensorSignature.{0, 0} where
  Obj := W d
  Coupon := Coupon d
  src
    | .unit => .unit
    | .mu X Y => (FreeMonoidalCategory.of X).tensor (.of Y)
    | .map (X := X) _ => .of X
    | .counit _ => .of .unit
    | .delta X Y _ => .of (X.tensor Y)
  tgt
    | .unit => .of .unit
    | .mu X Y => .of (X.tensor Y)
    | .map (Y := Y) _ => .of Y
    | .counit _ => .unit
    | .delta X Y _ => (FreeMonoidalCategory.of X).tensor (.of Y)

open TensorSignature (FreeMonoidal)

/-- The value `F X` as an object of the free monoidal category. -/
abbrev Fo (X : W d) : (funSig d).FreeMonoidal := FreeMonoidal.of X

/-- `ε : 𝟙 ⟶ F 𝟙`. -/
abbrev εc : 𝟙_ (funSig d).FreeMonoidal ⟶ Fo d .unit :=
  FreeMonoidal.coupon (S := funSig d) .unit

/-- `μ X Y : F X ⊗ F Y ⟶ F (X ⊗ Y)`. -/
abbrev μc (X Y : W d) : Fo d X ⊗ Fo d Y ⟶ Fo d (X.tensor Y) :=
  FreeMonoidal.coupon (S := funSig d) (.mu X Y)

variable {d} in
/-- `F.map e : F X ⟶ F Y`. -/
abbrev mapc {X Y : W d} (e : FArr d X Y) : Fo d X ⟶ Fo d Y :=
  FreeMonoidal.coupon (S := funSig d) (.map e)

/-- `η : F 𝟙 ⟶ 𝟙` (strong only). -/
abbrev ηc (h : d.strong = true) : Fo d .unit ⟶ 𝟙_ _ :=
  FreeMonoidal.coupon (S := funSig d) (.counit h)

/-- `δ X Y : F (X ⊗ Y) ⟶ F X ⊗ F Y` (strong only). -/
abbrev δc (X Y : W d) (h : d.strong = true) : Fo d (X.tensor Y) ⟶ Fo d X ⊗ Fo d Y :=
  FreeMonoidal.coupon (S := funSig d) (.delta X Y h)

/-- The law schemas of a lax monoidal functor, expanded at every argument. -/
inductive LaxRel : HomRel (funSig d).FreeMonoidal
  | slide {X Y X' Y' : W d} (e : FArr d X X') (e' : FArr d Y Y') :
      LaxRel ((mapc e ⊗ₘ mapc e') ≫ μc d X' Y') (μc d X Y ≫ mapc (.tensor e e'))
  | left_unit (X : W d) :
      LaxRel (εc d ▷ Fo d X ≫ μc d .unit X ≫ mapc (.lunit X)) (λ_ (Fo d X)).hom
  | right_unit (X : W d) :
      LaxRel (Fo d X ◁ εc d ≫ μc d X .unit ≫ mapc (.runit X)) (ρ_ (Fo d X)).hom
  | assoc (X Y Z : W d) :
      LaxRel (μc d X Y ▷ Fo d Z ≫ μc d (X.tensor Y) Z ≫ mapc (.assoc X Y Z))
        ((α_ (Fo d X) (Fo d Y) (Fo d Z)).hom ≫ Fo d X ◁ μc d Y Z ≫ μc d X (Y.tensor Z))

/-- The lax laws and the four inverse-pair laws of a strong monoidal functor. -/
inductive StrongRel : HomRel (funSig d).FreeMonoidal
  | lax {X Y : (funSig d).FreeMonoidal} {f g : X ⟶ Y} (h : LaxRel d f g) : StrongRel f g
  | ε_η (h : d.strong = true) : StrongRel (εc d ≫ ηc d h) (𝟙 _)
  | η_ε (h : d.strong = true) : StrongRel (ηc d h ≫ εc d) (𝟙 _)
  | μ_δ (X Y : W d) (h : d.strong = true) : StrongRel (μc d X Y ≫ δc d X Y h) (𝟙 _)
  | δ_μ (X Y : W d) (h : d.strong = true) : StrongRel (δc d X Y h ≫ μc d X Y) (𝟙 _)

/-! ## Generators and laws in a presented category

For any relation `R` containing the lax laws, the presented category `(funSig d).Presented R`
is an ordinary Lean monoidal category; these are its generators with their ports spelled out
(`obP X ⊗ obP Y ⟶ obP (X ⊗ Y)`), and the law schemas as theorems (from `Presented.sound`), so
the diagram tactics rewrite with them by name. -/

section PresentedLaws

variable {d} (R : HomRel (funSig d).FreeMonoidal)

/-- `F X` in the presented category. -/
abbrev obP (X : W d) : (funSig d).Presented R :=
  (TensorSignature.Presented.quotientFunctor R).obj (Fo d X)

/-- `ε`. -/
abbrev εP : 𝟙_ ((funSig d).Presented R) ⟶ obP R .unit :=
  (TensorSignature.Presented.quotientFunctor R).map (εc d)

/-- `μ X Y`. -/
abbrev μP (X Y : W d) : obP R X ⊗ obP R Y ⟶ obP R (X.tensor Y) :=
  (TensorSignature.Presented.quotientFunctor R).map (μc d X Y)

/-- `F.map e`. -/
abbrev mapP {X Y : W d} (e : FArr d X Y) : obP R X ⟶ obP R Y :=
  (TensorSignature.Presented.quotientFunctor R).map (mapc e)

/-- `η` (strong only). -/
abbrev ηP (h : d.strong = true) : obP R .unit ⟶ 𝟙_ ((funSig d).Presented R) :=
  (TensorSignature.Presented.quotientFunctor R).map (ηc d h)

/-- `δ X Y` (strong only). -/
abbrev δP (X Y : W d) (h : d.strong = true) : obP R (X.tensor Y) ⟶ obP R X ⊗ obP R Y :=
  (TensorSignature.Presented.quotientFunctor R).map (δc d X Y h)

variable {R} (hR : ∀ ⦃X Y⦄ ⦃f g : X ⟶ Y⦄, LaxRel d f g → R f g)
include hR

theorem slideP {X Y X' Y' : W d} (e : FArr d X X') (e' : FArr d Y Y') :
    (mapP R e ⊗ₘ mapP R e') ≫ μP R X' Y' = μP R X Y ≫ mapP R (.tensor e e') := by
  have := TensorSignature.Presented.sound (hR (.slide e e'))
  rw [tensorHom_def, Functor.map_comp, Functor.map_comp] at this
  rw [tensorHom_def]
  exact this

theorem left_unitP (X : W d) :
    εP R ▷ obP R X ≫ μP R .unit X ≫ mapP R (.lunit X) = (λ_ (obP R X)).hom :=
  TensorSignature.Presented.sound (hR (.left_unit X))

theorem right_unitP (X : W d) :
    obP R X ◁ εP R ≫ μP R X .unit ≫ mapP R (.runit X) = (ρ_ (obP R X)).hom :=
  TensorSignature.Presented.sound (hR (.right_unit X))

theorem assocP (X Y Z : W d) :
    μP R X Y ▷ obP R Z ≫ μP R (X.tensor Y) Z ≫ mapP R (.assoc X Y Z) =
      (α_ (obP R X) (obP R Y) (obP R Z)).hom ≫ obP R X ◁ μP R Y Z ≫ μP R X (Y.tensor Z) :=
  TensorSignature.Presented.sound (hR (.assoc X Y Z))

end PresentedLaws

section StrongLaws

variable {d} (h : d.strong = true)

theorem μ_δP (X Y : W d) : μP (StrongRel d) X Y ≫ δP (StrongRel d) X Y h = 𝟙 _ :=
  TensorSignature.Presented.sound (.μ_δ X Y h)

theorem δ_μP (X Y : W d) : δP (StrongRel d) X Y h ≫ μP (StrongRel d) X Y = 𝟙 _ :=
  TensorSignature.Presented.sound (.δ_μ X Y h)

theorem ε_ηP : εP (StrongRel d) ≫ ηP (StrongRel d) h = 𝟙 _ :=
  TensorSignature.Presented.sound (.ε_η h)

theorem η_εP : ηP (StrongRel d) h ≫ εP (StrongRel d) = 𝟙 _ :=
  TensorSignature.Presented.sound (.η_ε h)

end StrongLaws

/-! ## Descent -/

section Descent

universe v₁ v₂ u₁ u₂

variable {d} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (F : C ⥤ D) (objs : d.A → C)
  (arrs : ∀ k, FreeMonoidalCategory.projectObj objs (d.dom k) ⟶
    FreeMonoidalCategory.projectObj objs (d.cod k))

open FreeMonoidalCategory (projectObj)

/-- A formal arrow, evaluated in the source category. -/
def evalA : {X Y : W d} → FArr d X Y → (projectObj objs X ⟶ projectObj objs Y)
  | _, _, .atom k => arrs k
  | _, _, .tensor e e' => evalA e ⊗ₘ evalA e'
  | _, _, .assoc X Y Z => (α_ (projectObj objs X) (projectObj objs Y) (projectObj objs Z)).hom
  | _, _, .lunit X => (λ_ (projectObj objs X)).hom
  | _, _, .runit X => (ρ_ (projectObj objs X)).hom

/-- The value of a generating object: `F` of its evaluation. -/
abbrev fo (X : W d) : D := F.obj (projectObj objs X)

/-- The coupons of a merely lax functor (`d.strong = false`: no comparison inverses). -/
def laxFc [F.LaxMonoidal] (hs : d.strong = false) :
    (c : (funSig d).Coupon) → projectObj (fo F objs) ((funSig d).src c) ⟶
      projectObj (fo F objs) ((funSig d).tgt c)
  | .unit => Functor.LaxMonoidal.ε F
  | .mu X Y => Functor.LaxMonoidal.μ F (projectObj objs X) (projectObj objs Y)
  | .map e => F.map (evalA objs arrs e)
  | .counit h => absurd (hs.symm.trans h) Bool.false_ne_true
  | .delta _ _ h => absurd (hs.symm.trans h) Bool.false_ne_true

/-- The coupons of a strong monoidal functor. -/
def strongFc [F.Monoidal] :
    (c : (funSig d).Coupon) → projectObj (fo F objs) ((funSig d).src c) ⟶
      projectObj (fo F objs) ((funSig d).tgt c)
  | .unit => Functor.LaxMonoidal.ε F
  | .mu X Y => Functor.LaxMonoidal.μ F (projectObj objs X) (projectObj objs Y)
  | .map e => F.map (evalA objs arrs e)
  | .counit _ => Functor.OplaxMonoidal.η F
  | .delta X Y _ => Functor.OplaxMonoidal.δ F (projectObj objs X) (projectObj objs Y)

section Coupons

variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (fo' : W d → E)
  (fc : (c : (funSig d).Coupon) → projectObj fo' ((funSig d).src c) ⟶ projectObj fo' ((funSig d).tgt c))

/-! Computation rules of `FreeMonoidal.lift` on the named coupons (stated with the abbreviations,
so that `simp` sees them). -/

@[simp] theorem lift_εc : (FreeMonoidal.lift fo' fc).map (εc d) = fc .unit :=
  FreeMonoidal.lift_map_coupon (S := funSig d) fo' fc .unit
@[simp] theorem lift_μc (X Y : W d) : (FreeMonoidal.lift fo' fc).map (μc d X Y) = fc (.mu X Y) :=
  FreeMonoidal.lift_map_coupon (S := funSig d) fo' fc (.mu X Y)
@[simp] theorem lift_mapc {X Y : W d} (e : FArr d X Y) :
    (FreeMonoidal.lift fo' fc).map (mapc e) = fc (.map e) :=
  FreeMonoidal.lift_map_coupon (S := funSig d) fo' fc (.map e)
@[simp] theorem lift_ηc (h : d.strong = true) : (FreeMonoidal.lift fo' fc).map (ηc d h) = fc (.counit h) :=
  FreeMonoidal.lift_map_coupon (S := funSig d) fo' fc (.counit h)
@[simp] theorem lift_δc (X Y : W d) (h : d.strong = true) :
    (FreeMonoidal.lift fo' fc).map (δc d X Y h) = fc (.delta X Y h) :=
  FreeMonoidal.lift_map_coupon (S := funSig d) fo' fc (.delta X Y h)

end Coupons

/-- The lax law schemas hold for any interpretation sending `ε`, `μ`, `map` to those of a lax
monoidal functor. -/
theorem laxRel_respects [F.LaxMonoidal]
    (fc : (c : (funSig d).Coupon) → projectObj (fo F objs) ((funSig d).src c) ⟶
      projectObj (fo F objs) ((funSig d).tgt c))
    (hε : fc .unit = Functor.LaxMonoidal.ε F)
    (hμ : ∀ X Y, fc (.mu X Y) = Functor.LaxMonoidal.μ F (projectObj objs X) (projectObj objs Y))
    (hmap : ∀ {X Y} (e : FArr d X Y), fc (.map e) = F.map (evalA objs arrs e)) :
    ∀ ⦃X Y : (funSig d).FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄, LaxRel d f g →
      (FreeMonoidal.lift (fo F objs) fc).map f = (FreeMonoidal.lift (fo F objs) fc).map g
  | _, _, _, _, .slide e e' => by
    simp only [Functor.map_comp, FreeMonoidal.lift_map_tensorHom, lift_μc, lift_mapc,
      hμ, hmap]
    exact Functor.LaxMonoidal.μ_natural F (evalA objs arrs e) (evalA objs arrs e')
  | _, _, _, _, .left_unit X => by
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerRight, lift_εc, lift_μc, lift_mapc,
      FreeMonoidal.lift_map_leftUnitor_hom, hε, hμ, hmap]
    exact (Functor.LaxMonoidal.left_unitality F (projectObj objs X)).symm
  | _, _, _, _, .right_unit X => by
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerLeft, lift_εc, lift_μc, lift_mapc,
      FreeMonoidal.lift_map_rightUnitor_hom, hε, hμ, hmap]
    exact (Functor.LaxMonoidal.right_unitality F (projectObj objs X)).symm
  | _, _, _, _, .assoc X Y Z => by
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerLeft,
      FreeMonoidal.lift_map_whiskerRight, lift_μc, lift_mapc,
      FreeMonoidal.lift_map_associator_hom, hμ, hmap]
    exact Functor.LaxMonoidal.associativity F _ _ _

/-- **Descent** for a lax monoidal functor: the presented category of the lax families maps to
`D`, sending `ε`, `μ` and `map e` to `ε F`, `μ F` and `F.map`. -/
abbrev laxDescend [F.LaxMonoidal] (hs : d.strong = false) :
    (funSig d).Presented (LaxRel d) ⥤ D :=
  TensorSignature.Presented.lift (fo F objs) (laxFc F objs arrs hs)
    (laxRel_respects F objs arrs _ rfl (fun _ _ => rfl) (fun _ => rfl))

/-- **Descent** for a strong monoidal functor. -/
abbrev strongDescend [F.Monoidal] : (funSig d).Presented (StrongRel d) ⥤ D :=
  TensorSignature.Presented.lift (fo F objs) (strongFc F objs arrs) fun _ _ _ _ r => by
    cases r with
    | lax r => exact laxRel_respects F objs arrs _ rfl (fun _ _ => rfl) (fun _ => rfl) r
    | ε_η h =>
      simp only [Functor.map_comp, lift_εc, lift_ηc]
      erw [CategoryTheory.Functor.map_id]
      exact Functor.Monoidal.ε_η F
    | η_ε h =>
      simp only [Functor.map_comp, lift_εc, lift_ηc]
      erw [CategoryTheory.Functor.map_id]
      exact Functor.Monoidal.η_ε F
    | μ_δ X Y h =>
      simp only [Functor.map_comp, lift_μc, lift_δc]
      erw [CategoryTheory.Functor.map_id]
      exact Functor.Monoidal.μ_δ F _ _
    | δ_μ X Y h =>
      simp only [Functor.map_comp, lift_μc, lift_δc]
      erw [CategoryTheory.Functor.map_id]
      exact Functor.Monoidal.δ_μ F _ _

/-- The quotient functor onto the lax presentation. -/
abbrev laxQ : (funSig d).FreeMonoidal ⥤ (funSig d).Presented (LaxRel d) :=
  TensorSignature.Presented.quotientFunctor (LaxRel d)

/-- The quotient functor onto the strong presentation. -/
abbrev strongQ : (funSig d).FreeMonoidal ⥤ (funSig d).Presented (StrongRel d) :=
  TensorSignature.Presented.quotientFunctor (StrongRel d)

/-! Each coupon descends to the corresponding field. -/

section Computation

variable [F.LaxMonoidal] (hs : d.strong = false)

@[simp] theorem laxDescend_εc :
    (laxDescend F objs arrs hs).map ((laxQ (d := d)).map (εc d)) = Functor.LaxMonoidal.ε F :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_εc _ _)
@[simp] theorem laxDescend_μc (X Y : W d) :
    (laxDescend F objs arrs hs).map ((laxQ (d := d)).map (μc d X Y)) =
      Functor.LaxMonoidal.μ F (projectObj objs X) (projectObj objs Y) :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_μc _ _ _ _)
@[simp] theorem laxDescend_mapc {X Y : W d} (e : FArr d X Y) :
    (laxDescend F objs arrs hs).map ((laxQ (d := d)).map (mapc e)) = F.map (evalA objs arrs e) :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_mapc _ _ _)

end Computation

section ComputationStrong

variable [F.Monoidal]

@[simp] theorem strongDescend_εc :
    (strongDescend F objs arrs).map ((strongQ (d := d)).map (εc d)) = Functor.LaxMonoidal.ε F :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_εc _ _)
@[simp] theorem strongDescend_μc (X Y : W d) :
    (strongDescend F objs arrs).map ((strongQ (d := d)).map (μc d X Y)) =
      Functor.LaxMonoidal.μ F (projectObj objs X) (projectObj objs Y) :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_μc _ _ _ _)
@[simp] theorem strongDescend_mapc {X Y : W d} (e : FArr d X Y) :
    (strongDescend F objs arrs).map ((strongQ (d := d)).map (mapc e)) = F.map (evalA objs arrs e) :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_mapc _ _ _)
@[simp] theorem strongDescend_ηc (h : d.strong = true) :
    (strongDescend F objs arrs).map ((strongQ (d := d)).map (ηc d h)) = Functor.OplaxMonoidal.η F :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_ηc _ _ _)
@[simp] theorem strongDescend_δc (X Y : W d) (h : d.strong = true) :
    (strongDescend F objs arrs).map ((strongQ (d := d)).map (δc d X Y h)) =
      Functor.OplaxMonoidal.δ F (projectObj objs X) (projectObj objs Y) :=
  (TensorSignature.Presented.lift_map _ _ _ _).trans (lift_δc _ _ _ _ _)

end ComputationStrong

end Descent

end Diagram.TauCeti.FunctorPres
