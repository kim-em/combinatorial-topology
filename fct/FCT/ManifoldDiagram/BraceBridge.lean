module

public import FCT.ManifoldDiagram.ConeShift

/-!
# The local brace of the shrunk-star mesh is the local brace of the truss

`MeshTower.braceAt T z` (FCT/ManifoldDiagram/StarTower.lean) is the cons-form local brace of
`ETrsGen T` at the cell of `z`, whose levels are cut at the cells of the projections of `z`.
`STower.localBraceOver` is the snoc-form local brace, whose levels are cut at the projections of
the cell.  The two agree up to these propositional equalities (`MeshTower.proj_cellAt`).

* `Bundle.restrictOver`: the restriction of a bundle to a principal down-set, over a named base
  point.  `STower.localBraceOver_cons'`: `STower.localBraceOver_cons` over a named base point.
* `Tower.braceT t y b hb`: the cons-form local brace of a truss tower at `y`, over a named base
  point `b`.  **`Tower.toSnoc_braceT`**: its snoc form is `t.toSnoc.localBraceOver y b hb`, with
  the tops identified (`Tower.braceTopEq`).
* **`MeshTower.braceIsoT`**: `braceAt T z ≅ braceT (ETrsGen T) (cell z)`, and
  **`MeshTower.topIso_braceIsoT`**: on tops it is `braceTopIso`.
* `STower.exists_isEPCoarsening_of_sigma`, `Tower.Hom.exists_of_eq`: transport of coarsenings
  along equalities of towers.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Truss

universe u

/-- A principal down-set along an equality. -/
def iicCongr {X : Type*} [Preorder X] {e e' : X} (h : e = e') : Set.Iic e ≃o Set.Iic e' :=
  h ▸ OrderIso.refl _

@[simp] lemma iicCongr_apply_val {X : Type*} [Preorder X] {e e' : X} (h : e = e')
    (y : Set.Iic e) : (iicCongr h y).1 = y.1 := by
  subst h; rfl

namespace Bundle

variable {B E : PartOrd.{u}} (p : Bundle B E)

/-- **The restriction of a bundle to the down-set of `x`**, over a named base point `b`. -/
def restrictOver (x : E) (b : B) (h : p.proj x = b) :
    Bundle (PartOrd.of (Set.Iic b)) (PartOrd.of (Set.Iic x)) := by
  subst h
  exact p.restrict x

/-- Restrictions along equal points are isomorphic. -/
def restrictIsoOver {x x' : E} (hx : x = x') (b : B) (h : p.proj x' = b) (hb : p.proj x = b) :
    (p.restrict x).IsoOver (p.restrictOver x' b h) (iicCongr hb) := by
  subst hx
  subst h
  exact IsoOver.refl _

lemma toOrderIso_restrictIsoOver {x x' : E} (hx : x = x') (b : B) (h : p.proj x' = b)
    (hb : p.proj x = b) : (p.restrictIsoOver hx b h hb).toOrderIso = iicCongr hx := by
  subst hx
  subst h
  rfl

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-- **`STower.localBraceOver_cons` over a named base point.** -/
theorem localBraceOver_cons' {E : PartOrd.{u}} (p : Bundle B E) {n : ℕ} {F : PartOrd.{u}}
    (T : STower E n F) (y : F) (b : B) (hb : (cons p T).proj y = b) (h : p.proj (T.proj y) = b) :
    (cons p T).localBraceOver y b hb =
      cons (p.restrictOver (T.proj y) b h) (T.localBraceOver y _ rfl) := by
  subst h
  exact localBraceOver_cons p T y hb

/-- Endpoint-preserving coarsenings along an equality of snoc towers with their tops. -/
lemma exists_isEPCoarsening_of_sigma {n : ℕ} {F₁ F₂ G : PartOrd.{u}} {T₁ : STower B n F₁}
    {T₂ : STower B n F₂} (h : (⟨F₁, T₁⟩ : Σ F, STower B n F) = ⟨F₂, T₂⟩) {S : STower B n G}
    {f₂ : F₂ →o G} (hf : T₂.IsEPCoarsening S f₂) :
    ∃ f₁ : F₁ →o G, T₁.IsEPCoarsening S f₁ ∧ ∀ e₁ e₂, HEq e₁ e₂ → f₁ e₁ = f₂ e₂ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h'
  exact ⟨f₂, hf, fun e₁ e₂ he => by cases eq_of_heq he; rfl⟩

end STower

namespace Tower

/-- **The cons-form local brace of a truss tower** at `y`, over a named base point `b`: at every
level the restriction of the bundle to the down-set of the projection of `y`. -/
def braceT : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) → (y : t.top) → (b : B) →
    t.toSnoc.proj y = b → Tower n (PartOrd.of (Set.Iic b))
  | 0, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩, y, b, hb =>
    ⟨PartOrd.of (Set.Iic (t.toSnoc.proj y)), p.restrictOver (t.toSnoc.proj y) b
      ((DFunLike.congr_fun (STower.proj_cons p t.toSnoc) y).symm.trans hb),
      braceT t y _ rfl⟩

/-- **The snoc form of `braceT` is the local brace.** -/
theorem toSnoc_braceT : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) → (y : t.top) →
    (b : B) → (hb : t.toSnoc.proj y = b) →
    (⟨_, (braceT t y b hb).toSnoc⟩ : Σ F, STower (PartOrd.of (Set.Iic b)) n F) =
      ⟨PartOrd.of (Set.Iic y), t.toSnoc.localBraceOver y b hb⟩
  | 0, _, _, _, _, hb => by
    subst hb
    rfl
  | _ + 1, _, ⟨_, p, t⟩, y, b, hb => by
    have ih := toSnoc_braceT t y _ rfl
    change (⟨_, STower.cons (p.restrictOver (t.toSnoc.proj y) b _) (braceT t y _ rfl).toSnoc⟩ :
      Σ F, STower (PartOrd.of (Set.Iic b)) _ F) = ⟨_, (STower.cons p t.toSnoc).localBraceOver y b hb⟩
    rw [STower.localBraceOver_cons' p t.toSnoc y b hb
      ((DFunLike.congr_fun (STower.proj_cons p t.toSnoc) y).symm.trans hb)]
    exact congrArg (fun X : Σ F, STower (PartOrd.of (Set.Iic (t.toSnoc.proj y))) _ F =>
      (⟨X.1, STower.cons (p.restrictOver (t.toSnoc.proj y) b
        ((DFunLike.congr_fun (STower.proj_cons p t.toSnoc) y).symm.trans hb)) X.2⟩ :
          Σ F, STower (PartOrd.of (Set.Iic b)) _ F)) ih

/-- The top of `braceT t y` is the down-set of `y`. -/
lemma braceTopEq {n : ℕ} {B : PartOrd.{u}} (t : Tower n B) (y : t.top) (b : B)
    (hb : t.toSnoc.proj y = b) :
    ((braceT t y b hb).top : Type u) = Set.Iic y :=
  congrArg (fun X : Σ F, STower (PartOrd.of (Set.Iic b)) n F => (X.1 : Type u))
    (toSnoc_braceT t y b hb)

/-- Maps of towers along an equality of targets. -/
lemma Hom.exists_of_eq {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {S S' : Tower n B'}
    {a : B →o B'} (h : S = S') (d : T.Hom S a) (hc : d.IsCoarsening) (he : d.IsEndPres) :
    ∃ d' : T.Hom S' a, d'.IsCoarsening ∧ d'.IsEndPres ∧ ∀ e, HEq (d'.top e) (d.top e) := by
  subst h
  exact ⟨d, hc, he, fun _ => HEq.rfl⟩

end Tower

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss

namespace MeshTower

universe u v

/-- **`braceAt T z ≅ braceT (ETrsGen T) (cell z)`**: the cons-form local brace cut at the cells of
the projections of `z` is the local brace cut at the projections of the cell of `z`. -/
def braceIsoT : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) → (z : T.TopSp) →
    (b : FPos σ) → (hb : (ETrsGen T hT).toSnoc.proj (cellAt T hT z) = b) →
    (h : FPos.of σ (T.baseMap z) = b) →
    Truss.Tower.Iso (braceAt T hT z) (Truss.Tower.braceT (ETrsGen T hT) (cellAt T hT z) b hb)
      (iicCongr h)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, z, b, hb, h =>
    have hb' : (F.entrBundleGen hF).proj ((ETrsGen T hT).toSnoc.proj (cellAt T hT z)) = b :=
      (DFunLike.congr_fun (STower.proj_cons (B := PartOrd.of (FPos _))
        (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hF) (ETrsGen T hT).toSnoc)
        (cellAt T hT z)).symm.trans hb
    ⟨Bundle.restrictIsoOver (B := PartOrd.of (FPos _)) (E := PartOrd.of (FPos F.tot))
        (F.entrBundleGen hF) (proj_cellAt T hT z).symm b hb' h,
      (braceIsoT T hT z _ rfl (proj_cellAt T hT z).symm).cast
        (Bundle.toOrderIso_restrictIsoOver (B := PartOrd.of (FPos _))
          (E := PartOrd.of (FPos F.tot)) (F.entrBundleGen hF) (proj_cellAt T hT z).symm b hb'
          h).symm⟩

/-- **On tops, `braceIsoT` is `braceTopIso`**, read through the identification of the top of
`braceT` with the down-set of the cell. -/
theorem topIso_braceIsoT : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) →
    (z : T.TopSp) → (b : FPos σ) → (hb : (ETrsGen T hT).toSnoc.proj (cellAt T hT z) = b) →
    (h : FPos.of σ (T.baseMap z) = b) → (q : (braceAt T hT z).top) →
    (w : Set.Iic (cellAt T hT z)) → HEq ((braceIsoT T hT z b hb h).topIso q) w →
    topIso T hT w.1 = (braceTopIso T hT z q).1
  | 0, _, _, _, _, _, T, hT, z, b, hb, h, q, w, hw => by
    subst hb
    have e : w = iicCongr h q := (eq_of_heq hw).symm
    rw [e]
    exact congrArg (topIso T hT) (iicCongr_apply_val h q)
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, z, b, hb, h, q, w, hw =>
    topIso_braceIsoT T hT z _ rfl (proj_cellAt T hT z).symm q w
      ((heq_of_eq (Tower.Iso.topIso_cast (braceIsoT T hT z _ rfl (proj_cellAt T hT z).symm)
        _ q).symm).trans (by exact hw))

end MeshTower

end FCT.Mesh
