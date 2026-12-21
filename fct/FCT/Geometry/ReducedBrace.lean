module

public import FCT.Geometry.RegularBottom
public import FCT.Geometry.UnitTower
public import FCT.Truss.StratifiedNormalForm
public import FCT.Truss.CoarseningTermination

/-!
# Rebasing, shifts and reduced braces (towards Wei Prop 3.33)

* `Bundle.rebase e q`: a bundle over `E`, read over `B` through an order isomorphism
  `e : E ≃o B`; the total poset, the fibres and the arrows are unchanged.
  `STower.rebase e T` rebases the bottom bundle of a positive-height tower.
  **`STower.isCoarsening_rebase_iff`**: coarsenings out of `rebase e T` are the coarsenings
  out of `T` into rebased towers.  So rebasing preserves normality (`LSTower.isNormal_rebase`).
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Restriction along surjective embeddings -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {T' : Type u} [PartialOrder T']

lemma isFrameConvex_of_surjective (X : OneTrussStr T) (ι : T' ↪o T)
    (h : Function.Surjective ι) : X.IsFrameConvex ι := fun _ _ c _ _ => h c

end OneTrussStr

/-! ### Rebasing a bundle along an order isomorphism -/

namespace Bundle

variable {E B F : Type u} [PartialOrder E] [PartialOrder B] [PartialOrder F]

/-- The projection of a rebased bundle. -/
def rebaseProj (e : E ≃o B) (q : Bundle E F) : F →o B :=
  ⟨fun a => e (q.proj a), fun _ _ h => e.monotone (q.proj.monotone h)⟩

/-- The fibre of the rebased bundle over `y` is the fibre of `q` over `e.symm y`. -/
def rebaseEmb (e : E ≃o B) (q : Bundle E F) (y : B) :
    {a : F // rebaseProj e q a = y} ↪o {a : F // q.proj a = e.symm y} where
  toFun a := ⟨a.1, (e.symm_apply_apply _).symm.trans (congrArg e.symm a.2)⟩
  inj' a b h := by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  map_rel_iff' := Iff.rfl

lemma rebaseEmb_surjective (e : E ≃o B) (q : Bundle E F) (y : B) :
    Function.Surjective (rebaseEmb e q y) := fun a =>
  ⟨⟨a.1, show e (q.proj a.1) = y by rw [a.2]; exact e.apply_symm_apply y⟩, Subtype.ext rfl⟩

lemma rebase_nonempty (e : E ≃o B) (q : Bundle E F) (y : B) :
    Nonempty {a : F // rebaseProj e q a = y} := by
  obtain ⟨a⟩ := (q.fibre (e.symm y)).nonempty
  obtain ⟨b, -⟩ := rebaseEmb_surjective e q y a
  exact ⟨b⟩

/-- **Rebasing a bundle** along an order isomorphism of bases: the same total poset, fibres and
arrow bordisms, read over `B`. -/
def rebase (e : E ≃o B) (q : Bundle E F) : Bundle B F where
  proj := rebaseProj e q
  fibre y := (q.fibre (e.symm y)).restrict (rebaseEmb e q y)
    ((q.fibre _).isFrameConvex_of_surjective _ (rebaseEmb_surjective e q y))
    (rebase_nonempty e q y)
  arrow {y z} h := by
    have hs := rebaseEmb_surjective e q y
    have ht := rebaseEmb_surjective e q z
    have hb := q.arrow (e.symm.monotone h)
    refine hb.restrict (rebaseEmb e q y) (rebaseEmb e q z)
      ((q.fibre _).isFrameConvex_of_surjective _ hs) ((q.fibre _).isFrameConvex_of_surjective _ ht)
      (rebase_nonempty e q y) (rebase_nonempty e q z) ?_ ?_ ?_
    · obtain ⟨a, b, hab⟩ := hb.nonempty
      obtain ⟨a, rfl⟩ := hs a
      obtain ⟨b, rfl⟩ := ht b
      exact ⟨a, b, hab⟩
    · intro a ha
      obtain ⟨b, hb', hab⟩ := hb.sing_exists _ ha
      obtain ⟨b, rfl⟩ := ht b
      exact ⟨b, hb', hab⟩
    · intro b hb'
      obtain ⟨a, ha, hab⟩ := hb.reg_exists _ hb'
      obtain ⟨a, rfl⟩ := hs a
      exact ⟨a, ha, hab⟩

@[simp] lemma rebase_proj (e : E ≃o B) (q : Bundle E F) (a : F) :
    (q.rebase e).proj a = e (q.proj a) := rfl

lemma rebase_fLE (e : E ≃o B) (q : Bundle E F) {y : B} {s t : {a : F // (q.rebase e).proj a = y}} :
    ((q.rebase e).fibre y).FLE s t ↔
      (q.fibre (e.symm y)).FLE (rebaseEmb e q y s) (rebaseEmb e q y t) := Iff.rfl

lemma rebase_fibre_dim (e : E ≃o B) (q : Bundle E F) {y : B}
    (s : {a : F // (q.rebase e).proj a = y}) :
    ((q.rebase e).fibre y).dim s = q.dim s.1 :=
  (q.dim_eq_fibre (rebaseEmb e q y s))

@[simp] lemma rebase_dim (e : E ≃o B) (q : Bundle E F) (a : F) : (q.rebase e).dim a = q.dim a :=
  rebase_fibre_dim e q ⟨a, rfl⟩

/-! ### Maps over rebased bundles -/

namespace HomOver

variable {E' F' : Type u} [PartialOrder E'] [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'}
  {a : E →o E'}

/-- **Coarsenings over a base map, read in the total posets**: regular elements stay regular, and
every element over `a x` is the image of an element over `x`. -/
theorem isCoarsening_iff (c : HomOver p p' a) : c.IsCoarsening ↔
    (∀ s, p.dim s = 1 → p'.dim (c.toFun s) = 1) ∧
      ∀ x t, p'.proj t = a x → ∃ s, p.proj s = x ∧ c.toFun s = t := by
  constructor
  · intro hc
    refine ⟨fun s hs => ?_, fun x t ht => ?_⟩
    · have := (hc (p.proj s)).1 ⟨s, rfl⟩ hs
      rw [← p'.dim_val] at this
      exact this
    · obtain ⟨s, hs⟩ := (hc x).2 ⟨t, ht⟩
      exact ⟨s.1, s.2, congrArg Subtype.val hs⟩
  · rintro ⟨h₁, h₂⟩ x
    refine ⟨fun s hs => ?_, fun t => ?_⟩
    · exact (p'.dim_val ((c.fib x).toFun s)).symm.trans (h₁ s.1 ((p.dim_val s).trans hs))
    · obtain ⟨s, hs, hst⟩ := h₂ x t.1 t.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

variable {B' : Type u} [PartialOrder B'] {q : Bundle E F} {q' : Bundle B F'}

/-- A map from a rebased bundle over the identity, read as a map into the oppositely rebased
target. -/
def unrebase (e : E ≃o B) (c : HomOver (q.rebase e) q' OrderHom.id) :
    HomOver q (q'.rebase e.symm) OrderHom.id where
  toFun := c.toFun
  proj_toFun s := by
    change e.symm (q'.proj (c.toFun s)) = q.proj s
    rw [c.proj_toFun]; exact e.symm_apply_apply _
  frame_mono x s t h := by
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    have h' : ((q.rebase e).fibre (e x)).FLE ⟨s.1, show e (q.proj s.1) = e x by rw [s.2]⟩
        ⟨t.1, show e (q.proj t.1) = e x by rw [t.2]⟩ :=
      (q.fLE_congr hx rfl rfl s.2 t.2 _ _).1 h
    exact c.frame_mono (e x) h'

@[simp] lemma unrebase_toFun (e : E ≃o B) (c : HomOver (q.rebase e) q' OrderHom.id) :
    (c.unrebase e).toFun = c.toFun := rfl

/-- A map into a rebased bundle over the identity, read as a map out of the oppositely rebased
source. -/
def ofUnrebase (e : E ≃o B) (d : HomOver q (q'.rebase e.symm) OrderHom.id) :
    HomOver (q.rebase e) q' OrderHom.id where
  toFun := d.toFun
  proj_toFun s := by
    have := d.proj_toFun s
    change e.symm (q'.proj (d.toFun s)) = q.proj s at this
    change q'.proj (d.toFun s) = e (q.proj s)
    rw [← this]; exact (e.apply_symm_apply _).symm
  frame_mono y s t h := by
    have h' := d.frame_mono (e.symm y) h
    exact (q'.fLE_congr (e.apply_symm_apply y) rfl rfl _ _ _ _).1 h'

lemma isCoarsening_unrebase_iff (e : E ≃o B) (c : HomOver (q.rebase e) q' OrderHom.id) :
    (c.unrebase e).IsCoarsening ↔ c.IsCoarsening := by
  rw [isCoarsening_iff, isCoarsening_iff]
  refine and_congr (by simp) ⟨fun h y t ht => ?_, fun h x t ht => ?_⟩
  · obtain ⟨s, hs, hst⟩ := h (e.symm y) t (congrArg e.symm ht)
    exact ⟨s, show e (q.proj s) = y by rw [hs]; exact e.apply_symm_apply y, hst⟩
  · obtain ⟨s, hs, hst⟩ := h (e x) t (by
      change e.symm (q'.proj t) = x at ht
      rw [← ht]; exact (e.apply_symm_apply _).symm)
    exact ⟨s, e.injective hs, hst⟩

lemma isCoarsening_ofUnrebase_iff (e : E ≃o B) (d : HomOver q (q'.rebase e.symm) OrderHom.id) :
    (d.ofUnrebase e).IsCoarsening ↔ d.IsCoarsening := by
  rw [← isCoarsening_unrebase_iff e (d.ofUnrebase e)]
  exact Iff.of_eq (congrArg _ (ext fun _ => rfl))

end HomOver

end Bundle

/-! ### Rebasing towers -/

namespace STower

variable {E B : PartOrd.{u}}

/-- **Rebasing a positive-height tower** along an order isomorphism of bases: rebase its bottom
bundle. -/
def rebase (e : E ≃o B) : {n : ℕ} → {F : PartOrd.{u}} → STower E (n + 1) F → STower B (n + 1) F
  | 0, _, snoc base q => snoc base (q.rebase e)
  | _ + 1, _, snoc T q => snoc (rebase e T) q

@[simp] lemma rebase_snoc_base (e : E ≃o B) {F : PartOrd.{u}} (q : Bundle E F) :
    rebase e (snoc base q) = snoc base (q.rebase e) := rfl

@[simp] lemma rebase_snoc (e : E ≃o B) {n : ℕ} {E' F : PartOrd.{u}} (T : STower E (n + 1) E')
    (q : Bundle E' F) : rebase e (snoc T q) = snoc (rebase e T) q := rfl

/-- **Coarsenings out of a rebased tower** are coarsenings out of the tower into the oppositely
rebased target. -/
theorem isCoarsening_rebase_iff (e : E ≃o B) {n : ℕ} {F F' : PartOrd.{u}} (T : STower E (n + 1) F)
    (T' : STower B (n + 1) F') (f : F →o F') :
    (rebase e T).IsCoarsening T' f ↔ T.IsCoarsening (rebase e.symm T') f := by
  induction n generalizing F F' with
  | zero =>
    cases T with | snoc T q =>
    cases T' with | snoc T' q' =>
    cases T; cases T'
    constructor
    · rintro ⟨a, rfl, c, rfl, hc⟩
      exact ⟨_, rfl, c.unrebase e, rfl, (c.isCoarsening_unrebase_iff e).2 hc⟩
    · rintro ⟨a, rfl, d, rfl, hd⟩
      exact ⟨_, rfl, d.ofUnrebase e, rfl, (d.isCoarsening_ofUnrebase_iff e).2 hd⟩
  | succ n ih =>
    cases T with | snoc T q =>
    cases T' with | snoc T' q' =>
    exact exists_congr fun a => and_congr (ih T T' a) Iff.rfl

/-- Rebasing and rebasing back is the identity up to the identity coarsening. -/
lemma isCoarsening_rebase_symm (e : E ≃o B) {n : ℕ} {F : PartOrd.{u}} (T : STower E (n + 1) F) :
    T.IsCoarsening (rebase e.symm (rebase e T)) OrderHom.id :=
  (isCoarsening_rebase_iff e T _ _).1 (IsCoarsening.id _)

lemma isCoarsening_symm_rebase (e : E ≃o B) {n : ℕ} {F : PartOrd.{u}} (T : STower E (n + 1) F) :
    (rebase e.symm (rebase e T)).IsCoarsening T OrderHom.id :=
  (isCoarsening_rebase_iff e.symm (rebase e T) T _).2 (IsCoarsening.id _)

end STower

namespace LSTower

variable {E B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- A labelled tower, rebased. -/
def rebase (e : E ≃o B) (A : LSTower E (n + 1) C) : LSTower B (n + 1) C :=
  ⟨A.top, A.tower.rebase e, A.label⟩

/-- Labelled coarsenings out of a rebased tower. -/
def Coarsening.unrebase (e : E ≃o B) {A : LSTower E (n + 1) C} {D : LSTower B (n + 1) C}
    (c : Coarsening (A.rebase e) D) : Coarsening A (D.rebase e.symm) :=
  ⟨c.toFun, (STower.isCoarsening_rebase_iff e _ _ _).1 c.isCoarsening, c.label⟩

/-- Labelled coarsenings into a rebased tower. -/
def Coarsening.ofUnrebase (e : E ≃o B) {A : LSTower E (n + 1) C} {D : LSTower B (n + 1) C}
    (c : Coarsening A (D.rebase e.symm)) : Coarsening (A.rebase e) D :=
  ⟨c.toFun, (STower.isCoarsening_rebase_iff e _ _ _).2 c.isCoarsening, c.label⟩

/-- Rebasing preserves labelled coarsenings. -/
def Coarsening.rebase (e : E ≃o B) {A D : LSTower E (n + 1) C} (c : Coarsening A D) :
    Coarsening (A.rebase e) (D.rebase e) :=
  Coarsening.ofUnrebase e ⟨c.toFun, c.isCoarsening.comp (STower.isCoarsening_rebase_symm e _),
    c.label⟩

/-- **Rebasing preserves normality.** -/
theorem IsNormal.rebase (e : E ≃o B) {A : LSTower E (n + 1) C} (hA : A.IsNormal) :
    (A.rebase e).IsNormal := fun R => by
  obtain ⟨h, eh⟩ := hA ⟨_, Coarsening.unrebase e R.map⟩
  refine ⟨Coarsening.unrebase e.symm h, Coarsening.ext fun a => ?_⟩
  have := congrArg (fun k : Coarsening A A => k.toFun a) eh
  exact this

/-- Rebasing reflects normality. -/
theorem isNormal_rebase_iff (e : E ≃o B) {A : LSTower E (n + 1) C} :
    (A.rebase e).IsNormal ↔ A.IsNormal := by
  refine ⟨fun h => ?_, IsNormal.rebase e⟩
  have h' := h.rebase e.symm
  intro R
  obtain ⟨k, ek⟩ := h' ⟨_, (⟨OrderHom.id, STower.isCoarsening_symm_rebase e _, rfl⟩ :
    Coarsening ((A.rebase e).rebase e.symm) A).comp R.map⟩
  refine ⟨⟨k.toFun, k.isCoarsening.comp (STower.isCoarsening_symm_rebase e _), k.label⟩,
    Coarsening.ext fun a => ?_⟩
  have := DFunLike.congr_fun (congrArg Coarsening.toFun ek) a
  exact this

end LSTower

end FCT.Truss
