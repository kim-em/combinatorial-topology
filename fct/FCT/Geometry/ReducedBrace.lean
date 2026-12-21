module

public import FCT.Geometry.RegularBottom
public import FCT.Geometry.UnitTower
public import FCT.Truss.StratifiedNormalForm
public import FCT.Truss.CoarseningTermination

/-!
# Rebasing, shifts and reduced braces (Wei Prop 3.33)

At a cell `x` whose transverse signature is transversal, `(1^k, 0^(n+1))`, the normal form of the
local brace of `x` is a `k`-fold shift of a normal tower of height `n + 1` over the same base: the
**reduced brace** (Wei `ReducedLocalBrace`, `Shift`, `ShiftNormality`, statements only).

* `Bundle.rebase e q`: a bundle over `E`, read over `B` through an order isomorphism
  `e : E ≃o B`; the total poset, the fibres and the arrows are unchanged.  `STower.rebase e T`
  rebases the bottom bundle of a positive-height tower.  **`STower.isCoarsening_rebase_iff`**:
  coarsenings out of `rebase e T` are the coarsenings out of `T` into rebased towers, so rebasing
  preserves and reflects normality (`LSTower.isNormal_rebase_iff`).
* `Bundle.IsPointRegular`: every fibre is a single regular point, as for `Bundle.unit`.
  `STower.isPointRegular_bottom`: a top cell with a regular bottom entry makes the bottom bundle
  point-regular.
* `STower.IsCoarsening.cons`, `of_cons` (rigidity of the bottom map), `bottom`; and
  `STower.isCoarsening_cons_unit`, `isCoarsening_unit_cons`: a point-regular bottom bundle `p`
  is the unit bundle under the tower rebased along the projection of `p`.
* **`LSTower.isNormal_cons_iff`**: under a point-regular bundle, normality is that of the tower
  above (Wei `shift_normal`, `suffix_normal`).  `IsNormal.of_isIso`, `IsIso.dimSig_eq`.
* `STower.shift`, `LSTower.shift k U`: `k` unit bundles underneath (Wei `Shift.labelled`), with
  `dimSig_shift_lt`, `dimSig_shift_add` and `isNormal_shift_iff`.
* `LSTower.exists_isIso_shift`: a tower with a top cell regular at the bottom `k` levels is
  isomorphic to the `k`-fold shift of a tower over the same base.
* **`LSTower.exists_reducedBrace`**: the shift, normality and apex clauses of Prop 3.33.

Wei's shift inserts a tower of regular points over the point; here the base is any poset, and
the bottom `k` levels of the normal form, each isomorphic to the base, are rebased onto it.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### Restriction along surjective embeddings -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {T' : Type u} [PartialOrder T']

lemma fLE_of_subsingleton (X : OneTrussStr T) [Subsingleton T] (a b : T) : X.FLE a b := by
  rw [Subsingleton.elim a b]; exact X.fLE_refl b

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

/-! ### Bundles of single regular points -/

/-- A bundle is **point-regular** if every fibre is a single regular point. -/
structure IsPointRegular {B E : Type u} [PartialOrder B] [PartialOrder E] (p : Bundle B E) :
    Prop where
  subsingleton : ∀ x, Subsingleton {e : E // p.proj e = x}
  dim_eq_one : ∀ e, p.dim e = 1

/-- The unit bundle is point-regular. -/
lemma isPointRegular_unit (B : Type u) [PartialOrder B] : (unit B).IsPointRegular :=
  ⟨fun x => unitFibre_subsingleton B x, fun _ => rfl⟩

namespace HomOver

/-- The identity of the total poset, as a map from a bundle to its rebasing over `e`. -/
def toRebase (e : E ≃o B) (q : Bundle E F) :
    HomOver q (q.rebase e) ⟨e, e.monotone⟩ where
  toFun := OrderHom.id
  proj_toFun _ := rfl
  frame_mono x s t h :=
    (q.fLE_congr (e.symm_apply_apply x).symm rfl rfl s.2 t.2 _ _).1 h

lemma isCoarsening_toRebase (e : E ≃o B) (q : Bundle E F) : (toRebase e q).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun s hs => by rw [rebase_dim]; exact hs, fun x t ht => ⟨t, e.injective ht, rfl⟩⟩

/-- The identity of the total poset, as a map from a rebased bundle back to the bundle. -/
def fromRebase (e : E ≃o B) (q : Bundle E F) :
    HomOver (q.rebase e) q ⟨e.symm, e.symm.monotone⟩ where
  toFun := OrderHom.id
  proj_toFun _ := (e.symm_apply_apply _).symm
  frame_mono _ _ _ h := h

lemma isCoarsening_fromRebase (e : E ≃o B) (q : Bundle E F) : (fromRebase e q).IsCoarsening := by
  rw [isCoarsening_iff]
  refine ⟨fun s hs => by rw [rebase_dim] at hs; exact hs, fun y t ht => ⟨t, ?_, rfl⟩⟩
  change e (q.proj t) = y
  rw [show q.proj t = e.symm y from ht]; exact e.apply_symm_apply y

variable {B' E' : Type u} [PartialOrder B'] [PartialOrder E']

/-- Coarsenings preserve point-regularity. -/
lemma IsCoarsening.isPointRegular {p : Bundle B E} {p' : Bundle B E'} {c : HomOver p p' OrderHom.id}
    (hc : c.IsCoarsening) (hp : p.IsPointRegular) : p'.IsPointRegular := by
  rw [isCoarsening_iff] at hc
  refine ⟨fun x => ⟨fun t t' => ?_⟩, fun t => ?_⟩
  · obtain ⟨s, hs, hst⟩ := hc.2 x t.1 t.2
    obtain ⟨s', hs', hst'⟩ := hc.2 x t'.1 t'.2
    have : s = s' := congrArg Subtype.val
      ((hp.subsingleton x).elim (⟨s, hs⟩ : {e : E // p.proj e = x}) ⟨s', hs'⟩)
    exact Subtype.ext (hst.symm.trans (this ▸ hst'))
  · obtain ⟨s, -, rfl⟩ := hc.2 (p'.proj t) t rfl
    exact hc.1 s (hp.dim_eq_one s)

end HomOver

/-- The projection of a point-regular bundle, as an order isomorphism. -/
noncomputable def IsPointRegular.orderIso {p : Bundle B E} (hp : p.IsPointRegular) : E ≃o B :=
  p.projOrderIso hp.subsingleton

@[simp] lemma IsPointRegular.orderIso_apply {p : Bundle B E} (hp : p.IsPointRegular) (a : E) :
    hp.orderIso a = p.proj a := rfl

/-- The inverse of the projection of a point-regular bundle, as a map from the unit bundle. -/
noncomputable def IsPointRegular.fromUnit {p : Bundle B E} (hp : p.IsPointRegular) :
    HomOver (unit B) p OrderHom.id where
  toFun := ⟨hp.orderIso.symm, hp.orderIso.symm.monotone⟩
  proj_toFun y := hp.orderIso.apply_symm_apply y
  frame_mono x _ _ _ := by
    have := hp.subsingleton x
    exact (p.fibre x).fLE_of_subsingleton _ _

lemma IsPointRegular.isCoarsening_fromUnit {p : Bundle B E} (hp : p.IsPointRegular) :
    hp.fromUnit.IsCoarsening := by
  rw [HomOver.isCoarsening_iff]
  refine ⟨fun _ _ => hp.dim_eq_one _, fun x t ht => ⟨x, rfl, hp.orderIso.injective ?_⟩⟩
  change p.proj (hp.orderIso.symm x) = p.proj t
  rw [ht]; exact hp.orderIso.apply_symm_apply x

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

/-! ### Putting a bundle underneath -/

variable {B E : PartOrd.{u}}

/-- **Coarsenings extend under a common bottom bundle.** -/
theorem IsCoarsening.cons (p : Bundle B E) {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F}
    {T' : STower E n F'} {f : F →o F'} (hf : T.IsCoarsening T' f) :
    (STower.cons p T).IsCoarsening (STower.cons p T') f := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = OrderHom.id := hf
    exact IsCoarsening.id _
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    exact ⟨a, ih ha, c, rfl, hc⟩

/-- **Coarsenings under a common bottom bundle are coarsenings of the upper towers**: the map of
bottom bundles is a self-coarsening, so it is the identity (rigidity). -/
theorem IsCoarsening.of_cons (p : Bundle B E) {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F}
    {T' : STower E n F'} {f : F →o F'} (hf : (STower.cons p T).IsCoarsening (STower.cons p T') f) :
    T.IsCoarsening T' f := by
  induction T generalizing F' with
  | base =>
    cases T'
    exact IsCoarsening.eq_id hf
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    exact ⟨a, ih ha, c, rfl, hc⟩

/-- A coarsening of towers restricts to a coarsening of their bottom bundles. -/
theorem IsCoarsening.bottom {E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'} {n : ℕ}
    {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'}
    (hf : (STower.cons p T).IsCoarsening (STower.cons p' T') f) :
    ∃ c : Bundle.HomOver p p' OrderHom.id, c.IsCoarsening := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain ⟨a, rfl, c, -, hc⟩ := hf
    exact ⟨c, hc⟩
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    obtain ⟨a, ha, -, -, -⟩ := hf
    exact ih ha

/-- **A point-regular bottom bundle is the unit bundle up to rebasing**: `cons p V` coarsens to
`cons (unit B) (rebase e V)` by the identity, where `e` is the projection of `p`. -/
theorem isCoarsening_cons_unit {p : Bundle B E} (hp : p.IsPointRegular) {n : ℕ} {F : PartOrd.{u}}
    (V : STower E (n + 1) F) :
    (STower.cons p V).IsCoarsening (STower.cons (Bundle.unit B) (rebase hp.orderIso V)) OrderHom.id := by
  induction n generalizing F with
  | zero =>
    cases V with | snoc V q =>
    cases V
    exact ⟨(snoc base p).proj, isCoarsening_proj (snoc base p), Bundle.HomOver.toRebase _ q, rfl,
      Bundle.HomOver.isCoarsening_toRebase _ q⟩
  | succ n ih =>
    cases V with | snoc V q =>
    exact ⟨OrderHom.id, ih V, Bundle.HomOver.id q, rfl, Bundle.HomOver.isCoarsening_id⟩

theorem isCoarsening_unit_cons {p : Bundle B E} (hp : p.IsPointRegular) {n : ℕ} {F : PartOrd.{u}}
    (V : STower E (n + 1) F) :
    (STower.cons (Bundle.unit B) (rebase hp.orderIso V)).IsCoarsening (STower.cons p V) OrderHom.id := by
  induction n generalizing F with
  | zero =>
    cases V with | snoc V q =>
    cases V
    exact ⟨_, ⟨_, rfl, hp.fromUnit, rfl, hp.isCoarsening_fromUnit⟩,
      Bundle.HomOver.fromRebase _ q, rfl, Bundle.HomOver.isCoarsening_fromRebase _ q⟩
  | succ n ih =>
    cases V with | snoc V q =>
    exact ⟨OrderHom.id, ih V, Bundle.HomOver.id q, rfl, Bundle.HomOver.isCoarsening_id⟩

@[simp] theorem dimSig_rebase (e : E ≃o B) {n : ℕ} {F : PartOrd.{u}} (T : STower E (n + 1) F)
    (x : F) : (rebase e T).dimSig x = T.dimSig x := by
  induction n generalizing F with
  | zero =>
    cases T with | snoc T q =>
    cases T
    change Fin.snoc (α := fun _ => Fin 2) (base.dimSig _) ((q.rebase e).dim x) = _
    rw [Bundle.rebase_dim]; rfl
  | succ n ih =>
    cases T with | snoc T q =>
    change Fin.snoc (α := fun _ => Fin 2) ((rebase e T).dimSig (q.proj x)) (q.dim x) = _
    rw [ih]; rfl

/-- **A regular bottom entry at a top cell makes the bottom bundle point-regular.** -/
theorem isPointRegular_bottom {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) {t : F}
    (ht : IsTop t) (h0 : T.dimSig t 0 = 1) : T.uncons.2.1.IsPointRegular := by
  refine ⟨T.subsingleton_bottom_of_isTop ht h0, fun a => ?_⟩
  rw [← cons_uncons T, dimSig_cons] at h0
  exact T.uncons.2.1.dim_eq_one_of_le (isTop_proj _ ht a) h0

/-! ### Shifts -/

section Shift

variable {n : ℕ} {F : PartOrd.{u}}

/-- **The `k`-fold shift** of a tower: `k` unit bundles underneath. -/
def shift (T : STower B (n + 1) F) : (k : ℕ) → STower B (n + k + 1) F
  | 0 => T
  | k + 1 => STower.cons (Bundle.unit B) (shift T k)

/-- The bottom `k` entries of a signature in the `k`-fold shift are regular. -/
theorem dimSig_shift_lt (T : STower B (n + 1) F) (k : ℕ) (y : F) (i : Fin (n + k + 1))
    (hi : (i : ℕ) < k) : (T.shift k).dimSig y i = 1 := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    change (STower.cons (Bundle.unit B) (T.shift k)).dimSig y i = 1
    rw [dimSig_cons]
    rcases i with ⟨_ | i, hi'⟩
    · rfl
    · exact ih ⟨i, by omega⟩ (by simp at hi; omega)

/-- Above the bottom `k` entries, the `k`-fold shift has the signature of the tower. -/
theorem dimSig_shift_add (T : STower B (n + 1) F) (k : ℕ) (y : F) (i : Fin (n + 1)) :
    (T.shift k).dimSig y ⟨k + i, by omega⟩ = T.dimSig y i := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    change (STower.cons (Bundle.unit B) (T.shift k)).dimSig _ _ = _
    rw [dimSig_cons]
    have : (⟨k + 1 + i, by omega⟩ : Fin (n + k + 1 + 1)) = Fin.succ ⟨k + i, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Fin.cons_succ]
    exact ih

end Shift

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

/-! ### Labelled towers with a bundle underneath -/

/-- Put a bundle underneath a labelled tower. -/
def cons (p : Bundle B E) (A : LSTower E n C) : LSTower B (n + 1) C :=
  ⟨A.top, STower.cons p A.tower, A.label⟩

/-- Labelled coarsenings extend under a common bottom bundle. -/
def Coarsening.cons (p : Bundle B E) {A D : LSTower E n C} (c : Coarsening A D) :
    Coarsening (A.cons p) (D.cons p) :=
  ⟨c.toFun, c.isCoarsening.cons p, c.label⟩

/-- Labelled coarsenings under a common bottom bundle. -/
def Coarsening.ofCons (p : Bundle B E) {A D : LSTower E n C} (c : Coarsening (A.cons p) (D.cons p)) :
    Coarsening A D :=
  ⟨c.toFun, STower.IsCoarsening.of_cons p c.isCoarsening, c.label⟩

/-- The identity from a point-regular bottom bundle to the rebased unit bundle. -/
noncomputable def toUnitCons {p : Bundle B E} (hp : p.IsPointRegular) (A : LSTower E (n + 1) C) :
    Coarsening (A.cons p) ((A.rebase hp.orderIso).cons (Bundle.unit B)) :=
  ⟨OrderHom.id, STower.isCoarsening_cons_unit hp A.tower, rfl⟩

/-- The identity from the rebased unit bundle back to a point-regular bottom bundle. -/
noncomputable def ofUnitCons {p : Bundle B E} (hp : p.IsPointRegular) (A : LSTower E (n + 1) C) :
    Coarsening ((A.rebase hp.orderIso).cons (Bundle.unit B)) (A.cons p) :=
  ⟨OrderHom.id, STower.isCoarsening_unit_cons hp A.tower, rfl⟩

/-- **Normality passes to the tower above a bottom bundle.** -/
theorem IsNormal.of_cons {p : Bundle B E} {A : LSTower E n C} (h : (A.cons p).IsNormal) :
    A.IsNormal := fun R => by
  obtain ⟨k, ek⟩ := h ⟨_, R.map.cons p⟩
  refine ⟨k.ofCons p, Coarsening.ext fun a => ?_⟩
  have := DFunLike.congr_fun (congrArg Coarsening.toFun ek) a
  exact this

/-- **A normal tower with a point-regular bundle underneath is normal.**  A coarsening out of
`cons p A` has a point-regular bottom bundle `q` too; reading both bottoms as rebased unit
bundles, it becomes a coarsening of the rebased upper towers, which inverts by normality. -/
theorem IsNormal.cons {p : Bundle B E} (hp : p.IsPointRegular) {A : LSTower E (n + 1) C}
    (h : A.IsNormal) : (A.cons p).IsNormal := fun R => by
  set q := R.tgt.tower.uncons.2.1
  set W := R.tgt.tower.uncons.2.2
  have hRW : STower.cons q W = R.tgt.tower := STower.cons_uncons _
  let D : LSTower R.tgt.tower.uncons.1 (n + 1) C := ⟨R.tgt.top, W, R.tgt.label⟩
  let i : Coarsening R.tgt (D.cons q) :=
    ⟨OrderHom.id, by rw [show (D.cons q).tower = R.tgt.tower from hRW]; exact .id _, rfl⟩
  let i' : Coarsening (D.cons q) R.tgt :=
    ⟨OrderHom.id, by rw [show (D.cons q).tower = R.tgt.tower from hRW]; exact .id _, rfl⟩
  obtain ⟨c₀, hc₀⟩ := STower.IsCoarsening.bottom (R.map.comp i).isCoarsening
  have hq : q.IsPointRegular := hc₀.isPointRegular hp
  let g : Coarsening (A.rebase hp.orderIso) (D.rebase hq.orderIso) :=
    Coarsening.ofCons (Bundle.unit B)
      ((((ofUnitCons hp A).comp R.map).comp i).comp (toUnitCons hq D))
  obtain ⟨k, ek⟩ := (h.rebase hp.orderIso) ⟨_, g⟩
  refine ⟨((i.comp (toUnitCons hq D)).comp (k.cons (Bundle.unit B))).comp (ofUnitCons hp A),
    Coarsening.ext fun a => ?_⟩
  have := DFunLike.congr_fun (congrArg Coarsening.toFun ek) a
  exact this

/-- For point-regular bottom bundles, normality is that of the tower above. -/
theorem isNormal_cons_iff {p : Bundle B E} (hp : p.IsPointRegular) {A : LSTower E (n + 1) C} :
    (A.cons p).IsNormal ↔ A.IsNormal :=
  ⟨IsNormal.of_cons, IsNormal.cons hp⟩

/-! ### Isomorphisms -/

/-- A coarsening with a two-sided inverse on total posets is an isomorphism. -/
lemma Coarsening.isIso_of_inverse {A D : LSTower B n C} (c : Coarsening A D) (d : Coarsening D A)
    (h : ∀ a, d.toFun (c.toFun a) = a) : c.IsIso :=
  Coarsening.isIso_of_comp_eq_id (Coarsening.ext h)

/-- **Normality is invariant under isomorphism.** -/
theorem IsNormal.of_isIso {A D : LSTower B n C} (hA : A.IsNormal) {c : Coarsening A D}
    (hc : c.IsIso) : D.IsNormal := fun R => by
  obtain ⟨d, hcd, hdc⟩ := hc
  obtain ⟨h, eh⟩ := hA ⟨_, c.comp R.map⟩
  refine ⟨h.comp c, Coarsening.ext fun b => ?_⟩
  have e₁ : h.toFun (R.map.toFun (c.toFun (d.toFun b))) = d.toFun b :=
    DFunLike.congr_fun (congrArg Coarsening.toFun eh) (d.toFun b)
  have e₂ : c.toFun (d.toFun b) = b := DFunLike.congr_fun (congrArg Coarsening.toFun hdc) b
  rw [e₂] at e₁
  show c.toFun (h.toFun (R.map.toFun b)) = b
  rw [e₁, e₂]

/-- Isomorphisms do not change dimension signatures. -/
lemma Coarsening.IsIso.dimSig_eq {A D : LSTower B n C} {c : Coarsening A D} (hc : c.IsIso)
    (a : A.top) : D.tower.dimSig (c.toFun a) = A.tower.dimSig a := by
  obtain ⟨d, hcd, -⟩ := hc
  refine le_antisymm ?_ (c.dimSig_le a)
  have := d.dimSig_le (c.toFun a)
  rwa [show d.toFun (c.toFun a) = a from DFunLike.congr_fun (congrArg Coarsening.toFun hcd) a]
    at this

/-! ### Shifts -/

/-- **The `k`-fold shift** of a labelled tower: `k` unit bundles underneath (Wei
`Shift.labelled`). -/
def shift (k : ℕ) (U : LSTower B (n + 1) C) : LSTower B (n + k + 1) C :=
  ⟨U.top, U.tower.shift k, U.label⟩

lemma shift_succ (k : ℕ) (U : LSTower B (n + 1) C) :
    U.shift (k + 1) = (U.shift k).cons (Bundle.unit B) := rfl

/-- Shifting preserves and reflects normality. -/
theorem isNormal_shift_iff (k : ℕ) {U : LSTower B (n + 1) C} : (U.shift k).IsNormal ↔ U.IsNormal := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shift_succ, isNormal_cons_iff (Bundle.isPointRegular_unit B), ih]

/-- **Splitting off regular bottom levels.**  If a labelled tower has a top cell whose signature
is regular at the bottom `k` levels, it is isomorphic to the `k`-fold shift of a tower over the
same base (Wei `ReducedLocalBrace.reduced_shift`). -/
theorem exists_isIso_shift (k : ℕ) (S : LSTower B (n + k + 1) C) {t : S.top} (ht : IsTop t)
    (hsig : ∀ i : Fin (n + k + 1), (i : ℕ) < k → S.tower.dimSig t i = 1) :
    ∃ (U : LSTower B (n + 1) C) (c : Coarsening S (U.shift k)), c.IsIso := by
  induction k with
  | zero => exact ⟨S, Coarsening.id S, Coarsening.isIso_of_inverse _ (Coarsening.id S) fun _ => rfl⟩
  | succ k ih =>
    have hp := S.tower.isPointRegular_bottom ht (hsig 0 (Nat.succ_pos k))
    set p := S.tower.uncons.2.1
    have hS : STower.cons p S.tower.uncons.2.2 = S.tower := STower.cons_uncons _
    let S₁ : LSTower S.tower.uncons.1 (n + k + 1) C := ⟨S.top, S.tower.uncons.2.2, S.label⟩
    let i : Coarsening S (S₁.cons p) :=
      ⟨OrderHom.id, by rw [show (S₁.cons p).tower = S.tower from hS]; exact .id _, rfl⟩
    let i' : Coarsening (S₁.cons p) S :=
      ⟨OrderHom.id, by rw [show (S₁.cons p).tower = S.tower from hS]; exact .id _, rfl⟩
    have hsig₁ : ∀ j : Fin (n + k + 1), (j : ℕ) < k →
        (S₁.rebase hp.orderIso).tower.dimSig t j = 1 := by
      intro j hj
      change (S.tower.uncons.2.2.rebase hp.orderIso).dimSig t j = 1
      rw [STower.dimSig_rebase]
      have := hsig j.succ (by simp; omega)
      rw [← hS, STower.dimSig_cons, Fin.cons_succ] at this
      exact this
    obtain ⟨U, c, d, hcd, -⟩ := ih (S₁.rebase hp.orderIso) (t := t) ht hsig₁
    refine ⟨U, (i.comp (toUnitCons hp S₁)).comp (c.cons (Bundle.unit B)),
      Coarsening.isIso_of_inverse _ (((d.cons (Bundle.unit B)).comp (ofUnitCons hp S₁)).comp i')
        fun a => ?_⟩
    exact DFunLike.congr_fun (congrArg Coarsening.toFun hcd) a

/-! ### Reduced braces -/

/-- In a transversal signature of total dimension `k`, exactly the bottom `k` entries are
regular. -/
lemma _root_.FCT.Truss.IsTransversal.apply_eq {m k : ℕ} {s : Fin m → Fin 2} (hs : IsTransversal s)
    (hk : totalDim s = k) (i : Fin m) : s i = if (i : ℕ) < k then 1 else 0 := by
  have := hs i
  rw [hk] at this
  split_ifs at this ⊢ with h
  · exact Fin.ext this
  · exact Fin.ext this

/-- **The reduced brace** (Wei Prop 3.33, the shift and normality clauses; TT
`ReducedLocalBrace.reduced_shift`, `reduced_normal`, `reduced_apex_top`, `reduced_apex_dimsig`,
`reduced_apex_label`).  If the transverse signature of `x` is transversal of total dimension
`k`, the normal form of the local brace of `x` is isomorphic to the `k`-fold shift of a normal
tower `U` over the same base.  The apex of `U`, the image of `x`, is a top cell, singular at every
level, and carries the label of `x`. -/
theorem exists_reducedBrace {k : ℕ} (A : LSTower B (n + k + 1) C) (x : A.top)
    (hx : IsTransversal (A.tdimSig x)) (hk : totalDim (A.tdimSig x) = k) :
    ∃ (U : LSTower (PartOrd.of (Set.Iic (A.tower.proj x))) (n + 1) C)
      (c : Coarsening (A.localBraceOver x _ rfl).nf.tgt (U.shift k)),
      c.IsIso ∧ U.IsNormal ∧
      IsTop (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) ∧
      (∀ i, U.tower.dimSig (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) i = 0) ∧
      U.label.obj (c.toFun ((A.localBraceOver x _ rfl).nf.map.toFun (A.apex x))) = A.label.obj x := by
  set L := A.localBraceOver x _ rfl
  set t := L.nf.map.toFun (A.apex x)
  have ht : IsTop t := A.isTop_map_apex x rfl _
  have hsig : L.nf.tgt.tower.dimSig t = A.tdimSig x := rfl
  obtain ⟨U, c, hc⟩ := exists_isIso_shift k L.nf.tgt ht fun i hi => by
    rw [hsig, IsTransversal.apply_eq hx hk, ite_eq_left hi]
  have hU : U.IsNormal :=
    (isNormal_shift_iff k).1 ((isNormal_tgt_of_isTop L.isTop_nf).of_isIso hc)
  refine ⟨U, c, hc, hU, fun b => ?_, fun i => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := c.surjective b
    exact c.toFun.monotone (ht a)
  · have h₁ := STower.dimSig_shift_add U.tower k (c.toFun t) i
    have h₂ := congrFun (hc.dimSig_eq t) ⟨k + i, by omega⟩
    change (U.tower.shift k).dimSig (c.toFun t) _ = _ at h₂
    rw [h₁, hsig, IsTransversal.apply_eq hx hk, ite_eq_right (by simp)] at h₂
    exact h₂
  · have h₁ := congrArg (fun F => F.obj t) c.label
    have h₂ := congrArg (fun F => F.obj (A.apex x)) L.nf.map.label
    exact h₁.trans h₂

end LSTower

/-! ### Checks -/

namespace Checks

open LSTower

/-- The bottom entry of a one-fold shift is regular, and the entry above it is the tower's. -/
example {B : PartOrd.{0}} (U : LSTower B 1 Bool) (y : U.top) :
    (U.shift 1).tower.dimSig y 0 = 1 ∧ (U.shift 1).tower.dimSig y 1 = U.tower.dimSig y 0 :=
  ⟨STower.dimSig_shift_lt U.tower 1 y 0 (by decide), STower.dimSig_shift_add U.tower 1 y 0⟩

/-- Shifting the empty tangle keeps it normal exactly when it was. -/
example {B : PartOrd.{0}} (k : ℕ) :
    ((empty B 1).shift k).IsNormal ↔ (empty B 1).IsNormal := isNormal_shift_iff k

end Checks

end FCT.Truss
