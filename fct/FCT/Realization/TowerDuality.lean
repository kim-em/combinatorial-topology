module

public import FCT.Realization.FullTower
public import FCT.Realization.ConservativityOpenTower
public import FCT.Geometry.Blocks

/-!
# Duality of truss towers and of their maps

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Defs 2.206, 2.207, Obs 2.209 and
Rmk 2.210, unlabelled: dualising every bundle of an `n`-truss tower exchanges closed and open
trusses and singular and regular maps.
This is the truss side of the duality of meshes, Cor 4.72 (FCT/Realization/MeshDuality.lean).

* `Bundle.HomOver.dual`, `Bundle.HomOver.undual`, `Bundle.HomOver.dualEquiv`: maps of 1-truss
  bundles over a base map dualise to maps over the dual base map, with the same function;
  `isRegular_dual_iff`, `isSingular_dual_iff`.
* **`Tower.dual`** (levelwise `Bundle.dual`, with base `Bᵒᵈ`), **`Tower.Hom.dual`**,
  `Tower.Hom.undual`, **`Tower.Hom.dualEquiv : T.Hom T' α ≃ T.dual.Hom T'.dual α.dual`**, which
  exchanges singular and regular maps (`Tower.Hom.isRegular_dual_iff`, `isSingular_dual_iff`),
  and is functorial (`Tower.Hom.dual_id`, `dual_comp`).
* `Tower.IsClosed.dual`, `Tower.IsOpen.dual`: duals of closed towers are open and conversely;
  `Tower.isClosed_reBase`.
* `Bundle.IsoOver.dual`, **`Tower.Iso.dual`**, and **`Tower.dualDualIso`**: dualising twice gives
  back the tower, up to the canonical isomorphism `Bᵒᵈᵒᵈ ≃o B`.
* **`Tower.Hom.conj`**: maps of towers transported along isomorphisms of source and target, with
  `Tower.Hom.conj_conj_symm_eqv`, `conj_symm_conj_eqv`, `conj_comp_eqv`, and `Tower.Hom.conjEquiv`,
  preserving singular and regular maps (`isSingular_conj_iff`, `isRegular_conj_iff`); the result is
  a natural square
  (`Tower.Hom.isNatSq_conj`).
-/

@[expose] public section

namespace FCT.Truss

open OrderDual

universe u u'

/-! ### Duals of bundle maps over a base map -/

namespace Bundle

private lemma fin2_one_sub_le_iff (i j : Fin 2) : 1 - i ≤ 1 - j ↔ j ≤ i := by
  rcases OneTrussStr.fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases OneTrussStr.fin2_eq_zero_or_one j with rfl | rfl <;> decide

namespace HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- **The dual of a map of 1-truss bundles over a base map**: the same function, between the dual
bundles, over the dual base map. -/
def dual (c : p.HomOver p' a) : p.dual.HomOver p'.dual (OrderHom.dual a) where
  toFun := OrderHom.dual c.toFun
  proj_toFun e := congrArg toDual (c.proj_toFun (ofDual e))
  frame_mono x _ _ h := c.frame_mono (ofDual x) h

@[simp] lemma dual_toFun (c : p.HomOver p' a) (e : Fᵒᵈ) :
    c.dual.toFun e = toDual (c.toFun (ofDual e)) := rfl

/-- A map of the dual bundles over the dual base map, read on the original bundles. -/
def undual (c : p.dual.HomOver p'.dual (OrderHom.dual a)) : p.HomOver p' a where
  toFun := OrderHom.dual.symm c.toFun
  proj_toFun e := congrArg ofDual (c.proj_toFun (toDual e))
  frame_mono x _ _ h := c.frame_mono (toDual x) h

@[simp] lemma undual_toFun (c : p.dual.HomOver p'.dual (OrderHom.dual a)) (e : F) :
    c.undual.toFun e = ofDual (c.toFun (toDual e)) := rfl

/-- Maps over a base map are in bijection with maps of the dual bundles over the dual base map. -/
def dualEquiv : p.HomOver p' a ≃ p.dual.HomOver p'.dual (OrderHom.dual a) where
  toFun := dual
  invFun := undual
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl

/-- **Dualisation turns singular maps into regular maps.** -/
theorem isRegular_dual_iff (c : p.HomOver p' a) : c.dual.IsRegular ↔ c.IsSingular :=
  ⟨fun h e ↦ (fin2_one_sub_le_iff _ _).1 (h (toDual e)),
    fun h e ↦ (fin2_one_sub_le_iff _ _).2 (h (ofDual e))⟩

/-- **Dualisation turns regular maps into singular maps.** -/
theorem isSingular_dual_iff (c : p.HomOver p' a) : c.dual.IsSingular ↔ c.IsRegular :=
  ⟨fun h e ↦ (fin2_one_sub_le_iff _ _).1 (h (toDual e)),
    fun h e ↦ (fin2_one_sub_le_iff _ _).2 (h (ofDual e))⟩

end HomOver

/-! ### Duals of isomorphisms -/

namespace IsoOver

variable {B E : Type u} [PartialOrder B] [PartialOrder E] {B' E' : Type u'} [PartialOrder B']
  [PartialOrder E'] {p : Bundle B E} {p' : Bundle B' E'} {α : B ≃o B'}

/-- **The dual of an isomorphism of bundles**, over the dual isomorphism of bases. -/
def dual (c : p.IsoOver p' α) : p.dual.IsoOver p'.dual (OrderIso.dual α) where
  toOrderIso := OrderIso.dual c.toOrderIso
  proj_apply e := congrArg toDual (c.proj_apply (ofDual e))
  frame_iff s t := c.frame_iff (b := ofDual _) ⟨ofDual s.1, s.2⟩ ⟨ofDual t.1, t.2⟩
  dim_eq e := congrArg (1 - ·) (c.dim_eq (ofDual e))

@[simp] lemma dual_toOrderIso (c : p.IsoOver p' α) :
    c.dual.toOrderIso = OrderIso.dual c.toOrderIso := rfl

variable (p) in
/-- Dualising a bundle twice gives it back, over `Bᵒᵈᵒᵈ ≃o B`. -/
def dualDual : p.dual.dual.IsoOver p (OrderIso.dualDual B).symm where
  toOrderIso := (OrderIso.dualDual E).symm
  proj_apply _ := rfl
  frame_iff _ _ := Iff.rfl
  dim_eq e := (p.dual_dual_dim e).symm

end IsoOver

end Bundle

/-! ### Duals of towers -/

namespace Tower

/-- The dual of a monotone map of bundled posets, between the bundled order duals. -/
def dualMap {B B' : PartOrd.{u}} (α : B →o B') : PartOrd.of Bᵒᵈ →o PartOrd.of B'ᵒᵈ :=
  ⟨fun x ↦ toDual (α (ofDual x)), fun _ _ h ↦ α.monotone h⟩

@[simp] lemma dualMap_apply {B B' : PartOrd.{u}} (α : B →o B') (x : Bᵒᵈ) :
    dualMap α x = toDual (α (ofDual x)) := rfl

/-- The dual of an order isomorphism of bundled posets, between the bundled order duals. -/
def dualIso {B : PartOrd.{u}} {B' : PartOrd.{u'}} (α : B ≃o B') :
    PartOrd.of Bᵒᵈ ≃o PartOrd.of B'ᵒᵈ where
  toFun x := toDual (α (ofDual x))
  invFun x := toDual (α.symm (ofDual x))
  left_inv x := congrArg toDual (α.symm_apply_apply (ofDual x))
  right_inv x := congrArg toDual (α.apply_symm_apply (ofDual x))
  map_rel_iff' := α.le_iff_le

@[simp] lemma dualIso_apply {B : PartOrd.{u}} {B' : PartOrd.{u'}} (α : B ≃o B') (x : Bᵒᵈ) :
    dualIso α x = toDual (α (ofDual x)) := rfl

/-- The bundled order bidual is the poset. -/
def dualDualBase (B : PartOrd.{u}) : PartOrd.of (PartOrd.of Bᵒᵈ)ᵒᵈ ≃o B where
  toFun x := ofDual (ofDual x)
  invFun x := toDual (toDual x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **The dual tower** (DD arXiv:2112.14700 Def 2.206, unlabelled): dualise every bundle; the base
becomes `Bᵒᵈ`. -/
def dual : {n : ℕ} → {B : PartOrd.{u}} → Tower n B → Tower n (PartOrd.of Bᵒᵈ)
  | 0, _, _ => PUnit.unit
  | _ + 1, _, ⟨E, p, t⟩ => ⟨PartOrd.of Eᵒᵈ, p.dual, dual t⟩

/-- **The dual of a map of towers**: levelwise `Bundle.HomOver.dual`. -/
def Hom.dual : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → T.dual.Hom T'.dual (dualMap α)
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => ⟨c.dual, Hom.dual h⟩

/-- A map of dual towers over a dual base map, read on the original towers. -/
def Hom.undual : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.dual.Hom T'.dual (dualMap α) → T.Hom T' α
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => ⟨c.undual, Hom.undual (α := c.undual.toFun) h⟩

theorem Hom.undual_dual : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → (h : T.Hom T' α) → h.dual.undual = h
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => by
    simp only [Hom.dual, Hom.undual]
    exact Sigma.ext rfl (heq_of_eq (Hom.undual_dual h))

theorem Hom.dual_undual : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → (h : T.dual.Hom T'.dual (dualMap α)) → (Hom.undual h).dual = h
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => by
    simp only [Hom.dual, Hom.undual]
    exact Sigma.ext rfl (heq_of_eq (Hom.dual_undual (α := c.undual.toFun) h))

/-- **Maps of towers are in bijection with maps of their duals.** -/
def Hom.dualEquiv {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'} {α : B →o B'} :
    T.Hom T' α ≃ T.dual.Hom T'.dual (dualMap α) where
  toFun := Hom.dual
  invFun := Hom.undual
  left_inv := Hom.undual_dual
  right_inv := Hom.dual_undual

theorem Hom.dual_id : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) →
    (Hom.id T).dual = Hom.id T.dual
  | 0, _, _ => rfl
  | _ + 1, _, ⟨_, _, t⟩ => by
    simp only [Hom.dual, Hom.id]
    exact Sigma.ext rfl (heq_of_eq (Hom.dual_id t))

theorem Hom.dual_comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} → (h : T.Hom T' α) →
    (k : T'.Hom T'' β) → (h.comp k).dual = h.dual.comp k.dual
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ => by
    simp only [Hom.dual, Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (Hom.dual_comp h k))

/-- **Duals of singular maps are regular.** -/
theorem Hom.isRegular_dual_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (h : T.Hom T' α) → h.dual.IsRegular ↔ h.IsSingular
  | 0, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ =>
    and_congr c.isRegular_dual_iff (Hom.isRegular_dual_iff h)

/-- **Duals of regular maps are singular.** -/
theorem Hom.isSingular_dual_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (h : T.Hom T' α) → h.dual.IsSingular ↔ h.IsRegular
  | 0, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ =>
    and_congr c.isSingular_dual_iff (Hom.isSingular_dual_iff h)

/-- **The dual of a closed tower is open.** -/
theorem IsClosed.dual : {n : ℕ} → {B : PartOrd.{0}} → {T : Tower n B} → T.IsClosed →
    T.dual.IsOpen
  | 0, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, _⟩, ⟨hp, ht⟩ =>
    ⟨fun x ↦ (p.dual_fibre_isOpen_iff x).2 (hp _), IsClosed.dual ht⟩

/-- **The dual of an open tower is closed.** -/
theorem IsOpen.dual : {n : ℕ} → {B : PartOrd.{0}} → {T : Tower n B} → T.IsOpen →
    T.dual.IsClosed
  | 0, _, _, _ => trivial
  | _ + 1, _, ⟨_, p, _⟩, ⟨hp, ht⟩ =>
    ⟨fun x ↦ (p.dual_fibre_isClosed_iff x).2 (hp _), IsOpen.dual ht⟩

/-- Rebasing keeps closedness. -/
theorem isClosed_reBase : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Tower n B) →
    (α : B' ≃o B) → t.IsClosed → (t.reBase α).IsClosed
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, _, ⟨hp, ht⟩ =>
    ⟨fun _ ↦ (OneTrussStr.isClosed_ofOrderIso _).2 (hp _), ht⟩

/-- **The dual of an isomorphism of towers.** -/
def Iso.dual : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → Tower.Iso t t' α → Tower.Iso t.dual t'.dual (dualIso α)
  | 0, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, I⟩ => ⟨c.dual, Iso.dual I⟩

/-- **Dualising a tower twice gives it back**, over `Bᵒᵈᵒᵈ ≃o B`. -/
def dualDualIso : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) →
    Tower.Iso t.dual.dual t (dualDualBase B)
  | 0, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩ => ⟨Bundle.IsoOver.dualDual p, dualDualIso t⟩

end Tower

/-! ### Transporting maps along isomorphisms -/

namespace Bundle.HomOver

variable {B E B' E' : Type u} [PartialOrder B] [PartialOrder E] [PartialOrder B'] [PartialOrder E']
  {C D C' D' : Type u'} [PartialOrder C] [PartialOrder D] [PartialOrder C'] [PartialOrder D']
  {p : Bundle B E} {p' : Bundle B' E'} {q : Bundle C D} {q' : Bundle C' D'} {a : B →o B'}
  {β : B ≃o C} {β' : B' ≃o C'}

/-- **A map of bundles transported along isomorphisms** of source and target, over a base map
`a'` making the square of base maps commute. -/
def conj (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β') (a' : C →o C')
    (ha : ∀ x, a' (β x) = β' (a x)) : q.HomOver q' a' where
  toFun := ⟨fun e ↦ i'.toOrderIso (c.toFun (i.toOrderIso.symm e)),
    fun _ _ h ↦ i'.toOrderIso.monotone (c.toFun.monotone (i.toOrderIso.symm.monotone h))⟩
  proj_toFun e := by
    change q'.proj (i'.toOrderIso _) = _
    rw [i'.proj_apply, c.proj_toFun, ← ha, ← i.proj_apply, OrderIso.apply_symm_apply]
  frame_mono x s t h := by
    have hs : p.proj (i.toOrderIso.symm s.1) = β.symm x := (i.symm.proj_apply s.1).trans
      (congrArg β.symm s.2)
    have ht : p.proj (i.toOrderIso.symm t.1) = β.symm x := (i.symm.proj_apply t.1).trans
      (congrArg β.symm t.2)
    have h₁ := (i.symm.frame_iff' (b := x) (b' := β.symm x) rfl s t).2 h
    have h₂ := c.frame_mono (β.symm x) (s := ⟨_, hs⟩) (t := ⟨_, ht⟩) h₁
    have hx : a' x = β' (a (β.symm x)) := by rw [← ha, OrderIso.apply_symm_apply]
    exact (i'.frame_iff' (b := a (β.symm x)) hx ⟨_, (c.proj_toFun _).trans (congrArg a hs)⟩
      ⟨_, (c.proj_toFun _).trans (congrArg a ht)⟩).2 h₂

@[simp] lemma conj_toFun (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) (e : D) :
    (c.conj i i' a' ha).toFun e = i'.toOrderIso (c.toFun (i.toOrderIso.symm e)) := rfl

theorem isSingular_conj_iff (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsSingular ↔ c.IsSingular := by
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · have := h (i.toOrderIso e)
    rwa [conj_toFun, OrderIso.symm_apply_apply, i'.dim_eq, i.dim_eq] at this
  · have he := i.dim_eq (i.toOrderIso.symm e)
    rw [OrderIso.apply_symm_apply] at he
    rw [conj_toFun, i'.dim_eq, he]
    exact h _

theorem isRegular_conj_iff (c : p.HomOver p' a) (i : p.IsoOver q β) (i' : p'.IsoOver q' β')
    (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x)) :
    (c.conj i i' a' ha).IsRegular ↔ c.IsRegular := by
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · have := h (i.toOrderIso e)
    rwa [conj_toFun, OrderIso.symm_apply_apply, i'.dim_eq, i.dim_eq] at this
  · have he := i.dim_eq (i.toOrderIso.symm e)
    rw [OrderIso.apply_symm_apply] at he
    rw [conj_toFun, i'.dim_eq, he]
    exact h _

end Bundle.HomOver

namespace Tower

/-- **A map of towers transported along isomorphisms** of source and target, over a base map `a'`
making the square of base maps commute. -/
def Hom.conj : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} → {T : Tower n B} →
    {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} → {β : B ≃o C} →
    {β' : B' ≃o C'} → T.Hom T' a → Tower.Iso T S β → Tower.Iso T' S' β' → (a' : C →o C') →
    (∀ x, a' (β x) = β' (a x)) → S.Hom S' a'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, a', ha =>
    ⟨c.conj i i' a' ha, Hom.conj h I I' _ fun e ↦ by
      change i'.toOrderIso (c.toFun (i.toOrderIso.symm (i.toOrderIso e))) = _
      rw [OrderIso.symm_apply_apply]⟩

/-- **Transported maps form natural squares.** -/
theorem Hom.isNatSq_conj : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    Hom.IsNatSq h I I' (h.conj I I' a' ha)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, _, _ =>
    ⟨fun e ↦ by
      change _ = i'.toOrderIso (c.toFun (i.toOrderIso.symm (i.toOrderIso e)))
      rw [OrderIso.symm_apply_apply], Hom.isNatSq_conj h I I' _ _⟩

theorem Hom.conj_conj_symm_eqv : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : C →o C'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : S.Hom S' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : B →o B') → (ha : ∀ x, a' (β.symm x) = β'.symm (a x)) →
    (a₂ : C →o C') → (ha' : ∀ x, a₂ (β x) = β' (a' x)) →
    ((h.conj I.symm I'.symm a' ha).conj I I' a₂ ha').Eqv h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, _, _, _, _ =>
    ⟨fun e ↦ by
      change i'.toOrderIso (i'.toOrderIso.symm (c.toFun (i.toOrderIso.symm.symm
        (i.toOrderIso.symm e)))) = c.toFun e
      rw [OrderIso.apply_symm_apply, OrderIso.symm_symm, OrderIso.apply_symm_apply],
      Hom.conj_conj_symm_eqv h I I' _ _ _ _⟩

theorem Hom.conj_symm_conj_eqv : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    (a₂ : B →o B') → (ha' : ∀ x, a₂ (β.symm x) = β'.symm (a' x)) →
    ((h.conj I I' a' ha).conj I.symm I'.symm a₂ ha').Eqv h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, _, _, _, _ =>
    ⟨fun e ↦ by
      change i'.toOrderIso.symm (i'.toOrderIso (c.toFun (i.toOrderIso.symm
        (i.toOrderIso.symm.symm e)))) = c.toFun e
      rw [OrderIso.symm_apply_apply, OrderIso.symm_symm, OrderIso.symm_apply_apply],
      Hom.conj_symm_conj_eqv h I I' _ _ _ _⟩

/-- **Maps of towers transported along isomorphisms**: a bijection. -/
def Hom.conjEquiv {n : ℕ} {B B' : PartOrd.{u}} {C C' : PartOrd.{u'}} {T : Tower n B}
    {T' : Tower n B'} {S : Tower n C} {S' : Tower n C'} {β : B ≃o C} {β' : B' ≃o C'}
    (I : Tower.Iso T S β) (I' : Tower.Iso T' S' β')
    (a : B →o B') (a' : C →o C') (ha : ∀ x, a' (β x) = β' (a x))
    (ha' : ∀ x, a (β.symm x) = β'.symm (a' x)) : T.Hom T' a ≃ S.Hom S' a' where
  toFun h := h.conj I I' a' ha
  invFun h := h.conj I.symm I'.symm a ha'
  left_inv h := Hom.eq_of_eqv _ _ (Hom.conj_symm_conj_eqv h I I' a' ha a ha')
  right_inv h := Hom.eq_of_eqv _ _ (Hom.conj_conj_symm_eqv h I I' a ha' a' ha)

theorem Hom.isSingular_conj_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    (h.conj I I' a' ha).IsSingular ↔ h.IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, a', ha =>
    and_congr (c.isSingular_conj_iff i i' a' ha) (Hom.isSingular_conj_iff h I I' _ _)

theorem Hom.isRegular_conj_iff : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    (h.conj I I' a' ha).IsRegular ↔ h.IsRegular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨c, h⟩, ⟨i, I⟩,
    ⟨i', I'⟩, a', ha =>
    and_congr (c.isRegular_conj_iff i i' a' ha) (Hom.isRegular_conj_iff h I I' _ _)

/-- **Transport along isomorphisms preserves composition.** -/
theorem Hom.conj_comp_eqv : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {C C' C'' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {T'' : Tower n B''} → {S : Tower n C} →
    {S' : Tower n C'} → {S'' : Tower n C''} → {a : B →o B'} → {b : B' →o B''} → {β : B ≃o C} →
    {β' : B' ≃o C'} → {β'' : B'' ≃o C''} → (h : T.Hom T' a) → (k : T'.Hom T'' b) →
    (I : Tower.Iso T S β) → (J : Tower.Iso T' S' β') → (K : Tower.Iso T'' S'' β'') →
    (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) → (b' : C' →o C'') →
    (hb : ∀ x, b' (β' x) = β'' (b x)) → (c'' : C →o C'') →
    (hc : ∀ x, c'' (β x) = β'' (b.comp a x)) →
    ((h.comp k).conj I K c'' hc).Eqv ((h.conj I J a' ha).comp (k.conj J K b' hb))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    trivial
  | _ + 1, _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩,
    _, _, _, _, _, ⟨c, h⟩, ⟨d, k⟩, ⟨i, I⟩, ⟨j, J⟩, ⟨l, K⟩, _, _, _, _, _, _ =>
    ⟨fun e ↦ by
      change l.toOrderIso (d.toFun (c.toFun (i.toOrderIso.symm e))) =
        l.toOrderIso (d.toFun (j.toOrderIso.symm (j.toOrderIso (c.toFun (i.toOrderIso.symm e)))))
      rw [OrderIso.symm_apply_apply],
      Hom.conj_comp_eqv h k I J K _ _ _ _ _ _⟩

end Tower

end FCT.Truss
