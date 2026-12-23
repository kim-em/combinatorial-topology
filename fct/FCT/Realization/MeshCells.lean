module

public import FCT.Realization.MeshDuality
public import FCT.Geometry.IntegralMaps

/-!
# Closed meshes and flat framed regular cell complexes

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Cor 4.70 and Cor 4.129: the
weak equivalence of closed meshes and closed trusses (Thm 4.69) composed with the equivalence of
closed trusses and flat framed regular cell complexes (Thm 3.2, F1's `ClTruss.flEquivalence`).

**The bridge.** F1 states Thm 3.2 for `FCT.Geometry.ClTruss`, closed snoc towers
(`FCT.Truss.STower`) over the point with singular maps given by their top total maps
(`STower.IsSingMap`); the mesh side uses cons towers `FCT.Truss.Tower` with levelwise maps
`Tower.Hom` over the identity of the point. This file identifies the two.

* `Tower.Hom.top`, the top total map, with `top_id`, `top_comp`, `Tower.Iso.top`, `top_conj`,
  `top_conj_id`, `top_eq_of_eqv`; `Tower.Hom.isSingular_id`, `Tower.Hom.IsSingular.comp`;
  **`Tower.Hom.eqv_of_top_eq`** (maps of towers are determined by their top maps) and
  `Tower.Hom.base_inv`.
* **`Tower.Hom.toIso`**: mutually inverse singular maps of towers give an isomorphism of towers.
* `STower.IsSingMapOver` (singular maps of snoc towers over a base map), `isSingMap_iff`,
  `isSingMapOver_cons`, and **`STower.isSingMapOver_toSnoc_iff`**: a map of top posets is the top of
  a singular map of snoc towers exactly when it is the top of a singular map of towers.
* `STower.isFibClosed_cons`, `Tower.isFibClosed_toSnoc`, `STower.isClosed_toTower`.
* **`ClTruss.ofTower`**, `ClTruss.exists_eq_ofTower` (every closed truss is one), and
  **`ClTruss.homEquiv`**: singular maps in `ClTruss` are the singular maps of towers over the
  identity, compatibly with composition (`homEquiv_comp`); `ClTruss.isoOfTowerIso` and
  `ClTruss.nonempty_towerIso_of_iso`.

**The corollary.**

* `NMesh.ptIso`, `NMesh.etrsPt`, `NMesh.meshTrussIso`, **`NMesh.meshTruss`** (the entrance path
  truss of a closed `n`-mesh as a closed truss over the point), and **`NMesh.meshCplx`** (DD Term 4.128, the mesh complex: its proframed
  complex translation, a combinatorially flat framed regular cell complex).
* **`NMesh.exists_meshCplx_iso`** (every combinatorially flat `n`-framed regular cell complex is a
  mesh complex), **`NMesh.isomorphic_of_meshCplx_iso`** (closed `n`-meshes with isomorphic mesh
  complexes are isomorphic), and `NMesh.meshTrussHomEquiv`, **`NMesh.meshCplxHomEquiv`** with
  **`NMesh.zerothHomotopyMeshCplxEquiv`**: the path components of the space of singular maps of
  closed `n`-meshes are the maps of their mesh complexes; with `meshCplxHomEquiv_comp`
  (functoriality on path components).
* **`MeshCplxWeakEquiv n`**, **`meshCplxWeakEquiv`**: DD Cor 4.70.
* **`NMesh.IsMeshCell`** (the entrance path truss has an initial element; DD Term 4.127) and
  **`NMesh.meshCell`**, **`NMesh.exists_meshCell_iso`**, `NMesh.isomorphic_of_meshCell_iso`:
  the mesh complexes of mesh cells are the framed regular cells (DD Cor 4.129, through F1's `ClTruss.blockEquivalence`).

Flatness is F1's combinatorial flatness (`FrCellComplex.IsCombFlat`), the form in which F1 proves
Thm 3.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u u'

/-! ### Top maps of maps of towers -/

namespace Tower

/-- **The top total map** of a map of towers (the base map for towers of height zero). -/
def Hom.top : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → (T.top →o T'.top)
  | 0, _, _, _, _, α, _ => α
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨_, h⟩ => Hom.top (T := t) (T' := t') h

theorem Hom.top_id : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) →
    (Hom.id T).top = OrderHom.id
  | 0, _, _ => rfl
  | _ + 1, _, ⟨_, _, t⟩ => Hom.top_id t

theorem Hom.top_comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} → (h : T.Hom T' α) →
    (k : T'.Hom T'' β) → (h.comp k).top = k.top.comp h.top
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩ => Hom.top_comp h k

/-- **Inverse top maps have inverse base maps**: the projections are surjective. -/
theorem Hom.base_inv : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → {β : B' →o B} → (h : T.Hom T' α) → (k : T'.Hom T β) →
    (∀ x, k.top (h.top x) = x) → ∀ x, β (α x) = x
  | 0, _, _, _, _, _, _, _, _, hk => hk
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hk => fun x ↦ by
    have hcd := Hom.base_inv h k hk
    obtain ⟨e, rfl⟩ := p.proj_surjective x
    rw [← c.proj_toFun, ← d.proj_toFun, hcd]

/-- **Maps of towers are determined by their top maps**, base maps included. -/
theorem Hom.eqv_of_top_eq : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) →
    h.top = k.top → a = b ∧ h.Eqv k
  | 0, _, _, _, _, _, _, _, _, hk => ⟨hk, trivial⟩
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, hk => by
    obtain ⟨hcd, hhk⟩ := Hom.eqv_of_top_eq h k hk
    exact ⟨Bundle.HomOver.base_unique c d fun e ↦ congrArg (fun f : _ →o _ ↦ f e) hcd,
      fun e ↦ congrArg (fun f : _ →o _ ↦ f e) hcd, hhk⟩

/-- Maps of towers that agree on every level, over agreeing base maps, have the same top map. -/
theorem Hom.top_eq_of_eqv : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {a b : B →o B'} → (h : T.Hom T' a) → (k : T.Hom T' b) →
    (∀ x, a x = b x) → h.Eqv k → ∀ x, h.top x = k.top x
  | 0, _, _, _, _, _, _, _, _, hab, _ => hab
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩, _, ⟨hcd, hhk⟩ =>
    Hom.top_eq_of_eqv h k hcd hhk

/-- **The top isomorphism** of an isomorphism of towers. -/
def Iso.top : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → Tower.Iso t t' α → (t.top ≃o t'.top)
  | 0, _, _, _, _, α, _ => α
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨_, I⟩ => Iso.top (t := t) (t' := t') I

theorem Iso.top_symm : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u'}} → {t : Tower n B} →
    {t' : Tower n B'} → {α : B ≃o B'} → (I : Tower.Iso t t' α) → I.symm.top = I.top.symm
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨_, I⟩ => Iso.top_symm I

theorem Iso.top_refl : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) →
    (Tower.Iso.refl t).top = OrderIso.refl _
  | 0, _, _ => rfl
  | _ + 1, _, ⟨_, _, t⟩ => Iso.top_refl t

theorem Hom.top_conj : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → (h : T.Hom T' a) → (I : Tower.Iso T S β) →
    (I' : Tower.Iso T' S' β') → (a' : C →o C') → (ha : ∀ x, a' (β x) = β' (a x)) →
    ∀ x, (h.conj I I' a' ha).top x = I'.top (h.top (I.top.symm x))
  | 0, _, _, _, _, _, _, _, _, _, β, _, _, _, _, a', ha => fun x ↦
    (congrArg a' (β.apply_symm_apply x).symm).trans (ha (β.symm x))
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨_, h⟩, ⟨_, I⟩,
    ⟨_, I'⟩, _, _ => Hom.top_conj h I I' _ _

theorem Hom.top_conj_id {n : ℕ} {B C : PartOrd.{u}} {t : Tower n B}
    {t' : Tower n C} {β : B ≃o C} (I : Tower.Iso t t' β) (a' : B →o C)
    (ha : ∀ x, a' (OrderIso.refl B x) = β (OrderHom.id x)) (x : t.top) :
    ((Hom.id t).conj (Tower.Iso.refl t) I a' ha).top x = I.top x := by
  rw [Hom.top_conj, Hom.top_id, Iso.top_refl]
  rfl

/-! ### Isomorphisms from inverse singular maps -/

theorem Hom.isSingular_id : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) →
    (Hom.id T).IsSingular
  | 0, _, _ => trivial
  | _ + 1, _, ⟨_, _, t⟩ => ⟨fun _ ↦ le_rfl, Hom.isSingular_id t⟩

theorem Hom.IsSingular.comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} →
    {h : T.Hom T' α} → {k : T'.Hom T'' β} → h.IsSingular → k.IsSingular → (h.comp k).IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, _⟩, ⟨_, _⟩, ⟨hc, hh⟩, ⟨hd, hk⟩ =>
    ⟨fun e ↦ (hd (c.toFun e)).trans (hc e), Hom.IsSingular.comp hh hk⟩

/-- The order isomorphism of two inverse monotone maps. -/
def orderIsoOfInv {B B' : Type u} [PartialOrder B] [PartialOrder B'] (α : B →o B') (β : B' →o B)
    (h₁ : ∀ x, β (α x) = x) (h₂ : ∀ x, α (β x) = x) : B ≃o B' where
  toFun := α
  invFun := β
  left_inv := h₁
  right_inv := h₂
  map_rel_iff' {x y} := ⟨fun h ↦ by simpa [h₁] using β.monotone h, fun h ↦ α.monotone h⟩

private lemma fLE_congr {B E : Type u} [PartialOrder B] [PartialOrder E] (p : Bundle B E)
    {x y : B} (hxy : x = y) {a a' b b' : E} (haa : a = a') (hbb : b = b') (ha : p.proj a = x)
    (hb : p.proj b = x) (ha' : p.proj a' = y) (hb' : p.proj b' = y) :
    (p.fibre x).FLE ⟨a, ha⟩ ⟨b, hb⟩ ↔ (p.fibre y).FLE ⟨a', ha'⟩ ⟨b', hb'⟩ := by
  subst hxy haa hbb
  rfl

/-- **Mutually inverse singular maps of towers are an isomorphism of towers.** -/
def Hom.toIso : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → {β : B' →o B} → (h : T.Hom T' α) → (k : T'.Hom T β) → h.IsSingular →
    k.IsSingular → (h₁ : ∀ x, k.top (h.top x) = x) → (h₂ : ∀ x, h.top (k.top x) = x) →
    Tower.Iso T T' (orderIsoOfInv α β (Hom.base_inv h k h₁) (Hom.base_inv k h h₂))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, ⟨_, p, _⟩, ⟨_, p', _⟩, α, β, ⟨c, h⟩, ⟨d, k⟩, ⟨hc, hs⟩, ⟨hd, ks⟩, h₁, h₂ =>
    have e₁ := Hom.base_inv h k h₁
    have e₂ := Hom.base_inv k h h₂
    ⟨{ toOrderIso := orderIsoOfInv c.toFun d.toFun e₁ e₂
       proj_apply := c.proj_toFun
       frame_iff := fun {b} s t ↦ by
         refine ⟨fun hst ↦ ?_, fun hst ↦ c.frame_mono b hst⟩
         have hb : β (α b) = b := by
           obtain ⟨e, rfl⟩ := p.proj_surjective b
           rw [← c.proj_toFun, ← d.proj_toFun, e₁]
         have := d.frame_mono (α b) hst
         exact (fLE_congr p hb (e₁ s.1) (e₁ t.1) _ _ s.2 t.2).1 this
       dim_eq := fun e ↦ by
         have h1 := hc e
         have h2 := hd (c.toFun e)
         rw [e₁] at h2
         exact le_antisymm h1 h2 }, Hom.toIso h k hs ks h₁ h₂⟩

end Tower

/-! ### Singular maps of snoc towers over a base map -/

namespace Bundle.HomOver

variable {E E' F F' : Type u} [PartialOrder E] [PartialOrder E'] [PartialOrder F]
  [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}

/-- Singularity of a map over a base map is singularity of every fibre restriction. -/
theorem isSingular_iff_fib (c : HomOver p p' a) : c.IsSingular ↔ ∀ x, (c.fib x).IsSingular := by
  refine ⟨fun h x s hs ↦ ?_, fun h e ↦ ?_⟩
  · have := h s.1
    rw [Bundle.dim_mk (p := p) s, hs] at this
    rw [← Bundle.dim_mk (p := p') ((c.fib x).toFun s)]
    exact Fin.ext (by have := Fin.le_def.1 this; simp at this ⊢; omega)
  · rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with he | he
    · rw [he, dim_eq_zero c h he]
    · rw [he]; exact Fin.le_last _

end Bundle.HomOver

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Singular maps of snoc towers over a base map**: `f` is the top total map of a levelwise map
of towers over `α`, singular on every fibre. -/
def IsSingMapOver : {n : ℕ} → {F F' : PartOrd.{u}} → STower B n F → STower B' n F' →
    (B →o B') → (F →o F') → Prop
  | 0, _, _, base, base, α, f => f = α
  | _ + 1, _, _, snoc T p, snoc T' p', α, f =>
    ∃ a, IsSingMapOver T T' α a ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧
      ∀ x, (c.fib x).IsSingular

/-- Singular maps over the base are singular maps over its identity. -/
theorem isSingMap_iff : {n : ℕ} → {F F' : PartOrd.{u}} → (T : STower B n F) →
    (T' : STower B n F') → (f : F →o F') → (T.IsSingMap T' f ↔ T.IsSingMapOver T' OrderHom.id f)
  | 0, _, _, base, base, _ => Iff.rfl
  | _ + 1, _, _, snoc T _, snoc T' _, _ =>
    exists_congr fun a ↦ and_congr_left' (isSingMap_iff T T' a)

theorem isSingMapOver_cons {E E' : PartOrd.{u}} (p : Bundle B E) (p' : Bundle B' E') :
    {n : ℕ} → {F F' : PartOrd.{u}} → (T : STower E n F) → (T' : STower E' n F') →
    (α : B →o B') → (f : F →o F') →
    ((cons p T).IsSingMapOver (cons p' T') α f ↔
      ∃ c : Bundle.HomOver p p' α, (∀ x, (c.fib x).IsSingular) ∧ T.IsSingMapOver T' c.toFun f)
  | 0, _, _, base, base, α, f => by
    change (∃ a, a = α ∧ ∃ c : Bundle.HomOver p p' a, c.toFun = f ∧ _) ↔
      ∃ c : Bundle.HomOver p p' α, _ ∧ f = c.toFun
    constructor
    · rintro ⟨a, rfl, c, rfl, hc⟩
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨α, rfl, c, rfl, hc⟩
  | _ + 1, _, _, snoc T q, snoc T' q', α, f => by
    change (∃ a, (cons p T).IsSingMapOver (cons p' T') α a ∧ ∃ d : Bundle.HomOver q q' a,
        d.toFun = f ∧ _) ↔
      ∃ c : Bundle.HomOver p p' α, _ ∧ ∃ a, T.IsSingMapOver T' c.toFun a ∧
        ∃ d : Bundle.HomOver q q' a, d.toFun = f ∧ _
    simp_rw [isSingMapOver_cons p p' T T']
    constructor
    · rintro ⟨a, ⟨c, hc, ha⟩, d, hd⟩
      exact ⟨c, hc, a, ha, d, hd⟩
    · rintro ⟨c, hc, a, ha, d, hd⟩
      exact ⟨a, ⟨c, hc, ha⟩, d, hd⟩

/-- **Singular maps of snoc towers are singular maps of towers**: a map of top posets of two towers
is the top map of a singular map of their snoc forms over `α` exactly when it is the top map of a
singular map of towers over `α`. -/
theorem isSingMapOver_toSnoc_iff : {n : ℕ} → {B B' : PartOrd.{u}} → (t : Tower n B) →
    (t' : Tower n B') → (α : B →o B') → (f : t.top →o t'.top) →
    (t.toSnoc.IsSingMapOver t'.toSnoc α f ↔ ∃ h : t.Hom t' α, h.IsSingular ∧ h.top = f)
  | 0, _, _, _, _, α, f => by
    change f = α ↔ ∃ _ : PUnit, True ∧ α = f
    exact ⟨fun h ↦ ⟨PUnit.unit, trivial, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, α, f => by
    refine (isSingMapOver_cons p p' t.toSnoc t'.toSnoc α f).trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, hf⟩
      obtain ⟨h, hh, rfl⟩ := (isSingMapOver_toSnoc_iff t t' c.toFun f).1 hf
      exact ⟨⟨c, h⟩, ⟨(c.isSingular_iff_fib).2 hc, hh⟩, rfl⟩
    · rintro ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
      exact ⟨c, (c.isSingular_iff_fib).1 hc,
        (isSingMapOver_toSnoc_iff t t' c.toFun _).2 ⟨h, hh, rfl⟩⟩

/-! ### Closedness -/

theorem isFibClosed_cons {E : PartOrd.{u}} (p : Bundle B E) :
    {n : ℕ} → {F : PartOrd.{u}} → (T : STower E n F) →
    ((cons p T).IsFibClosed ↔ (∀ x, (p.fibre x).IsClosed) ∧ T.IsFibClosed)
  | 0, _, base => ⟨fun h ↦ ⟨h.2, trivial⟩, fun h ↦ ⟨trivial, h.1⟩⟩
  | _ + 1, _, snoc T q => by
    change (cons p T).IsFibClosed ∧ _ ↔ _ ∧ (T.IsFibClosed ∧ _)
    rw [isFibClosed_cons p T, and_assoc]

theorem isClosed_toTower : {n : ℕ} → {B F : PartOrd.{u}} → (T : STower B n F) →
    T.IsFibClosed → T.toTower.IsClosed
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, T, hT => by
    rw [← cons_uncons T, isFibClosed_cons] at hT
    rw [toTower_succ]
    exact ⟨hT.1, isClosed_toTower _ hT.2⟩

end STower

theorem Tower.isFibClosed_toSnoc : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) →
    (t.toSnoc.IsFibClosed ↔ t.IsClosed)
  | 0, _, _ => Iff.rfl
  | _ + 1, _, ⟨_, p, t⟩ => by
    change (STower.cons p t.toSnoc).IsFibClosed ↔ _ ∧ _
    rw [STower.isFibClosed_cons, Tower.isFibClosed_toSnoc t]

end FCT.Truss

/-! ### Closed trusses as towers -/

namespace FCT.Geometry.ClTruss

open FCT.Truss

universe u

variable {n : ℕ}

/-- **A closed tower over the point as a closed truss** in F1's sense. -/
def ofTower (t : Tower n (PartOrd.of PUnit.{u + 1})) (ht : t.IsClosed) : ClTruss.{u} n :=
  ⟨t.top, t.toSnoc, (Tower.isFibClosed_toSnoc t).2 ht⟩

/-- **Every closed truss is the closed truss of a closed tower.** -/
theorem exists_eq_ofTower (X : ClTruss.{u} n) :
    ∃ (t : Tower n (PartOrd.of PUnit.{u + 1})) (ht : t.IsClosed), ofTower t ht = X := by
  obtain ⟨F, T, hT⟩ := X
  refine ⟨T.toTower, STower.isClosed_toTower T hT, ?_⟩
  have key : ∀ (Y Z : Σ F : PartOrd.{u}, STower (PartOrd.of PUnit.{u + 1}) n F)
      (hY : Y.2.IsFibClosed) (hZ : Z.2.IsFibClosed), Y = Z →
      (⟨Y.1, Y.2, hY⟩ : ClTruss.{u} n) = ⟨Z.1, Z.2, hZ⟩ := by
    rintro Y _ hY hZ rfl
    rfl
  exact key ⟨T.toTower.top, T.toTower.toSnoc⟩ ⟨F, T⟩ _ hT (Tower.toTower_toSnoc T)

/-- **Singular maps of closed trusses are singular maps of towers over the identity.** -/
def homEquiv (t t' : Tower n (PartOrd.of PUnit.{u + 1})) (ht : t.IsClosed) (ht' : t'.IsClosed) :
    (ofTower t ht ⟶ ofTower t' ht') ≃ {h : t.Hom t' OrderHom.id // h.IsSingular} where
  toFun f := ⟨((STower.isSingMapOver_toSnoc_iff t t' _ f.1).1
      ((STower.isSingMap_iff _ _ _).1 f.2)).choose,
    ((STower.isSingMapOver_toSnoc_iff t t' _ f.1).1
      ((STower.isSingMap_iff _ _ _).1 f.2)).choose_spec.1⟩
  invFun h := ⟨h.1.top, (STower.isSingMap_iff _ _ _).2
    ((STower.isSingMapOver_toSnoc_iff t t' _ _).2 ⟨h.1, h.2, rfl⟩)⟩
  left_inv f := Subtype.ext ((STower.isSingMapOver_toSnoc_iff t t' _ f.1).1
      ((STower.isSingMap_iff _ _ _).1 f.2)).choose_spec.2
  right_inv h := by
    apply Subtype.ext
    have hs := ((STower.isSingMapOver_toSnoc_iff t t' _ h.1.top).1
      ((STower.isSingMap_iff _ _ _).1 (STower.isSingMap_iff _ _ _ |>.2
        ((STower.isSingMapOver_toSnoc_iff t t' _ _).2 ⟨h.1, h.2, rfl⟩)))).choose_spec.2
    exact Tower.Hom.eq_of_eqv _ _ (Tower.Hom.eqv_of_top_eq _ _ hs).2

@[simp] lemma homEquiv_symm_val (t t' : Tower n (PartOrd.of PUnit.{u + 1})) (ht : t.IsClosed)
    (ht' : t'.IsClosed) (h : {h : t.Hom t' OrderHom.id // h.IsSingular}) :
    ((homEquiv t t' ht ht').symm h).1 = h.1.top := rfl

lemma top_homEquiv (t t' : Tower n (PartOrd.of PUnit.{u + 1})) (ht : t.IsClosed)
    (ht' : t'.IsClosed) (f : ofTower t ht ⟶ ofTower t' ht') :
    (homEquiv t t' ht ht' f).1.top = f.1 :=
  by
  conv_rhs => rw [← (homEquiv t t' ht ht').symm_apply_apply f]
  rfl

/-- **`homEquiv` preserves composition.** -/
theorem homEquiv_comp {t t' t'' : Tower n (PartOrd.of PUnit.{u + 1})} {ht : t.IsClosed}
    {ht' : t'.IsClosed} {ht'' : t''.IsClosed} (f : ofTower t ht ⟶ ofTower t' ht')
    (g : ofTower t' ht' ⟶ ofTower t'' ht'') :
    (homEquiv t t'' ht ht'' (f ≫ g)).1 =
      ((homEquiv t t' ht ht' f).1.comp (homEquiv t' t'' ht' ht'' g).1 : t.Hom t'' OrderHom.id) := by
  refine Tower.Hom.eq_of_eqv _ _ (Tower.Hom.eqv_of_top_eq _ _ ?_).2
  refine (top_homEquiv _ _ _ _ _).trans (Eq.trans ?_ (Tower.Hom.top_comp _ _).symm)
  rw [top_homEquiv, top_homEquiv]
  rfl

/-- **Isomorphic closed towers give isomorphic closed trusses.** -/
def isoOfTowerIso {t t' : Tower n (PartOrd.of PUnit.{u + 1})} {ht : t.IsClosed}
    {ht' : t'.IsClosed} {α : PartOrd.of PUnit.{u + 1} ≃o PartOrd.of PUnit.{u + 1}}
    (I : Tower.Iso t t' α) : ofTower t ht ≅ ofTower t' ht' where
  hom := (homEquiv t t' ht ht').symm ⟨(Tower.Hom.id t).conj (Tower.Iso.refl t) I OrderHom.id
    fun _ ↦ Subsingleton.elim _ _,
    (Tower.Hom.isSingular_conj_iff _ _ _ _ _).2 (Tower.Hom.isSingular_id t)⟩
  inv := (homEquiv t' t ht' ht).symm ⟨(Tower.Hom.id t').conj (Tower.Iso.refl t') I.symm
    OrderHom.id fun _ ↦ Subsingleton.elim _ _,
    (Tower.Hom.isSingular_conj_iff _ _ _ _ _).2 (Tower.Hom.isSingular_id t')⟩
  hom_inv_id := by
    refine Subtype.ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    have e1 := Tower.Hom.top_conj_id I OrderHom.id (fun _ ↦ Subsingleton.elim _ _) x
    have e2 := Tower.Hom.top_conj_id I.symm OrderHom.id (fun _ ↦ Subsingleton.elim _ _) (I.top x)
    rw [Tower.Iso.top_symm] at e2
    exact (congrArg _ e1).trans (e2.trans (I.top.symm_apply_apply x))
  inv_hom_id := by
    refine Subtype.ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    have e1 := Tower.Hom.top_conj_id I.symm OrderHom.id (fun _ ↦ Subsingleton.elim _ _) x
    rw [Tower.Iso.top_symm] at e1
    have e2 := Tower.Hom.top_conj_id I OrderHom.id (fun _ ↦ Subsingleton.elim _ _) (I.top.symm x)
    exact (congrArg _ e1).trans (e2.trans (I.top.apply_symm_apply x))

/-- **Isomorphic closed trusses come from isomorphic closed towers.** -/
theorem nonempty_towerIso_of_iso {t t' : Tower n (PartOrd.of PUnit.{u + 1})} {ht : t.IsClosed}
    {ht' : t'.IsClosed} (e : ofTower t ht ≅ ofTower t' ht') :
    ∃ α, Nonempty (Tower.Iso t t' α) := by
  set h := homEquiv t t' ht ht' e.hom
  set k := homEquiv t' t ht' ht e.inv
  have h₁ : ∀ x, k.1.top (h.1.top x) = x := fun x ↦ by
    rw [top_homEquiv, top_homEquiv]
    exact congrArg (fun f : ofTower t ht ⟶ ofTower t ht ↦ f.1 x) e.hom_inv_id
  have h₂ : ∀ x, h.1.top (k.1.top x) = x := fun x ↦ by
    rw [top_homEquiv, top_homEquiv]
    exact congrArg (fun f : ofTower t' ht' ⟶ ofTower t' ht' ↦ f.1 x) e.inv_hom_id
  exact ⟨_, ⟨Tower.Hom.toIso h.1 k.1 h.2 k.2 h₁ h₂⟩⟩

end FCT.Geometry.ClTruss

/-! ### Mesh complexes -/

namespace FCT.Mesh.NMesh

open FCT.Truss FCT.Geometry

variable {n : ℕ}

/-- The point as the base of the entrance path truss of an `n`-mesh. -/
def ptIso : PartOrd.of PUnit.{1} ≃o PartOrd.of (FPos pointStrat.{0, 0}) :=
  pointModel.{0, 0, 0}.fposIso.symm

/-- The entrance path truss of a closed `n`-mesh, over the point `PUnit`. -/
def etrsPt (M : NMesh n) (hM : M.IsClosedTower) : Tower n (PartOrd.of PUnit.{1}) :=
  (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).reBase ptIso

lemma isClosed_etrsPt (M : NMesh n) (hM : M.IsClosedTower) : (etrsPt M hM).IsClosed :=
  Tower.isClosed_reBase _ _ (isClosed_ETrsGen M hM)

/-- **The entrance path truss of a closed `n`-mesh as a closed truss** (F1's `ClTruss`). -/
def meshTruss (M : NMesh n) (hM : M.IsClosedTower) : ClTruss.{0} n :=
  ClTruss.ofTower (etrsPt M hM) (isClosed_etrsPt M hM)

/-- **The mesh complex of a closed `n`-mesh** (DD Term 4.128): the proframed complex translation of
its entrance path truss, a combinatorially flat `n`-framed regular cell complex. -/
def meshCplx (M : NMesh n) (hM : M.IsClosedTower) : FlFrCellComplex.{0} n :=
  (ClTruss.flGradCell n).obj (meshTruss M hM)

/-- A closed tower over the point isomorphic to the entrance path truss of a closed mesh gives an
isomorphic closed truss. -/
def meshTrussIso (M : NMesh n) (hM : M.IsClosedTower) {t : Tower n (PartOrd.of PUnit.{1})}
    (ht : t.IsClosed) (I : Tower.Iso (ETrs M hM) t pointModel.{0, 0, 0}.fposIso) :
    meshTruss M hM ≅ ClTruss.ofTower t ht :=
  have I' : Tower.Iso (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)) t
      pointModel.{0, 0, 0}.fposIso := by
    rw [eTrsGen_eq_eTrs M hM]
    exact I
  ClTruss.isoOfTowerIso ((Tower.reBaseIso _ _).trans I')

/-- **Every combinatorially flat `n`-framed regular cell complex is a mesh complex** (DD Cor 4.70,
essential surjectivity): it is isomorphic to the mesh complex of a classifying mesh. -/
theorem exists_meshCplx_iso (C : FlFrCellComplex.{0} n) :
    ∃ (M : NMesh n) (hM : M.IsClosedTower), Nonempty (meshCplx M hM ≅ C) := by
  obtain ⟨t, ht, hX⟩ := ClTruss.exists_eq_ofTower ((ClTruss.flGradCell n).objPreimage C)
  obtain ⟨M, hM, ⟨I⟩⟩ := etrsEssSurjClosed n t ht
  exact ⟨M, hM, ⟨(ClTruss.flGradCell n).mapIso (meshTrussIso M hM ht I) ≪≫
    eqToIso (congrArg _ hX) ≪≫ (ClTruss.flGradCell n).objObjPreimageIso C⟩⟩

/-- **Closed `n`-meshes with isomorphic mesh complexes are isomorphic** (DD Cor 4.70,
conservativity, through Prop 4.83). -/
theorem isomorphic_of_meshCplx_iso {M M' : NMesh n} {hM : M.IsClosedTower}
    {hM' : M'.IsClosedTower} (e : meshCplx M hM ≅ meshCplx M' hM') : M.Isomorphic M' := by
  obtain ⟨α, ⟨J⟩⟩ := ClTruss.nonempty_towerIso_of_iso ((ClTruss.flGradCell n).preimageIso e)
  have K := ((Tower.reBaseIso _ _).symm.trans J).trans (Tower.reBaseIso _ _)
  rw [eTrsGen_eq_eTrs M hM, eTrsGen_eq_eTrs M' hM'] at K
  exact etrsConservClosed n M M' hM hM' ⟨K.cast ext_fposPoint_refl⟩

/-- **Singular maps of entrance path trusses are maps of closed trusses**: the singular truss maps
of two closed `n`-meshes are the maps of their entrance path trusses in F1's `ClTruss`. -/
def meshTrussHomEquiv (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower) :
    SingTrussHom M M' hM hM' ≃ (meshTruss M hM ⟶ meshTruss M' hM') :=
  (Equiv.subtypeEquiv (Tower.Hom.conjEquiv (Tower.reBaseIso _ _).symm (Tower.reBaseIso _ _).symm
      OrderHom.id OrderHom.id (fun _ ↦ Subsingleton.elim (α := PUnit.{1}) _ _)
      fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _)
    fun _ ↦ (Tower.Hom.isSingular_conj_iff _ _ _ _ _).symm).trans
    (ClTruss.homEquiv _ _ (isClosed_etrsPt M hM) (isClosed_etrsPt M' hM')).symm

/-- **Singular maps of entrance path trusses are maps of mesh complexes.** -/
def meshCplxHomEquiv (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower) :
    SingTrussHom M M' hM hM' ≃ (meshCplx M hM ⟶ meshCplx M' hM') :=
  (meshTrussHomEquiv M M' hM hM').trans (Functor.FullyFaithful.ofFullyFaithful _).homEquiv

/-- **The path components of the space of singular maps of closed `n`-meshes are the maps of their
mesh complexes** (DD Cor 4.70 on hom spaces, with Thm 4.69). -/
def zerothHomotopyMeshCplxEquiv (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower) :
    ZerothHomotopy (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) ≃
      (meshCplx M hM ⟶ meshCplx M' hM') :=
  (zerothHomotopySingEquiv M M' hM hM').trans (meshCplxHomEquiv M M' hM hM')

@[simp] lemma zerothHomotopyMeshCplxEquiv_mk (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower) (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyMeshCplxEquiv M M' hM hM' (ZerothHomotopy.mk e) =
      meshCplxHomEquiv M M' hM hM' (etrsSingMap M M' hM hM' e) := rfl

lemma meshTrussHomEquiv_apply {M M' : NMesh n} (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
    (z : SingTrussHom M M' hM hM') (x : (meshTruss M hM).F) :
    (meshTrussHomEquiv M M' hM hM' z).1 x =
      (Tower.reBaseIso _ ptIso).symm.top (z.1.top ((Tower.reBaseIso _ ptIso).symm.top.symm x)) :=
  Tower.Hom.top_conj _ _ _ _ _ x

/-- **`meshTrussHomEquiv` preserves composition**: if a singular truss map `d` agrees on every
level with the composite of `c` and `c'`, its closed truss map is the composite. -/
theorem meshTrussHomEquiv_comp {M M' M'' : NMesh n} (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower) (hM'' : M''.IsClosedTower) (c : SingTrussHom M M' hM hM')
    (c' : SingTrussHom M' M'' hM' hM'') (d : SingTrussHom M M'' hM hM'')
    (hd : Tower.Hom.Eqv d.1 (c.1.comp c'.1)) :
    meshTrussHomEquiv M M'' hM hM'' d =
      meshTrussHomEquiv M M' hM hM' c ≫ meshTrussHomEquiv M' M'' hM' hM'' c' := by
  refine Subtype.ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
  change (meshTrussHomEquiv M M'' hM hM'' d).1 x =
    (meshTrussHomEquiv M' M'' hM' hM'' c').1 ((meshTrussHomEquiv M M' hM hM' c).1 x)
  rw [meshTrussHomEquiv_apply, meshTrussHomEquiv_apply, meshTrussHomEquiv_apply,
    Tower.Hom.top_eq_of_eqv _ _ (fun _ ↦ rfl) hd, OrderIso.symm_apply_apply]
  exact congrArg _ (DFunLike.congr_fun (Tower.Hom.top_comp c.1 c'.1) _)

/-- **On path components, the mesh complex is functorial**: `meshCplxHomEquiv` preserves
composition. -/
theorem meshCplxHomEquiv_comp {M M' M'' : NMesh n} (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower) (hM'' : M''.IsClosedTower) (c : SingTrussHom M M' hM hM')
    (c' : SingTrussHom M' M'' hM' hM'') (d : SingTrussHom M M'' hM hM'')
    (hd : Tower.Hom.Eqv d.1 (c.1.comp c'.1)) :
    meshCplxHomEquiv M M'' hM hM'' d =
      meshCplxHomEquiv M M' hM hM' c ≫ meshCplxHomEquiv M' M'' hM' hM'' c' := by
  change (ClTruss.flGradCell n).map _ = (ClTruss.flGradCell n).map _ ≫
    (ClTruss.flGradCell n).map _
  exact (congrArg _ (meshTrussHomEquiv_comp hM hM' hM'' c c' d hd)).trans (Functor.map_comp _ _ _)

/-! ### Mesh cells -/

/-- **Mesh cells** (DD Term 4.127): closed `n`-meshes whose entrance path truss has an initial
element. -/
def IsMeshCell (M : NMesh n) (hM : M.IsClosedTower) : Prop :=
  ∃ x : (meshTruss M hM).F, ∀ y, x ≤ y

/-- **The framed regular cell of a mesh cell**: its mesh complex, as a framed regular cell. -/
def meshCell (M : NMesh n) (hM : M.IsClosedTower) (hc : IsMeshCell M hM) : FrCell.{0} n :=
  (ClTruss.blockGradCell n).obj ⟨meshTruss M hM, hc⟩

lemma meshCell_obj (M : NMesh n) (hM : M.IsClosedTower) (hc : IsMeshCell M hM) :
    (meshCell M hM hc).obj = (meshCplx M hM).obj := rfl

/-- **Every `n`-framed regular cell is the framed regular cell of a mesh cell** (DD Cor 4.129). -/
theorem exists_meshCell_iso (C : FrCell.{0} n) :
    ∃ (M : NMesh n) (hM : M.IsClosedTower) (hc : IsMeshCell M hM),
      Nonempty (meshCell M hM hc ≅ C) := by
  set X := (ClTruss.blockGradCell n).objPreimage C
  obtain ⟨t, ht, hX⟩ := ClTruss.exists_eq_ofTower X.obj
  obtain ⟨M, hM, ⟨I⟩⟩ := etrsEssSurjClosed n t ht
  have e : meshTruss M hM ≅ X.obj := meshTrussIso M hM ht I ≪≫ eqToIso hX
  have hc : IsMeshCell M hM := by
    obtain ⟨x, hx⟩ := X.property
    refine ⟨e.inv.1 x, fun y ↦ ?_⟩
    have hy : e.inv.1 (e.hom.1 y) = y :=
      congrArg (fun f : meshTruss M hM ⟶ meshTruss M hM ↦ f.1 y) e.hom_inv_id
    rw [← hy]
    exact e.inv.1.monotone (hx _)
  exact ⟨M, hM, hc, ⟨(ClTruss.blockGradCell n).mapIso (ObjectProperty.isoMk _ e) ≪≫
    (ClTruss.blockGradCell n).objObjPreimageIso C⟩⟩

/-- **Closed `n`-meshes whose framed regular cells are isomorphic are isomorphic.** -/
theorem isomorphic_of_meshCell_iso {M M' : NMesh n} {hM : M.IsClosedTower}
    {hM' : M'.IsClosedTower} {hc : IsMeshCell M hM} {hc' : IsMeshCell M' hM'}
    (e : meshCell M hM hc ≅ meshCell M' hM' hc') : M.Isomorphic M' :=
  isomorphic_of_meshCplx_iso (ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso e))

end FCT.Mesh.NMesh

/-! ### The statement -/

namespace FCT.Mesh

open FCT.Geometry

/-- **Closed meshes and combinatorially flat framed regular cell complexes** (DD Cor 4.70): the
mesh complex of closed `n`-meshes is essentially surjective onto combinatorially flat `n`-framed
regular cell complexes and conservative, and on every hom space the path components of the space of
singular maps are the maps of the mesh complexes, all higher homotopy groups vanishing. -/
def MeshCplxWeakEquiv (n : ℕ) : Prop :=
  (∀ C : FlFrCellComplex.{0} n, ∃ (M : NMesh n) (hM : M.IsClosedTower),
    Nonempty (NMesh.meshCplx M hM ≅ C)) ∧
  (∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    Nonempty (NMesh.meshCplx M hM ≅ NMesh.meshCplx M' hM') → M.Isomorphic M') ∧
  (∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    ∃ E : ZerothHomotopy (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) ≃
        (NMesh.meshCplx M hM ⟶ NMesh.meshCplx M' hM'),
      ∀ e, E (ZerothHomotopy.mk e) =
        NMesh.meshCplxHomEquiv M M' hM hM' (NMesh.etrsSingMap M M' hM hM' e)) ∧
  ∀ (M M' : NMesh n) (_ : M.IsClosedTower) (_ : M'.IsClosedTower) (N : Type) [Nonempty N]
    (e : MeshTower.SingHomSp M M' (StratMap.id pointStrat)),
    Subsingleton (HomotopyGroup N (MeshTower.SingHomSp M M' (StratMap.id pointStrat)) e)

/-- **DD Cor 4.70.** -/
theorem meshCplxWeakEquiv (n : ℕ) : MeshCplxWeakEquiv n :=
  ⟨NMesh.exists_meshCplx_iso, fun _ _ _ _ ⟨e⟩ ↦ NMesh.isomorphic_of_meshCplx_iso e,
    fun M M' hM hM' ↦ ⟨NMesh.zerothHomotopyMeshCplxEquiv M M' hM hM', fun _ ↦ rfl⟩,
    fun M M' hM hM' N _ e ↦ NMesh.subsingleton_homotopyGroup_sing M M' hM hM' N e⟩

end FCT.Mesh
