module

public import FCT.Realization.BundleIso
public import FCT.Realization.MapReal

/-!
# Essential injectivity of `ETrs` for closed `n`-meshes

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering): Prop 4.2.22 (essential injectivity
of the fundamental truss functor), closed case, by induction on the dimension from the one-stage
bundle isomorphism (Prop 4.2.26, Constr 4.2.35; FCT/Realization/BundleIso.lean).

* `FCT.Truss.Bundle.IsoOver.refl`, `symm`, `trans`, `cast`, and `FCT.Truss.Tower.Iso.refl`,
  `Tower.Iso.cast`.
* `MeshTower.Hom.Eqv.cancel`: composites of two pairs of inverse maps through a common tower are
  inverse.
* **`FCT.Mesh.exists_iso_CMshAux`**: a closed mesh tower whose fundamental truss is isomorphic to a
  closed truss tower `U`, over a stratified homeomorphism of bases followed by a cellular model, is
  isomorphic over that homeomorphism to the mesh realization of `U`. At each stage the fundamental
  1-truss bundle isomorphism, composed with the inverse of `realIsoOver`, gives the bundle
  isomorphism `MeshFamily.kappaStrat`; on fundamental posets it is the given isomorphism, so the
  induction continues over it, with the cellular model `realCellModel` of the realized stage.
  On fundamental trusses both maps are the given isomorphism through `etrsCMshAuxIso` (natural
  squares, used for fullness in FCT/Realization/FullTower.lean).
* **`FCT.Mesh.etrsEssInjClosed`**: `ETrsEssInjClosed n` for all `n`. Both meshes are compared with
  the mesh realization of the fundamental truss of the second.
-/

@[expose] public section

noncomputable section

namespace FCT.Truss

universe u u' u''

namespace Bundle

variable {B E : Type u} [PartialOrder B] [PartialOrder E] {B' E' : Type u'} [PartialOrder B']
  [PartialOrder E'] {B'' E'' : Type u''} [PartialOrder B''] [PartialOrder E'']
  {p : Bundle B E} {p' : Bundle B' E'} {p'' : Bundle B'' E''} {α : B ≃o B'} {β : B' ≃o B''}

namespace IsoOver

/-- The identity. -/
def refl (p : Bundle B E) : p.IsoOver p (OrderIso.refl B) where
  toOrderIso := OrderIso.refl E
  proj_apply _ := rfl
  frame_iff _ _ := Iff.rfl
  dim_eq _ := rfl

/-- The frame order is kept over any point equal to the image. -/
lemma frame_iff' (c : p.IsoOver p' α) {b : B} {b' : B'} (hb : b' = α b)
    (s t : {e : E // p.proj e = b}) :
    (p'.fibre b').FLE ⟨c.toOrderIso s.1, by rw [c.proj_apply, s.2, hb]⟩
      ⟨c.toOrderIso t.1, by rw [c.proj_apply, t.2, hb]⟩ ↔ (p.fibre b).FLE s t := by
  subst hb
  exact c.frame_iff s t

/-- The inverse. -/
def symm (c : p.IsoOver p' α) : p'.IsoOver p α.symm where
  toOrderIso := c.toOrderIso.symm
  proj_apply e' := by
    rw [eq_comm, OrderIso.symm_apply_eq, ← c.proj_apply, OrderIso.apply_symm_apply]
  frame_iff {b'} s t := by
    have hs : p.proj (c.toOrderIso.symm s.1) = α.symm b' := by
      rw [eq_comm, OrderIso.symm_apply_eq, ← c.proj_apply, OrderIso.apply_symm_apply, s.2]
    have ht : p.proj (c.toOrderIso.symm t.1) = α.symm b' := by
      rw [eq_comm, OrderIso.symm_apply_eq, ← c.proj_apply, OrderIso.apply_symm_apply, t.2]
    have := c.frame_iff' (b := α.symm b') (b' := b') (α.apply_symm_apply b').symm ⟨_, hs⟩ ⟨_, ht⟩
    simp only [OrderIso.apply_symm_apply] at this
    exact this.symm
  dim_eq e' := by
    rw [← c.dim_eq (c.toOrderIso.symm e'), OrderIso.apply_symm_apply]

/-- Composition. -/
def trans (c : p.IsoOver p' α) (d : p'.IsoOver p'' β) : p.IsoOver p'' (α.trans β) where
  toOrderIso := c.toOrderIso.trans d.toOrderIso
  proj_apply e := by
    change p''.proj (d.toOrderIso (c.toOrderIso e)) = β (α (p.proj e))
    rw [d.proj_apply, c.proj_apply]
  frame_iff {b} s t :=
    (d.frame_iff (b := α b) ⟨c.toOrderIso s.1, by rw [c.proj_apply, s.2]⟩
      ⟨c.toOrderIso t.1, by rw [c.proj_apply, t.2]⟩).trans (c.frame_iff s t)
  dim_eq e := (d.dim_eq _).trans (c.dim_eq e)

/-- Transport along an equality of base isomorphisms. -/
def cast (c : p.IsoOver p' α) {α' : B ≃o B'} (h : α = α') : p.IsoOver p' α' := h ▸ c

@[simp] lemma cast_toOrderIso (c : p.IsoOver p' α) {α' : B ≃o B'} (h : α = α') :
    (c.cast h).toOrderIso = c.toOrderIso := by
  subst h; rfl

@[simp] lemma symm_toOrderIso (c : p.IsoOver p' α) : c.symm.toOrderIso = c.toOrderIso.symm := rfl

@[simp] lemma trans_toOrderIso (c : p.IsoOver p' α) (d : p'.IsoOver p'' β) :
    (c.trans d).toOrderIso = c.toOrderIso.trans d.toOrderIso := rfl

end IsoOver

end Bundle

/-- The identity isomorphism of towers. -/
def Tower.Iso.refl : {n : ℕ} → {B : PartOrd.{u}} → (t : Tower n B) → Tower.Iso t t (OrderIso.refl B)
  | 0, _, _ => PUnit.unit
  | _ + 1, _, ⟨_, p, t⟩ => ⟨Bundle.IsoOver.refl p, Tower.Iso.refl t⟩

/-- Transport along an equality of base isomorphisms. -/
def Tower.Iso.cast {n : ℕ} {B : PartOrd.{u}} {B' : PartOrd.{u'}} {t : Tower n B} {t' : Tower n B'}
    {α α' : B ≃o B'} (I : Tower.Iso t t' α) (h : α = α') : Tower.Iso t t' α' := h ▸ I

lemma Tower.Hom.IsNatSq.of_cast_left {n : ℕ} {B B' : PartOrd.{u}} {C C' : PartOrd.{u'}}
    {T : Tower n B} {T' : Tower n B'} {S : Tower n C} {S' : Tower n C'} {a : B →o B'}
    {β β₂ : B ≃o C} {β' : B' ≃o C'} {a' : C →o C'} {x : T.Hom T' a} {I : Tower.Iso T S β}
    {J : Tower.Iso T' S' β'} {y : S.Hom S' a'} (e : β = β₂) :
    Tower.Hom.IsNatSq x (I.cast e) J y → Tower.Hom.IsNatSq x I J y := by
  subst e; exact fun h ↦ h

lemma Tower.Hom.IsNatSq.of_cast_right {n : ℕ} {B B' : PartOrd.{u}} {C C' : PartOrd.{u'}}
    {T : Tower n B} {T' : Tower n B'} {S : Tower n C} {S' : Tower n C'} {a : B →o B'}
    {β : B ≃o C} {β' β₂ : B' ≃o C'} {a' : C →o C'} {x : T.Hom T' a} {I : Tower.Iso T S β}
    {J : Tower.Iso T' S' β'} {y : S.Hom S' a'} (e : β' = β₂) :
    Tower.Hom.IsNatSq x I (J.cast e) y → Tower.Hom.IsNatSq x I J y := by
  subst e; exact fun h ↦ h

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss FCT.Truss.Bundle

universe u v w

/-! ### Cancelling composites of maps of mesh towers -/

/-- **Composites through a common tower are inverse**: if `a : T → R` and `a' : R → T` compose to
the identity of `T`, and `b : T' → R`, `b' : R → T'` compose to the identity of `R` in the order
`b'` then `b`, then `(a ≫ b') ≫ (b ≫ a')` is the identity of `T`. -/
theorem MeshTower.Hom.Eqv.cancel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B₁ : Type u} → [TopologicalSpace B₁] → {S₁ : Type v} → {σ₁ : B₁ → S₁} →
    {B₂ : Type u} → [TopologicalSpace B₂] → {S₂ : Type v} → {σ₂ : B₂ → S₂} →
    {T : MeshTower n σ} → {R : MeshTower n σ₁} → {T' : MeshTower n σ₂} →
    {f : StratMap σ σ₁} → {f' : StratMap σ₁ σ} → {g : StratMap σ₂ σ₁} → {g' : StratMap σ₁ σ₂} →
    (a : T.Hom R f) → (a' : R.Hom T f') → (b : T'.Hom R g) → (b' : R.Hom T' g') →
    (a.comp a').Eqv (MeshTower.Hom.id T) → (b'.comp b).Eqv (MeshTower.Hom.id R) →
    ((a.comp b').comp (b.comp a')).Eqv (MeshTower.Hom.id T)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _,
    ⟨a, a₁⟩, ⟨a', a₁'⟩, ⟨b, b₁⟩, ⟨b', b₁'⟩, ⟨ha, ha₁⟩, ⟨hb, hb₁⟩ =>
    ⟨fun z ↦ by
      change a'.toFun (b.toFun (b'.toFun (a.toFun z))) = z
      rw [show b.toFun (b'.toFun (a.toFun z)) = a.toFun z from hb _]
      exact ha z,
      MeshTower.Hom.Eqv.cancel a₁ a₁' b₁ b₁' ha₁ hb₁⟩

/-! ### The induction -/

namespace MeshFamily

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I} [Fact (IsEntrAntisymm τ)]
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'} [Fact (IsEntrAntisymm τ')]
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) (hF' : F'.IsClosedBundle)
  (h : StratHomeo τ τ') (c : (F.fundBundle hF).IsoOver (F'.fundBundle hF') h.fposIso)
  (L : LandData F F' h)
  {P : Type w} [PartialOrder P] [Fintype P] [DecidableEq P] (M : CellModel τ' P)

include c in
/-- **The bundle isomorphism induces the truss isomorphism** on fundamental posets (for any landing
data). -/
lemma kappaStrat_fposIso : (kappaStrat hF hF' h L M).fposIso = c.toOrderIso := by
  ext a
  exact Subtype.ext (isoOver_val hF hF' h c a).symm

end MeshFamily

/-- **Essential injectivity onto mesh realizations** (DD Prop 4.2.22, closed case, by induction
from DD Prop 4.2.26): a closed mesh tower whose fundamental truss is isomorphic to a closed truss
tower `U`, over a stratified homeomorphism `h` of bases followed by a cellular model of the second
base, is isomorphic over `h` to the mesh realization of `U`, by maps of mesh towers inverse to each
other on total spaces. On fundamental trusses both maps are the given isomorphism, through
`etrsCMshAuxIso` (natural squares over the identity of `U`). -/
theorem exists_iso_CMshAux : {n : ℕ} → {X : Type u} → [TopologicalSpace X] → {I : Type v} →
    {τ : X → I} → [Fact (IsEntrAntisymm τ)] → (T : MeshTower n τ) → (hT : T.IsClosedTower) →
    {X' : Type u} → [TopologicalSpace X'] → {I' : Type v} → {τ' : X' → I'} →
    [Fact (IsEntrAntisymm τ')] → {B : PartOrd.{v}} → [Fintype B] → [DecidableEq B] →
    (U : Truss.Tower n B) → (hU : U.IsClosed) → (N : CellModel τ' B) → (h : StratHomeo τ τ') →
    (J : Tower.Iso (ETrs T hT) U (h.fposIso.trans N.fposIso)) →
    ∃ (k : T.Hom (CMshAux U hU N) h.toStratMap) (k' : (CMshAux U hU N).Hom T h.symm.toStratMap),
      (k.comp k').Eqv (MeshTower.Hom.id T) ∧ (k'.comp k).Eqv (MeshTower.Hom.id _) ∧
      Tower.Hom.IsNatSq (ETrs.map hT (isClosedTower_CMshAux U hU N) k) J
        (etrsCMshAuxIso U hU N) (Tower.Hom.id U) ∧
      Tower.Hom.IsNatSq (ETrs.map (isClosedTower_CMshAux U hU N) hT k')
        (etrsCMshAuxIso U hU N) J (Tower.Hom.id U)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, PUnit.unit, trivial, trivial, trivial, trivial⟩
  | _ + 1, _, _, _, _, _, ⟨F, T⟩, ⟨hF, hT⟩, _, _, _, _, _, _, _, _, ⟨E, p, t⟩, ⟨hc, ht⟩, N, h,
    ⟨c, I⟩ => by
    let _ := p.fintypeTotal
    let _ : DecidableEq E := Classical.decEq _
    have hF' := MeshFamily.isClosedBundle_realStage (p := p) (hc := hc) (M := N)
    let r := MeshFamily.realIsoOver p hc N
    have hα : (h.fposIso.trans N.fposIso).trans N.fposIso.symm = h.fposIso := by
      ext a; simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply]
    set c' := (c.trans r.symm).cast hα
    have L := MeshFamily.LandData.of_isoOver hF hF' h c'
    set κ := MeshFamily.kappaStrat hF hF' h L N
    have hβ : c.toOrderIso = κ.fposIso.trans (MeshFamily.realCellModel p hc N).fposIso := by
      rw [MeshFamily.kappaStrat_fposIso hF hF' h c' L]
      refine DFunLike.ext _ _ fun a ↦ ?_
      change c.toOrderIso a = r.toOrderIso (((c.trans r.symm).cast hα).toOrderIso a)
      rw [IsoOver.cast_toOrderIso]
      exact (r.toOrderIso.apply_symm_apply _).symm
    obtain ⟨k, k', hk, hk', nk, nk'⟩ := exists_iso_CMshAux T hT t ht
      (MeshFamily.realCellModel p hc N) κ (I.cast hβ)
    refine ⟨⟨MeshFamily.kappaHom hF hF' h L N, k⟩, ⟨MeshFamily.kappaInvHom hF hF' h L N, k'⟩,
      ⟨MeshFamily.kappaInvHom_kappaHom hF hF' h L N, hk⟩,
      ⟨MeshFamily.kappaHom_kappaInvHom hF hF' h L N, hk'⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_left hβ nk⟩,
      ⟨fun e ↦ ?_, Tower.Hom.IsNatSq.of_cast_right hβ nk'⟩⟩
    · change (MeshFamily.realCellModel p hc N).fposIso (κ.fposIso e) = c.toOrderIso e
      rw [hβ]; rfl
    · change c.toOrderIso (κ.fposIso.symm e) = (MeshFamily.realCellModel p hc N).fposIso e
      rw [hβ, OrderIso.trans_apply, OrderIso.apply_symm_apply]

/-! ### Over the point -/

instance : Unique (FPos pointStrat.{u, v}) where
  default := ⟨PUnit.unit, ⟨PUnit.unit, rfl⟩⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

instance : Fintype (FPos pointStrat.{u, v}) := Fintype.ofSubsingleton default

instance : DecidableEq (FPos pointStrat.{u, v}) := fun a b ↦ isTrue (Subsingleton.elim a b)

/-- The point, modelled by its own fundamental poset. -/
def fposPointModel : CellModel pointStrat.{u, v} (FPos pointStrat.{u, v}) where
  φ :=
    { toFun _ := AbstractSimplicialComplex.vertex _ default
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv x := by
        refine (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ x ?_).symm
        obtain ⟨a, ha⟩ := AbstractSimplicialComplex.support_nonempty _ x
        exact Finset.eq_singleton_iff_unique_mem.2
          ⟨Subsingleton.elim a default ▸ ha, fun _ _ ↦ Subsingleton.elim _ _⟩
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  ι _ := PUnit.unit
  injective _ _ _ := Subsingleton.elim _ _
  label _ := rfl

lemma fposIso_point_eq {α β : FPos pointStrat.{u, v} ≃o FPos pointStrat.{u, v}} : α = β :=
  DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _

/-- **Essential injectivity of `ETrs` for closed `n`-meshes** (DD Prop 4.2.22, closed case over
the point): closed `n`-meshes with isomorphic fundamental trusses are isomorphic. Both are
isomorphic to the mesh realization of the fundamental truss of the second (`exists_iso_CMshAux`).
-/
theorem etrsEssInjClosed (n : ℕ) : ETrsEssInjClosed n := by
  intro M M' hM hM' ⟨I⟩
  set U := ETrs M' hM'
  have hU : U.IsClosed := isClosed_ETrs M' hM'
  obtain ⟨a, a', ha, ha', -⟩ := exists_iso_CMshAux M hM U hU fposPointModel
    (StratHomeo.refl pointStrat) (I.cast fposIso_point_eq)
  obtain ⟨b, b', hb, hb', -⟩ := exists_iso_CMshAux M' hM' U hU fposPointModel
    (StratHomeo.refl pointStrat) ((Tower.Iso.refl U).cast fposIso_point_eq)
  exact ⟨a.comp b', b.comp a', MeshTower.Hom.Eqv.cancel a a' b b' ha hb',
    MeshTower.Hom.Eqv.cancel b b' a a' hb ha'⟩

end FCT.Mesh
