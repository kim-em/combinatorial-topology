module

public import FCT.Realization.ConservativityTower

/-!
# Fullness of `ETrs` for closed `n`-meshes, and the closed equivalence

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): the `π₀`-part of weak faithfulness
of the entrance path truss functor (§4.2.3), closed case over the point, and with it the closed case
of Thm 4.69 in its 1-categorical shadow (`MeshTrussEquivClosed`).

* `Tower.Hom.IsNatSq.comp`: natural squares compose. `Tower.Hom.IsNatSq.eqv_of_refl`: a natural
  square between identity isomorphisms says the maps agree. `Tower.Hom.eq_of_eqv`: maps of truss
  towers over the same base map that agree are equal.
* `ETrs.map_comp`, and `ETrsGen.map_heq`: on closed towers `ETrsGen.map` is `ETrs.map`.
* **`FCT.Mesh.etrsFullClosed`**: every map `c` of entrance path trusses of closed `n`-meshes `M`,
  `M'` over the point is `ETrs` of a map of meshes. It is the composite
  `M ≅ CMsh (ETrs M) → CMsh (ETrs M') ≅ M'` of the isomorphisms of `exists_iso_CMshAux` with the
  classifying mesh of `c` (`CMshAux.map`). On entrance path trusses the isomorphisms are identities
  through `etrsCMshAuxIso`, and the realization is `c` by naturality (`isNatSq_etrsCMshAuxIso`).
  Singularity of `c` is not used.
* **`FCT.Mesh.meshTrussEquivClosed`**: `MeshTrussEquivClosed n` for all `n`.
-/

@[expose] public section

noncomputable section

namespace FCT.Truss

universe u u'

/-- **Natural squares compose.** -/
theorem Tower.Hom.IsNatSq.comp : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {C C' C'' : PartOrd.{u'}} →
    {T : Tower n B} → {T' : Tower n B'} → {T'' : Tower n B''} → {S : Tower n C} →
    {S' : Tower n C'} → {S'' : Tower n C''} → {a : B →o B'} → {b : B' →o B''} → {β : B ≃o C} →
    {β' : B' ≃o C'} → {β'' : B'' ≃o C''} → {a' : C →o C'} → {b' : C' →o C''} →
    {x : T.Hom T' a} → {x' : T'.Hom T'' b} → {I : Tower.Iso T S β} → {J : Tower.Iso T' S' β'} →
    {K : Tower.Iso T'' S'' β''} → {y : S.Hom S' a'} → {y' : S'.Hom S'' b'} →
    Tower.Hom.IsNatSq x I J y → Tower.Hom.IsNatSq x' J K y' →
    Tower.Hom.IsNatSq (x.comp x') I K (y.comp y')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩,
    _, _, _, _, _, _, _, ⟨c, _⟩, ⟨c', _⟩, ⟨i, _⟩, ⟨_, _⟩, ⟨i'', _⟩, ⟨d, _⟩, ⟨d', _⟩, ⟨e₁, e₂⟩,
    ⟨f₁, f₂⟩ =>
    ⟨fun e ↦ by
      change i''.toOrderIso (c'.toFun (c.toFun e)) = d'.toFun (d.toFun (i.toOrderIso e))
      rw [f₁, e₁],
      Tower.Hom.IsNatSq.comp e₂ f₂⟩

/-- A natural square between identity isomorphisms says the two maps agree. -/
theorem Tower.Hom.IsNatSq.eqv_of_refl : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {a a' : B →o B'} → {x : T.Hom T' a} → {y : T.Hom T' a'} →
    Tower.Hom.IsNatSq x (Tower.Iso.refl T) (Tower.Iso.refl T') y → x.Eqv y
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨e₁, e₂⟩ =>
    ⟨e₁, Tower.Hom.IsNatSq.eqv_of_refl e₂⟩

/-- Maps of truss towers over the same base map that agree are equal. -/
theorem Tower.Hom.eq_of_eqv : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (x y : T.Hom T' α) → x.Eqv y → x = y
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩, ⟨d, k⟩, ⟨e₁, e₂⟩ => by
    obtain rfl := Bundle.HomOver.ext e₁
    rw [Tower.Hom.eq_of_eqv h k e₂]

end FCT.Truss

namespace FCT.Mesh

open FCT.Truss

universe u v w

/-- **`ETrs` preserves composition**, closed towers. -/
theorem ETrs.map_comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {B'' : Type u} →
    [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} → [Fact (IsEntrAntisymm σ'')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    (hT : T.IsClosedTower) → (hT' : T'.IsClosedTower) → (hT'' : T''.IsClosedTower) →
    {f : StratMap σ σ'} → {g : StratMap σ' σ''} → (h : T.Hom T' f) → (k : T'.Hom T'' g) →
    ETrs.map hT hT'' (h.comp k) = (ETrs.map hT hT' h).comp (ETrs.map hT' hT'' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩,
    ⟨_, hT'⟩, ⟨_, hT''⟩, _, _, ⟨_, h⟩, ⟨_, k⟩ => by
    simp only [ETrs.map, MeshTower.Hom.comp, ETrs, Tower.Hom.comp]
    exact Sigma.ext rfl (heq_of_eq (ETrs.map_comp hT hT' hT'' h k))

lemma hom_heq {n : ℕ} {B B' E E' : Type w} [PartialOrder B] [PartialOrder B'] [PartialOrder E]
    [PartialOrder E'] {p : Bundle B E} {p' : Bundle B' E'} {α : B →o B'} (d : p.HomOver p' α)
    {t₁ t₂ : Truss.Tower n (PartOrd.of E)} {t₁' t₂' : Truss.Tower n (PartOrd.of E')}
    (e : t₁ = t₂) (e' : t₁' = t₂') {x₁ : t₁.Hom t₁' d.toFun} {x₂ : t₂.Hom t₂' d.toFun}
    (hx : HEq x₁ x₂) :
    HEq (⟨d, x₁⟩ : Tower.Hom (n := n + 1) (B := PartOrd.of B) (B' := PartOrd.of B')
        ⟨PartOrd.of E, p, t₁⟩ ⟨PartOrd.of E', p', t₁'⟩ α)
      (⟨d, x₂⟩ : Tower.Hom (n := n + 1) (B := PartOrd.of B) (B' := PartOrd.of B')
        ⟨PartOrd.of E, p, t₂⟩ ⟨PartOrd.of E', p', t₂'⟩ α) := by
  subst e e'
  rw [eq_of_heq hx]

/-- **On closed towers `ETrsGen.map` is `ETrs.map`**, over `eTrsGen_eq_eTrs`. -/
theorem ETrsGen.map_heq : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.IsClosedTower) → (hT' : T'.IsClosedTower) →
    {f : StratMap σ σ'} → (h : T.Hom T' f) →
    HEq (ETrsGen.map (T.hasEntrBundles_of_isClosedTower hT) (T'.hasEntrBundles_of_isClosedTower hT') h)
      (ETrs.map hT hT' h)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, ⟨hF, hT⟩, ⟨hF', hT'⟩, _, ⟨c, h⟩ => by
    exact hom_heq (c.entrMap (MeshFamily.isEntrBundle_of_isClosedBundle hF)
      (MeshFamily.isEntrBundle_of_isClosedBundle hF')) (eTrsGen_eq_eTrs T hT) (eTrsGen_eq_eTrs T' hT')
      (ETrsGen.map_heq hT hT' h)

/-- The model of the point by its entrance path poset is compatible with the identity. -/
lemma CellModel.compat_fposPointModel :
    fposPointModel.{0, 0}.Compat fposPointModel.{0, 0} (StratMap.id pointStrat) OrderHom.id where
  φ_apply x := by rw [FCT.Geometry.OrdReal.map_id]; rfl
  lab_ι _ := rfl

/-- **Fullness of `ETrs` for closed `n`-meshes** (DD §4.2.3, `π₀`-part of weak faithfulness, closed
case over the point): every map of the entrance path trusses of closed `n`-meshes is the entrance path
truss map of a map of meshes, namely the classifying mesh of the truss map between the classifying
meshes, conjugated by the isomorphisms of conservativity. -/
theorem etrsFullClosed (n : ℕ) : ETrsFullClosed n := by
  intro M M' hM hM' c _
  set U := ETrs M hM
  set U' := ETrs M' hM'
  have hU : U.IsClosed := isClosed_ETrs M hM
  have hU' : U'.IsClosed := isClosed_ETrs M' hM'
  obtain ⟨a, -, -, -, na, -⟩ := exists_iso_CMshAux M hM U hU fposPointModel
    (StratHomeo.refl pointStrat) ((Tower.Iso.refl U).cast fposIso_point_eq)
  obtain ⟨-, b', -, -, -, nb'⟩ := exists_iso_CMshAux M' hM' U' hU' fposPointModel
    (StratHomeo.refl pointStrat) ((Tower.Iso.refl U').cast fposIso_point_eq)
  have hty : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id = U.Hom U' OrderHom.id := by
    rw [eTrsGen_eq_eTrs, eTrsGen_eq_eTrs]
  set c₀ : U.Hom U' OrderHom.id := cast hty c
  let g := CMshAux.map hU hU' c₀ CellModel.compat_fposPointModel
  refine ⟨a.comp (g.comp b'), ?_⟩
  have hnat := na.comp ((isNatSq_etrsCMshAuxIso hU hU' c₀ CellModel.compat_fposPointModel
    (isClosedTower_CMshAux U hU fposPointModel) (isClosedTower_CMshAux U' hU' fposPointModel)).comp
    nb')
  have hE := Tower.Hom.IsNatSq.eqv_of_refl
    (Tower.Hom.IsNatSq.of_cast_right _ (Tower.Hom.IsNatSq.of_cast_left _ hnat))
  rw [Tower.Hom.id_comp, Tower.Hom.comp_id] at hE
  have e₁ : ETrs.map hM hM' (a.comp (g.comp b')) =
      (ETrs.map hM (isClosedTower_CMshAux U hU _) a).comp
        ((ETrs.map _ (isClosedTower_CMshAux U' hU' _) g).comp (ETrs.map _ hM' b')) := by
    rw [ETrs.map_comp hM (isClosedTower_CMshAux U hU _) hM', ETrs.map_comp
      (isClosedTower_CMshAux U hU _) (isClosedTower_CMshAux U' hU' _) hM']
    rfl
  rw [← e₁] at hE
  have he := Tower.Hom.eq_of_eqv _ _ hE
  exact eq_of_heq ((ETrsGen.map_heq hM hM' _).trans ((heq_of_eq he).trans (cast_heq hty c)))

/-- **The weak equivalence of meshes and trusses, closed case** (DD Thm 4.69), in its
`1`-categorical shadow: `ETrs` on closed `n`-meshes is essentially surjective, essentially
injective, and full. -/
theorem meshTrussEquivClosed (n : ℕ) : MeshTrussEquivClosed n :=
  ⟨etrsEssSurjClosed n, etrsConservClosed n, etrsFullClosed n⟩

end FCT.Mesh
