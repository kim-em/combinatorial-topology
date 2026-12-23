module

public import FCT.Realization.Functor

/-!
# The equivalence of meshes and trusses, closed case: statement

The closed case of the weak equivalence of meshes and trusses (Dorn–Douglas, *Framed
combinatorial topology*, Thm 4.69, arXiv:2112.14700), in its 1-categorical shadow.

* **`FCT.Mesh.isClosed_ETrs`**: the entrance path truss of a closed `n`-mesh is a closed `n`-truss.
* **`FCT.Mesh.MeshTrussEquivClosed`**: `ETrs` is essentially surjective (`ETrsEssSurjClosed`),
  conservative (`ETrsConservClosed`, Prop 4.83) and full on singular maps
  (`ETrsFullClosed`) on closed `n`-meshes.
* **`FCT.Mesh.etrsEssSurjClosed`**: essential surjectivity, by the classifying mesh `CMsh`.

Conservativity and fullness are stated here and proved later (`etrsConservClosed`,
`etrsFullClosed`). The enriched statement, with the hom spaces up to homotopy, is
`MeshTrussWeakEquivClosed` (FCT/Realization/HomWeakEquiv.lean).
-/

@[expose] public section

noncomputable section

open Set FCT.Truss

/-! ### Singular maps of trusses -/

namespace FCT.Truss

universe u

/-- A map of 1-truss bundles is **singular** if it sends singular elements to singular elements,
that is, it does not raise dimensions (DD Def 2.16, fibrewise as in Term 2.64). -/
def Bundle.HomOver.IsSingular {E E' F F' : Type u} [PartialOrder E] [PartialOrder E']
    [PartialOrder F] [PartialOrder F'] {p : Bundle E F} {p' : Bundle E' F'} {a : E →o E'}
    (c : p.HomOver p' a) : Prop :=
  ∀ e, p'.dim (c.toFun e) ≤ p.dim e

/-- A map of truss towers is **singular** if each of its levels is. -/
def Tower.Hom.IsSingular : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨c, h⟩ => c.IsSingular ∧ Tower.Hom.IsSingular h

end FCT.Truss

namespace FCT.Mesh

universe u v

/-! ### Entrance path trusses of closed meshes are closed -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} [Fact (IsEntrAntisymm σ)]
  {F : MeshFamily σ}

/-- **The fibres of the entrance path truss bundle of a closed 1-mesh bundle are closed.** -/
theorem isClosed_fibStr (hF : F.IsClosedBundle) (x : FPos σ) : (F.fibStr x).IsClosed := by
  intro a ha
  obtain ⟨b, hb⟩ := x.2
  have hb : σ b = x.1 := hb
  have hlo : F.minH x.1 = 1 := by simp [minH, hb ▸ (hF.2 b).1]
  have hhi : F.maxH x.1 = 2 * F.ncut x.1 - 1 := by simp [maxH, hb ▸ (hF.2 b).2]
  have hev : ht a % 2 = 0 := by
    rw [fibStr_dim] at ha; split_ifs at ha with h
    · exact h
    · exact absurd ha (by decide)
  obtain ⟨h₁, h₂⟩ := ht_mem a
  refine ⟨⟨Fib.mk x (k := ht a - 1) (by omega) (by omega), ?_⟩,
    ⟨Fib.mk x (k := ht a + 1) (by omega) (by omega), ?_⟩⟩
  · rw [fibStr_fLT, ht_mk]; omega
  · rw [fibStr_fLT, ht_mk]; omega

end MeshFamily

/-- **The entrance path truss of a closed tower is closed.** -/
theorem isClosed_ETrs : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.IsClosedTower) →
    (ETrs T hT).IsClosed
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨hF, hT⟩ =>
    ⟨fun x ↦ MeshFamily.isClosed_fibStr hF x, isClosed_ETrs T hT⟩

/-! ### Isomorphisms of mesh towers -/

/-- Two mesh towers over the same base are **isomorphic** if there are mutually inverse maps
of mesh towers between them over the identity of the base.  Composites are compared as maps
(`MeshTower.Hom.Eqv`), so label maps only matter on the labels of nonempty strata. -/
def MeshTower.Isomorphic {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (T T' : MeshTower n σ) : Prop :=
  ∃ (h : T.Hom T' (StratMap.id σ)) (k : T'.Hom T (StratMap.id σ)),
    (h.comp k).Eqv (MeshTower.Hom.id T) ∧ (k.comp h).Eqv (MeshTower.Hom.id T')

/-! ### The statement -/

/-- **Essential surjectivity** of `ETrs` on closed `n`-meshes: every closed `n`-truss is the
entrance path truss of a closed `n`-mesh. -/
def ETrsEssSurjClosed (n : ℕ) : Prop :=
  ∀ T : Truss.Tower n (PartOrd.of PUnit.{1}), T.IsClosed →
    ∃ (M : NMesh n) (hM : M.IsClosedTower), Nonempty (Tower.Iso (ETrs M hM) T
      pointModel.{0, 0, 0}.fposIso)

/-- **Conservativity** of `ETrs` on closed `n`-meshes (DD Prop 4.83 over the point):
closed `n`-meshes with isomorphic entrance path trusses are isomorphic. -/
def ETrsConservClosed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    Nonempty (Tower.Iso (ETrs M hM) (ETrs M' hM') (OrderIso.refl _)) → M.Isomorphic M'

/-- **Fullness** of `ETrs` on closed `n`-meshes and singular maps: every singular map of the
entrance path trusses is the entrance path truss map of a map of meshes. This is the `π₀`-part of
weak faithfulness (DD §4.2.3); the contractibility of the fibres of the map of mapping spaces is
`ETrsWeakEquivHomClosed` (FCT/Realization/HomWeakEquiv.lean). -/
def ETrsFullClosed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id), c.IsSingular →
    ∃ h : M.Hom M' (StratMap.id pointStrat), ETrsGen.map _ _ h = c

/-- **The weak equivalence of meshes and trusses, closed case** (DD Thm 4.69), in its
`1`-categorical shadow: the entrance path truss functor from closed `n`-meshes to closed `n`-trusses
(`isClosed_ETrs`, `ETrsGen.map_id`, `ETrsGen.map_comp`) is essentially surjective, conservative,
and full on singular maps. -/
def MeshTrussEquivClosed (n : ℕ) : Prop :=
  ETrsEssSurjClosed n ∧ ETrsConservClosed n ∧ ETrsFullClosed n

/-- **`ETrs` is essentially surjective on closed `n`-meshes**, by the classifying mesh
(DD Obs 4.108). -/
theorem etrsEssSurjClosed (n : ℕ) : ETrsEssSurjClosed n := fun T hT ↦
  ⟨CMsh T hT, isClosedTower_CMsh T hT, ⟨etrsCMshIso T hT⟩⟩

end FCT.Mesh
