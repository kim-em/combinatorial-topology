module

public import FCT.Realization.HomSpace
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# The entrance path truss functor on all maps, with the specialization topology

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Prop 4.80.

The maps of truss towers over a fixed base map are compared pointwise at every level
(`FCT.Truss.Tower.Hom.LE`, the natural transformations of the hom poset), and topologized by the
specialization topology of that preorder, whose open sets are the lower sets
(`Topology.WithLowerSet`).

* **`eventually_closureMeets`**: in a space with finitely many nonempty strata, every point has a
  neighbourhood whose points lie in strata whose closures contain it.
* **`MeshTower.Hom.eventually_labLE`**: near any map of mesh towers over bases with finitely many
  strata, every map sends every point of every stage into a stratum whose closure meets the stratum
  of its image under the given map; so its entrance path truss map lies below
  (`ETrsGen.map_le_of_labLE`).
* **`MeshTower.continuous_etrsSp`**: the entrance path truss functor on the space of all maps of two
  mesh towers with entrance path trusses, over a base map, is continuous into the truss maps with
  the specialization topology (DD Prop 4.80). No closedness, openness or bundle condition is needed
  beyond the existence of the entrance path trusses: only finitely many strata in both bases.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Truss

/-! ### The hom preorder of truss towers -/

namespace FCT.Truss

universe u

/-- **Pointwise comparison of maps of truss towers**, level by level: the arrows of the hom poset
(natural transformations). The base maps may differ. -/
def Tower.Hom.LE : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α β : B →o B'} → T.Hom T' α → T.Hom T' β → Prop
  | 0, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    (∀ e, c.toFun e ≤ d.toFun e) ∧ Tower.Hom.LE h k

theorem Tower.Hom.LE.refl : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (h : T.Hom T' α) → h.LE h
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, ⟨_, h⟩ => ⟨fun _ ↦ le_rfl, Tower.Hom.LE.refl h⟩

theorem Tower.Hom.LE.trans : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α β γ : B →o B'} → {h : T.Hom T' α} → {k : T.Hom T' β} →
    {l : T.Hom T' γ} → h.LE k → k.LE l → h.LE l
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e₁, a₁⟩, ⟨e₂, a₂⟩ =>
    ⟨fun e ↦ (e₁ e).trans (e₂ e), Tower.Hom.LE.trans a₁ a₂⟩

/-- The **hom preorder** of maps of truss towers over a fixed base map. -/
instance Tower.Hom.preorder {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'}
    {α : B →o B'} : Preorder (T.Hom T' α) where
  le := Tower.Hom.LE
  le_refl := Tower.Hom.LE.refl
  le_trans _ _ _ := Tower.Hom.LE.trans

end FCT.Truss

namespace FCT.Mesh

universe u v

/-! ### Nearby points lie in strata whose closures contain them -/

/-- **In a space with finitely many nonempty strata, nearby points lie in strata whose closures
contain the given point**: the union of the closures of the other strata is closed. -/
theorem eventually_closureMeets {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ : Y → J}
    [Finite (FPos τ)] (y : Y) : ∀ᶠ y' in 𝓝 y, ClosureMeets τ (τ y') (τ y) := by
  set C : Set Y := ⋃ r ∈ {r : FPos τ | y ∉ closure (τ ⁻¹' {r.1})}, closure (τ ⁻¹' {r.1})
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hy : y ∉ C := by
    simp only [C, mem_iUnion, not_exists]
    exact fun r hr hm ↦ hr hm
  filter_upwards [hC.isOpen_compl.mem_nhds hy] with y' hy'
  by_contra hne
  refine hy' (mem_iUnion₂.2 ⟨⟨τ y', y', rfl⟩, fun hm ↦ hne ⟨y, hm, rfl⟩, subset_closure rfl⟩)

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F : MeshFamily σ} {F' : MeshFamily σ'}

/-- **Near a map of 1-mesh families, every map sends every point into a stratum whose closure
meets the stratum of its image under the given map**, when source and target bases have finitely
many strata. -/
theorem Hom.eventually_forall_closureMeets [Finite (FPos σ)] [Finite (FPos σ')]
    {f : StratMap σ σ'} (c : Hom F F' f) :
    ∀ᶠ e in 𝓝 c.cmap, ∀ (g : StratMap σ σ') (d : Hom F F' g), d.cmap = e →
      ∀ z, ClosureMeets F'.tot (F'.tot (d.toFun z)) (F'.tot (c.toFun z)) := by
  have hall := eventually_all.2 fun t : FPos F.tot ↦
    ((continuous_eval_const (F := C(F.total, F'.total)) t.2.some).tendsto c.cmap).eventually
      (eventually_closureMeets (τ := F'.tot) (c.cmap t.2.some))
  filter_upwards [hall] with e he g d hde z
  set t : FPos F.tot := ⟨F.tot z, z, rfl⟩
  have hw : F.tot t.2.some = F.tot z := t.2.some_mem
  have h₁ : F'.tot (d.toFun z) = F'.tot (e t.2.some) := by
    rw [← hde, cmap_apply, d.comm, d.comm, hw]
  have h₂ : F'.tot (c.toFun z) = F'.tot (c.toFun t.2.some) := by
    rw [c.comm, c.comm, hw]
  rw [h₁, h₂]
  exact he t

/-- Maps sending every point into the closure of the stratum of the image under another map have
entrance path labels below it. -/
lemma Hom.entr_lab_of_tot {f g : StratMap σ σ'} {c : Hom F F' f} {d : Hom F F' g}
    (h : ∀ z, Entr F'.tot (F'.tot (c.toFun z)) (F'.tot (d.toFun z))) {t : S × ℕ}
    (ht : (F.tot ⁻¹' {t}).Nonempty) : Entr F'.tot (c.lab t) (d.lab t) := by
  obtain ⟨z, rfl⟩ := ht
  rw [← c.comm, ← d.comm]
  exact h z

end MeshFamily

namespace MeshTower

/-- A map of mesh towers sends every point of every stage into the closure of the stratum of its
image under another map, up to entrance paths. -/
def Hom.LabLE : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f g : StratMap σ σ'} → T.Hom T' f →
    T.Hom T' g → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨F', _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩ =>
    (∀ z, Entr F'.tot (F'.tot (c.toFun z)) (F'.tot (d.toFun z))) ∧ Hom.LabLE h k

/-- **Near any map of mesh towers over bases with finitely many strata, every map lies below it
stage by stage**, in the sense of `Hom.LabLE`. -/
theorem Hom.eventually_labLE : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Finite (FPos σ)] → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → [Finite (FPos σ')] → {T : MeshTower n σ} → {T' : MeshTower n σ'} →
    {f : StratMap σ σ'} → (h : T.Hom T' f) →
    ∀ᶠ e in 𝓝 h.data, ∀ (g : StratMap σ σ') (k : T.Hom T' g), k.data = e → k.LabLE h
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Eventually.of_forall fun _ _ _ _ ↦ trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, _, ⟨c, h⟩ => by
    have E₁ := MeshFamily.Hom.eventually_forall_closureMeets c
    have E₂ := Hom.eventually_labLE h
    have E := E₁.prod_mk E₂
    rw [← nhds_prod_eq] at E
    refine E.mono ?_
    rintro ⟨e₁, e₂⟩ ⟨H₁, H₂⟩ g ⟨d, k⟩ hdk
    exact ⟨fun z ↦ .single (H₁ g d (congrArg Prod.fst hdk) z),
      H₂ d.toStratMap k (congrArg Prod.snd hdk)⟩

/-- **Maps below another map, stage by stage, have entrance path truss maps below its one.** -/
theorem ETrsGen.map_le_of_labLE : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} →
    [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) →
    (hT' : T'.HasEntrBundles) → {f g : StratMap σ σ'} → {h : T.Hom T' f} → {k : T.Hom T' g} →
    h.LabLE k → (ETrsGen.map hT hT' h).LE (ETrsGen.map hT hT' k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, _, ⟨_, _⟩, ⟨_, _⟩,
    ⟨he, hk⟩ =>
    ⟨fun t ↦ MeshFamily.Hom.entr_lab_of_tot he t.2, ETrsGen.map_le_of_labLE hT hT' hk⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')] {T : MeshTower n σ}
  {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **Near any map, the entrance path truss maps lie below its one.** -/
theorem eventually_etrsSp_le [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) (e : HomSp T T' f) :
    ∀ᶠ e' in 𝓝 e, etrsSp hT hT' e' ≤ etrsSp hT hT' e := by
  obtain ⟨h, hh⟩ := e.2
  have E := Hom.eventually_labLE h
  rw [hh] at E
  filter_upwards [(continuous_subtypeVal.tendsto e).eventually E] with e' he'
  obtain ⟨k, hk⟩ := e'.2
  rw [etrsSp_eq hT hT' e' k hk, etrsSp_eq hT hT' e h hh]
  exact ETrsGen.map_le_of_labLE hT hT' (he' f k hk)

/-- **The entrance path truss functor is continuous on the space of all maps** of mesh towers over
bases with finitely many strata, into the truss maps with the specialization topology of the hom
preorder, whose open sets are the lower sets (DD Prop 4.80). -/
theorem continuous_etrsSp [Finite (FPos σ)] [Finite (FPos σ')] (hT : T.HasEntrBundles)
    (hT' : T'.HasEntrBundles) :
    Continuous fun e : HomSp T T' f ↦ WithLowerSet.toLowerSet (etrsSp hT hT' e) := by
  refine continuous_def.2 fun s hs ↦ isOpen_iff_mem_nhds.2 fun e he ↦ ?_
  have hs' : IsLowerSet s := Topology.IsLowerSet.isOpen_iff_isLowerSet.1 hs
  filter_upwards [eventually_etrsSp_le hT hT' e] with e' he'
  exact hs' (WithLowerSet.toLowerSet_le_iff.2 he') he

end MeshTower

end FCT.Mesh
