module

public import FCT.Coarsening.CoarsestMesh

/-!
# Transport of 1-meshes along increasing homeomorphisms

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): transport of meshes
along framed homeomorphisms (our statement) and Lemma 5.29 (framed stratified homeomorphisms
preserve coarsest refining meshes), for `n = 1` over the point; `docs/ReferenceResults.md` row DD10.

A framed homeomorphism of subsets of `ℝ` is an increasing homeomorphism `e : Z ≃ₜ W`
(Term 5.28 for `n = 1`).

## Main declarations

* `MeshFamily.below_eq_card`, `MeshFamily.height_eq_card`: heights count the cut points below.
* `MeshFamily.supp_const`, `MeshFamily.cutSet_const`: the trivial family over a 1-mesh `M` has
  support and cuts those of `M`.
* **`MeshFamily.pushMesh`** and **`MeshFamily.meshSetoid_push`** (transport of meshes, for `n = 1`):
  a 1-mesh with support `Z` pushes forward along an increasing homeomorphism `e : Z ≃ₜ W` onto a
  bounded `W` to a 1-mesh with support `W`, whose strata are the images of the strata.
* **`coarsest_mesh1_transport`** (Lemma 5.29 for `n = 1`): an increasing homeomorphism carrying
  the strata of `f` to those of `g` carries the coarsest refining 1-mesh of `f` to that of `g`.
* `piSetoidCongr`, `NMesh.coarsest_closedMesh_transport`: the deduction of Lemma 5.29 for closed
  `n`-meshes, with the stagewise transport of refining meshes as a hypothesis.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

/-- The number of cuts below a point is the number of cut points below it. -/
lemma below_eq_card (F : MeshFamily σ) (b : B) (y : ℝ) :
    F.below b y = ((F.cutSet b).filter (· < y)).card := by
  classical
  unfold below cutSet
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
  exact F.cut_injective hi.1 hj.1 h

open Classical in
lemma height_eq_card (F : MeshFamily σ) (b : B) (y : ℝ) :
    F.height b y = 2 * ((F.cutSet b).filter (· < y)).card + if y ∈ F.cutSet b then 1 else 0 := by
  rw [height, below_eq_card]

lemma supp_const (M : Mesh1) (b : B) : (const σ M).supp b = M.supp := by
  ext y
  rw [M.mem_supp_iff]
  simp only [supp, const]
  constructor <;> rintro ⟨h₁, h₂⟩ <;>
    exact ⟨h₁.imp_right fun h ↦ ⟨h.2, h.1⟩, h₂.imp_right fun h ↦ ⟨h.2, h.1⟩⟩

lemma cutSet_const (M : Mesh1) (b : B) : (const σ M).cutSet b = M.cut := by
  ext c
  rw [mem_cutSet]
  simp only [const]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact M.cutAt_mem hi
  · intro hc
    have : c ∈ range (M.cut.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, i.2, by simp [Mesh1.cutAt]⟩

/-! ### Pushforward along increasing homeomorphisms -/

variable {Z W : Set ℝ}

open Classical in
/-- An increasing homeomorphism, extended by the identity off `Z`. -/
def extendMap (e : Z ≃ₜ W) (c : ℝ) : ℝ := if h : c ∈ Z then (e ⟨c, h⟩ : ℝ) else c

lemma extendMap_of_mem (e : Z ≃ₜ W) {c : ℝ} (h : c ∈ Z) : extendMap e c = e ⟨c, h⟩ := by
  simp only [extendMap, h, ↓reduceDIte]

lemma strictMonoOn_extendMap {e : Z ≃ₜ W} (he : StrictMono e) : StrictMonoOn (extendMap e) Z :=
  fun a ha c hc hac ↦ by
    rw [extendMap_of_mem e ha, extendMap_of_mem e hc]
    exact he (show (⟨a, ha⟩ : Z) < ⟨c, hc⟩ from hac)

variable (F : MeshFamily pointStrat.{0, 0}) (hF : F.supp PUnit.unit = Z) (e : Z ≃ₜ W)
  (he : StrictMono e) (hW : BddBelow W ∧ BddAbove W)

include hF in
lemma cutSet_subset : (F.cutSet PUnit.unit : Set ℝ) ⊆ Z := fun _ hc ↦
  hF ▸ (F.fib PUnit.unit).cut_subset hc

/-- **The pushforward of a 1-mesh** along an increasing homeomorphism onto a bounded set
(transport of meshes, for `n = 1`). -/
def pushMesh : Mesh1 where
  supp := W
  cut := (F.cutSet PUnit.unit).image (extendMap e)
  ordConnected := by
    have hZ : IsPreconnected Z := hF ▸ (F.fib PUnit.unit).ordConnected.isPreconnected
    have := Subtype.preconnectedSpace hZ
    have hr : range (fun z : Z ↦ (e z : ℝ)) = W := by
      ext w
      refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (e z).2, fun hw ↦ ⟨e.symm ⟨w, hw⟩, by simp⟩⟩
    rw [← isPreconnected_iff_ordConnected, ← hr]
    exact isPreconnected_range (continuous_subtypeVal.comp e.continuous)
  nonempty := by
    obtain ⟨y, hy⟩ := (F.fib PUnit.unit).nonempty
    exact ⟨_, (e ⟨y, hF ▸ hy⟩).2⟩
  bddBelow := hW.1
  bddAbove := hW.2
  cut_subset := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
    rw [extendMap_of_mem e (cutSet_subset F hF hc)]
    exact (e _).2
  isLeast_mem := by
    intro x hx
    set z := e.symm ⟨x, hx.1⟩
    have hz : IsLeast (F.fib PUnit.unit).supp z := by
      refine ⟨hF ▸ z.2, fun z' hz' ↦ ?_⟩
      have hz'Z : z' ∈ Z := hF ▸ hz'
      have : e z ≤ e ⟨z', hz'Z⟩ := by
        simp only [z, Homeomorph.apply_symm_apply]
        exact hx.2 (e ⟨z', hz'Z⟩).2
      exact (he.le_iff_le.1 this : z ≤ ⟨z', hz'Z⟩)
    refine Finset.mem_image.2 ⟨z, (F.fib PUnit.unit).isLeast_mem _ hz, ?_⟩
    rw [extendMap_of_mem e z.2]
    simp [z]
  isGreatest_mem := by
    intro x hx
    set z := e.symm ⟨x, hx.1⟩
    have hz : IsGreatest (F.fib PUnit.unit).supp z := by
      refine ⟨hF ▸ z.2, fun z' hz' ↦ ?_⟩
      have hz'Z : z' ∈ Z := hF ▸ hz'
      have : e ⟨z', hz'Z⟩ ≤ e z := by
        simp only [z, Homeomorph.apply_symm_apply]
        exact hx.2 (e ⟨z', hz'Z⟩).2
      exact (he.le_iff_le.1 this : ⟨z', hz'Z⟩ ≤ z)
    refine Finset.mem_image.2 ⟨z, (F.fib PUnit.unit).isGreatest_mem _ hz, ?_⟩
    rw [extendMap_of_mem e z.2]
    simp [z]

/-- The pushforward family over the point. -/
def push : MeshFamily pointStrat.{0, 0} := const pointStrat (pushMesh F hF e he hW)

lemma supp_push : (push F hF e he hW).supp PUnit.unit = W := supp_const _ _

/-- The pushforward keeps heights. -/
lemma height_push (z : Z) :
    (push F hF e he hW).height PUnit.unit (e z) = F.height PUnit.unit z := by
  classical
  have hmono := strictMonoOn_extendMap he
  have hsub := cutSet_subset F hF
  have hz : (e z : ℝ) = extendMap e z := (extendMap_of_mem e z.2).symm
  rw [height_eq_card, height_eq_card, push, cutSet_const]
  simp only [pushMesh]
  rw [hz]
  congr 2
  · rw [Finset.filter_image, Finset.card_image_of_injOn (hmono.injOn.mono fun c hc ↦
      hsub (Finset.mem_filter.1 hc).1)]
    congr 1
    exact Finset.filter_congr fun c hc ↦ hmono.lt_iff_lt (hsub hc) z.2
  · have : extendMap e z ∈ (F.cutSet PUnit.unit).image (extendMap e) ↔
        (z : ℝ) ∈ F.cutSet PUnit.unit := by
      refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image_of_mem _ h⟩
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h
      rwa [← hmono.injOn (hsub hc) z.2 hce]
    simp only [this]

/-- **Pushforward of 1-meshes** (transport of meshes, for `n = 1`): the strata of the pushforward
are the images of the strata. -/
theorem meshSetoid_push :
    meshSetoid W (push F hF e he hW) = Setoid.congrEquiv e.toEquiv (meshSetoid Z F) := by
  ext w w'
  change (push F hF e he hW).height PUnit.unit w = (push F hF e he hW).height PUnit.unit w' ↔
    F.height PUnit.unit (e.symm w) = F.height PUnit.unit (e.symm w')
  rw [← height_push F hF e he hW, ← height_push F hF e he hW]
  simp

end MeshFamily

/-! ### Lemma 5.29 for `n = 1` -/

section Transport

variable {Z W : Set ℝ}

lemma strictMono_symm {e : Z ≃ₜ W} (he : StrictMono e) : StrictMono e.symm := by
  intro a c hac
  by_contra h
  rw [not_lt] at h
  have := he.monotone h
  simp only [Homeomorph.apply_symm_apply] at this
  exact (lt_irrefl _ (hac.trans_le this))

lemma bdd_of_mem_refiningMeshes {I : Type*} {f : Z → I} {r : Setoid Z}
    (hr : r ∈ refiningMeshes Z f) : BddBelow Z ∧ BddAbove Z := by
  obtain ⟨F, hF, -, -⟩ := hr
  exact ⟨hF ▸ (F.fib PUnit.unit).bddBelow, hF ▸ (F.fib PUnit.unit).bddAbove⟩

lemma congrEquiv_ker {I I' : Type*} {f : Z → I} {g : W → I'} (e : Z ≃ₜ W)
    (hfg : ∀ z z', f z = f z' ↔ g (e z) = g (e z')) :
    Setoid.congrEquiv e.toEquiv (Setoid.ker f) = Setoid.ker g := by
  ext w w'
  change f (e.symm w) = f (e.symm w') ↔ g w = g w'
  rw [hfg]
  simp

lemma image_refiningMeshes {I I' : Type*} {f : Z → I} {g : W → I'} (e : Z ≃ₜ W)
    (he : StrictMono e) (hfg : ∀ z z', f z = f z' ↔ g (e z) = g (e z'))
    (hZ : BddBelow Z ∧ BddAbove Z) (hW : BddBelow W ∧ BddAbove W) :
    Setoid.congrEquiv e.toEquiv '' refiningMeshes Z f = refiningMeshes W g := by
  have hgf : ∀ w w', g w = g w' ↔ f (e.symm w) = f (e.symm w') := fun w w' ↦ by
    rw [hfg]; simp
  ext s
  constructor
  · rintro ⟨r, ⟨F, hF, rfl, hr⟩, rfl⟩
    refine ⟨F.push hF e he hW, F.supp_push hF e he hW, (F.meshSetoid_push hF e he hW).symm, ?_⟩
    rw [← congrEquiv_ker e hfg]
    exact (Setoid.congrEquiv e.toEquiv).monotone hr
  · rintro ⟨N, hN, rfl, hs⟩
    refine ⟨Setoid.congrEquiv e.symm.toEquiv (meshSetoid W N),
      ⟨N.push hN e.symm (strictMono_symm he) hZ, N.supp_push _ _ _ _,
        (N.meshSetoid_push _ _ _ _).symm, ?_⟩, ?_⟩
    · rw [← congrEquiv_ker e.symm hgf]
      exact (Setoid.congrEquiv e.symm.toEquiv).monotone hs
    · ext w w'
      change (meshSetoid W N) (e (e.symm w)) (e (e.symm w')) ↔ _
      simp

/-- **Increasing stratified homeomorphisms preserve coarsest refining 1-meshes** (DD Lemma 5.29
for `n = 1`): an increasing homeomorphism `e : Z ≃ₜ W` carrying the strata of `f` to the strata of
`g` carries the coarsest refining 1-mesh of `f` to the coarsest refining 1-mesh of `g`. -/
theorem coarsest_mesh1_transport {I I' : Type*} {f : Z → I} {g : W → I'} (e : Z ≃ₜ W)
    (he : StrictMono e) (hfg : ∀ z z', f z = f z' ↔ g (e z) = g (e z')) {m : Setoid Z}
    {m' : Setoid W} (hm : IsCoarsest (refiningMeshes Z f) m)
    (hm' : IsCoarsest (refiningMeshes W g) m') : Setoid.congrEquiv e.toEquiv m = m' :=
  hm.map_eq hm' _ (image_refiningMeshes e he hfg (bdd_of_mem_refiningMeshes hm.mem)
    (bdd_of_mem_refiningMeshes hm'.mem))

end Transport

/-! ### The deduction of Lemma 5.29 for `n`-meshes from transport -/

/-- Levelwise transport of towers of partitions along stagewise bijections. -/
def piSetoidCongr {ι : Type*} {X Y : ι → Type*} (e : ∀ k, X k ≃ Y k) :
    (∀ k, Setoid (X k)) ≃o (∀ k, Setoid (Y k)) where
  toFun r k := Setoid.congrEquiv (e k) (r k)
  invFun s k := (Setoid.congrEquiv (e k)).symm (s k)
  left_inv r := funext fun k ↦ (Setoid.congrEquiv (e k)).symm_apply_apply (r k)
  right_inv s := funext fun k ↦ (Setoid.congrEquiv (e k)).apply_symm_apply (s k)
  map_rel_iff' := by
    intro r s
    simp only [Equiv.coe_fn_mk, Pi.le_def, OrderIso.le_iff_le]

/-- **Lemma 5.29 from transport** (the proof of DD Lemma 5.29 for closed `n`-meshes, given
stagewise transport): stagewise bijections that carry the refining closed meshes of `f` onto those
of `g` carry the coarsest refining closed mesh of `f` to that of `g`. -/
theorem NMesh.coarsest_closedMesh_transport {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}
    {I I' : Type*} {f : Z (Fin.last n) → I} {g : W (Fin.last n) → I'} (e : ∀ k, Z k ≃ W k)
    (he : piSetoidCongr e ''
      NMesh.refiningClosedMeshes Z f = NMesh.refiningClosedMeshes W g)
    {m : ∀ k, Setoid (Z k)} {m' : ∀ k, Setoid (W k)}
    (hm : IsCoarsest (NMesh.refiningClosedMeshes Z f) m)
    (hm' : IsCoarsest (NMesh.refiningClosedMeshes W g) m') :
    piSetoidCongr e m = m' :=
  hm.map_eq hm' _ he

end FCT.Mesh
