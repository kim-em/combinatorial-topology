module

public import FCT.Coarsening.Transport
public import FCT.Coarsening.Stages
public import Mathlib.Data.Fin.Tuple.Take

/-!
# Pushing closed mesh towers along framed homeomorphisms

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700): the transport of meshes along
framed homeomorphisms used in the proof of Lemma 5.29; `docs/ReferenceResults.md` row DD10.

## Setting

A framed map of subsets of `ℝⁿ` descends along all the projections `ℝ^(k+1) → ℝ^k`, so it is
triangular: its `(k+1)`-st coordinate is a function `ψ k` of the first `k` coordinates and of the
`(k+1)`-st.  Here `ψ k : B × (Fin k → ℝ) → ℝ → ℝ` also depends on a base point, and
`MeshTower.frameMap ψ` is the triangular map of each flattened stage.

`MeshFamily.pushFib` pushes a closed 1-mesh family along fibrewise increasing maps `φ b`, jointly
continuous on the total space.  Over a compact Hausdorff base, the induced map of total spaces is a
homeomorphism (`MeshFamily.pushHomeo`), stratum-preserving, and the pushed family is again a closed
1-mesh bundle.  `MeshTower.push` pushes a closed tower stage by stage: it pushes the tower above the
first family over the identity, then moves it along the homeomorphism of the first total spaces
with `MeshTower.comap`.

## Main declarations

* `MeshFamily.pushFib`, **`MeshFamily.tot_pushMap`**, **`MeshFamily.isClosedBundle_pushFib`**.
* `MeshTower.IsFramed`, `MeshTower.push`, **`MeshTower.isClosedTower_push`**,
  **`MeshTower.mem_push_iff`**, **`MeshTower.rel_push`**: the stages of the pushed tower are the
  images of the stages under `frameMap`, and its strata are the images of the strata.
* `MeshTower.IsFlatFramed` and `MeshTower.isFramed_of_isFlatFramed`: the hypotheses in
  flattened coordinates.
* `NMesh.FramedHomeo Z W`: stagewise homeomorphisms of supports that descend along the projections
  and are increasing on the fibres; `FramedHomeo.symm`, and **`FramedHomeo.frameMap_ψ`**: a framed
  homeomorphism is the triangular map of its fibre maps.
* **`NMesh.exists_push`**: a closed `n`-mesh with support `Z` pushes forward along a framed
  homeomorphism `Z ≅ W` to a closed `n`-mesh with support `W` whose stage strata are the images of
  the stage strata.
* **`NMesh.coarsest_closedMesh_transport_framed`** (DD arXiv Lemma 5.29, closed meshes): framed
  homeomorphisms carrying the strata of `f` to those of `g` carry the coarsest refining closed mesh
  of `f` to that of `g`.

For closed meshes the target support needs no boundedness hypothesis: it is the homeomorphic image
of a compact support.  For open meshes it would (an increasing homeomorphism `(0, 1) ≅ ℝ` carries
a 1-mesh to no 1-mesh).
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace FCT.Mesh

universe u v

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} (F : MeshFamily σ)

/-! ### Closed families -/

section Closed

variable {F} (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
include hcl

lemma mem_supp_iff_of_closed {b : B} {y : ℝ} : y ∈ F.supp b ↔ F.lo b ≤ y ∧ y ≤ F.hi b := by
  refine ⟨fun h ↦ ⟨F.lo_le_of_mem h, F.le_hi_of_mem h⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · rcases h₁.lt_or_eq with h | h
    exacts [Or.inl h, Or.inr ⟨(hcl b).1, h.symm⟩]
  · rcases h₂.lt_or_eq with h | h
    exacts [Or.inl h, Or.inr ⟨(hcl b).2, h⟩]

lemma lo_mem_supp (b : B) : F.lo b ∈ F.supp b :=
  (mem_supp_iff_of_closed hcl).2 ⟨le_rfl, F.lo_le_hi b⟩

lemma hi_mem_supp (b : B) : F.hi b ∈ F.supp b :=
  (mem_supp_iff_of_closed hcl).2 ⟨F.lo_le_hi b, le_rfl⟩

/-- **Closed 1-mesh bundles over compact bases have compact total spaces.** -/
lemma compactSpace_total [CompactSpace B] (hF : F.IsBundle) : CompactSpace F.total := by
  obtain ⟨m, hm⟩ := isCompact_univ.bddBelow_image hF.continuous_lo.continuousOn
  obtain ⟨m', hm'⟩ := isCompact_univ.bddAbove_image hF.continuous_hi.continuousOn
  have heq : F.total = {p : B × ℝ | F.lo p.1 ≤ p.2} ∩ {p | p.2 ≤ F.hi p.1} := by
    ext p
    exact mem_supp_iff_of_closed hcl
  have hc : IsClosed F.total := by
    rw [heq]
    exact (isClosed_le (hF.continuous_lo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hF.continuous_hi.comp continuous_fst))
  have hsub : F.total ⊆ univ ×ˢ Icc m m' := fun p hp ↦
    ⟨trivial, (hm ⟨p.1, trivial, rfl⟩).trans (F.lo_le_of_mem hp),
      (F.le_hi_of_mem hp).trans (hm' ⟨p.1, trivial, rfl⟩)⟩
  exact isCompact_iff_compactSpace.1
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset hc hsub)

end Closed

/-! ### Pushing a closed family along fibrewise increasing maps -/

/-- Fibrewise maps that can push a family: increasing on each fibre and jointly continuous on the
total space. -/
structure FibPush (φ : B → ℝ → ℝ) : Prop where
  mono : ∀ b, StrictMonoOn (φ b) (F.supp b)
  cont : Continuous fun p : F.total ↦ φ p.1.1 p.1.2

variable {F} (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) {φ : B → ℝ → ℝ} (hφ : F.FibPush φ)
include hcl hφ

lemma push_mem_aux {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (φ b (F.lo b) < φ b y ∨ (F.loClosed (σ b) ∧ φ b y = φ b (F.lo b))) ∧
      (φ b y < φ b (F.hi b) ∨ (F.hiClosed (σ b) ∧ φ b y = φ b (F.hi b))) := by
  obtain ⟨h₁, h₂⟩ := hy
  constructor
  · rcases h₁ with h | ⟨hc, rfl⟩
    · exact Or.inl (hφ.mono b (lo_mem_supp hcl b) ⟨Or.inl h, h₂⟩ h)
    · exact Or.inr ⟨hc, rfl⟩
  · rcases h₂ with h | ⟨hc, rfl⟩
    · exact Or.inl (hφ.mono b ⟨h₁, Or.inl h⟩ (hi_mem_supp hcl b) h)
    · exact Or.inr ⟨hc, rfl⟩

omit hcl in
lemma continuousOn_push_aux {g : B → ℝ} {s : Set B} (hg : ContinuousOn g s)
    (hmem : ∀ b ∈ s, (b, g b) ∈ F.total) : ContinuousOn (fun b ↦ φ b (g b)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun b : s ↦ (⟨(b.1, g b.1), hmem b.1 b.2⟩ : F.total) :=
    (continuous_subtypeVal.prodMk hg.domRestrict).subtype_mk _
  exact hφ.cont.comp this

variable (F φ) in
/-- **The pushforward of a closed family** along fibrewise increasing maps `φ b`. -/
def pushFib : MeshFamily σ where
  lo b := φ b (F.lo b)
  hi b := φ b (F.hi b)
  loClosed := F.loClosed
  hiClosed := F.hiClosed
  ncut := F.ncut
  cut s i b := φ b (F.cut s i b)
  lo_le_hi b := (hφ.mono b).monotoneOn (lo_mem_supp hcl b) (hi_mem_supp hcl b) (F.lo_le_hi b)
  closed_of_eq b h :=
    F.closed_of_eq b ((hφ.mono b).injOn (lo_mem_supp hcl b) (hi_mem_supp hcl b) h)
  cut_lt b _ _ hij hj :=
    hφ.mono b (F.cut_mem b (hij.trans hj)) (F.cut_mem b hj) (F.cut_lt b hij hj)
  cut_mem b _ hi := push_mem_aux hcl hφ (F.cut_mem b hi)
  lo_cut b hc := ⟨(F.lo_cut b hc).1, by rw [(F.lo_cut b hc).2]⟩
  hi_cut b hc := ⟨(F.hi_cut b hc).1, by rw [(F.hi_cut b hc).2]⟩
  continuousOn_lo s := continuousOn_push_aux hφ (F.continuousOn_lo s)
    fun b _ ↦ lo_mem_supp hcl b
  continuousOn_hi s := continuousOn_push_aux hφ (F.continuousOn_hi s)
    fun b _ ↦ hi_mem_supp hcl b
  continuousOn_cut s i hi := continuousOn_push_aux hφ (F.continuousOn_cut s i hi) fun b hb ↦ by
    rw [mem_preimage, mem_singleton_iff] at hb
    subst hb
    exact F.cut_mem b hi

lemma mem_supp_pushFib {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    φ b y ∈ (F.pushFib hcl φ hφ).supp b :=
  push_mem_aux hcl hφ hy

lemma below_pushFib {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (F.pushFib hcl φ hφ).below b (φ b y) = F.below b y := by
  unfold below
  congr 1
  exact Finset.filter_congr fun i hi ↦
    (hφ.mono b).lt_iff_lt (F.cut_mem b (Finset.mem_range.1 hi)) hy

lemma mem_cutSet_pushFib {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    φ b y ∈ (F.pushFib hcl φ hφ).cutSet b ↔ y ∈ F.cutSet b := by
  rw [mem_cutSet, mem_cutSet]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  exact (hφ.mono b).injOn.eq_iff (F.cut_mem b hi) hy

lemma height_pushFib {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (F.pushFib hcl φ hφ).height b (φ b y) = F.height b y := by
  simp only [height, below_pushFib hcl hφ hy, mem_cutSet_pushFib hcl hφ hy]

/-- The map of total spaces. -/
def pushMap (p : F.total) : (F.pushFib hcl φ hφ).total :=
  ⟨(p.1.1, φ p.1.1 p.1.2), mem_supp_pushFib hcl hφ p.2⟩

/-- **The pushforward keeps strata.** -/
theorem tot_pushMap (p : F.total) : (F.pushFib hcl φ hφ).tot (F.pushMap hcl hφ p) = F.tot p :=
  Prod.ext rfl (height_pushFib hcl hφ p.2)

lemma continuous_pushMap : Continuous (F.pushMap hcl hφ) :=
  ((continuous_subtypeVal.fst).prodMk hφ.cont).subtype_mk _

lemma bijective_pushMap : Bijective (F.pushMap hcl hφ) := by
  constructor
  · intro p q h
    have h₁ : p.1.1 = q.1.1 := congrArg (fun r : (F.pushFib hcl φ hφ).total ↦ r.1.1) h
    have h₂ : φ p.1.1 p.1.2 = φ q.1.1 q.1.2 :=
      congrArg (fun r : (F.pushFib hcl φ hφ).total ↦ r.1.2) h
    rw [← h₁] at h₂
    have hq : q.1.2 ∈ F.supp p.1.1 := h₁ ▸ q.2
    exact Subtype.ext (Prod.ext h₁ ((hφ.mono _).injOn p.2 hq h₂))
  · rintro ⟨⟨b, y'⟩, hy'⟩
    have hcont : ContinuousOn (φ b) (Icc (F.lo b) (F.hi b)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun y : Icc (F.lo b) (F.hi b) ↦
          (⟨(b, y.1), (mem_supp_iff_of_closed hcl).2 y.2⟩ : F.total) :=
        (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
      exact hφ.cont.comp this
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (F.lo_le_hi b) hcont
      ⟨(F.pushFib hcl φ hφ).lo_le_of_mem hy', (F.pushFib hcl φ hφ).le_hi_of_mem hy'⟩
    exact ⟨⟨(b, y), (mem_supp_iff_of_closed hcl).2 hy⟩, rfl⟩

/-- **The homeomorphism of total spaces** over a compact Hausdorff base. -/
def pushHomeo [CompactSpace B] [T2Space B] (hF : F.IsBundle) :
    F.total ≃ₜ (F.pushFib hcl φ hφ).total :=
  haveI := compactSpace_total hcl hF
  (continuous_pushMap hcl hφ).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    (bijective_pushMap hcl hφ))

lemma pushHomeo_apply [CompactSpace B] [T2Space B] (hF : F.IsBundle) (p : F.total) :
    F.pushHomeo hcl hφ hF p = F.pushMap hcl hφ p := rfl

lemma tot_pushHomeo_symm [CompactSpace B] [T2Space B] (hF : F.IsBundle)
    (q : (F.pushFib hcl φ hφ).total) :
    F.tot ((F.pushHomeo hcl hφ hF).symm q) = (F.pushFib hcl φ hφ).tot q := by
  conv_rhs => rw [← (F.pushHomeo hcl hφ hF).apply_symm_apply q]
  rw [pushHomeo_apply, tot_pushMap]

lemma fst_pushHomeo_symm [CompactSpace B] [T2Space B] (hF : F.IsBundle)
    (q : (F.pushFib hcl φ hφ).total) : ((F.pushHomeo hcl hφ hF).symm q).1.1 = q.1.1 := by
  conv_rhs => rw [← (F.pushHomeo hcl hφ hF).apply_symm_apply q]
  rfl

/-- **Pushforwards of closed 1-mesh bundles** over compact Hausdorff bases are closed 1-mesh
bundles. -/
theorem isClosedBundle_pushFib [CompactSpace B] [T2Space B] (hF : F.IsBundle) :
    (F.pushFib hcl φ hφ).IsClosedBundle := by
  set e := F.pushHomeo hcl hφ hF
  have htot : (F.pushFib hcl φ hφ).tot = F.tot ∘ e.symm :=
    funext fun q ↦ (tot_pushHomeo_symm hcl hφ hF q).symm
  have hentr : Entr (F.pushFib hcl φ hφ).tot = Entr F.tot := by
    rw [htot]
    funext a c
    exact propext (entr_comp_homeomorph e.symm)
  refine ⟨⟨?_, ?_, ?_⟩, hcl⟩
  · exact hφ.cont.comp ((continuous_id.prodMk hF.continuous_lo).subtype_mk
      fun b ↦ lo_mem_supp hcl b)
  · exact hφ.cont.comp ((continuous_id.prodMk hF.continuous_hi).subtype_mk
      fun b ↦ hi_mem_supp hcl b)
  · intro r s hrs q hr hq
    have hq' : F.tot (e.symm q) = (F.pushFib hcl φ hφ).tot q := tot_pushHomeo_symm hcl hφ hF q
    have hr' : σ (e.symm q).1.1 = r := by rw [fst_pushHomeo_symm]; exact hr
    obtain ⟨w, ⟨hw₁, hw₂, hw₃⟩, hw⟩ := hF.constructible r s hrs (e.symm q) hr' (hq' ▸ hq)
    refine ⟨w, ⟨hw₁, ?_, hw₃⟩, fun w' hw'₁ hw'₂ ↦ hw w' hw'₁ ?_⟩
    · rw [hentr, ← hq']; exact hw₂
    · rw [hentr, ← hq'] at hw'₂; exact hw'₂

end MeshFamily

/-! ### Pushing towers -/

namespace MeshTower

section Frame

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The fibre maps of the tower above the first family `F`, in its coordinates. -/
def shiftψ (F : MeshFamily σ) (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) :
    ∀ k, F.total × (Fin k → ℝ) → ℝ → ℝ :=
  fun k x ↦ ψ (k + 1) (x.1.1.1, Fin.cons x.1.1.2 x.2)

/-- **The triangular map** of the flattened `k`-th stage: its `i`-th coordinate is `ψ i` of the
first `i` coordinates and of the `i`-th. -/
def frameMap (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) (k : ℕ) (x : B × (Fin k → ℝ)) :
    B × (Fin k → ℝ) :=
  (x.1, fun i ↦ ψ i (x.1, Fin.take i i.2.le x.2) (x.2 i))

lemma take_cons_succ {k m : ℕ} (h : m + 1 ≤ k + 1) (y : ℝ) (w : Fin k → ℝ) :
    Fin.take (m + 1) h (Fin.cons y w : Fin (k + 1) → ℝ) =
      Fin.cons y (Fin.take m (Nat.le_of_succ_le_succ h) w) := by
  ext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · rfl
  · rfl

lemma frameMap_cons (F : MeshFamily σ) (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) {k : ℕ}
    (q : F.total) (w : Fin k → ℝ) :
    frameMap ψ (k + 1) (q.1.1, Fin.cons q.1.2 w) =
      (q.1.1, Fin.cons (ψ 0 (q.1.1, Fin.elim0) q.1.2) (frameMap (shiftψ F ψ) k (q, w)).2) := by
  refine Prod.ext rfl (funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i)
  · change ψ 0 (q.1.1, Fin.take (α := fun _ ↦ ℝ) 0 _ _) q.1.2 = ψ 0 (q.1.1, Fin.elim0) q.1.2
    congr 2
    funext j
    exact j.elim0
  · change ψ (i + 1)
        (q.1.1, Fin.take (α := fun _ ↦ ℝ) (i + 1) _ (Fin.cons q.1.2 w : Fin (k + 1) → ℝ)) (w i) =
      ψ (i + 1) (q.1.1, Fin.cons q.1.2 (Fin.take (α := fun _ ↦ ℝ) i _ w)) (w i)
    rw [take_cons_succ]

end Frame

/-- **Framed fibre maps** for a tower: at every stage the fibre maps push the family
(`MeshFamily.FibPush`). -/
def IsFramed : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → (∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, _, _, ⟨F, T⟩, ψ =>
    F.FibPush (fun b ↦ ψ 0 (b, Fin.elim0)) ∧ IsFramed T (shiftψ F ψ)

/-- **The pushforward of a closed tower** along framed fibre maps, over a compact Hausdorff base:
push the first family, push the rest over the identity, and move it along the homeomorphism of
the first total spaces. -/
def push : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] → [T2Space B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → M.IsClosedTower →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → M.IsFramed ψ → MeshTower n σ
  | 0, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, hM, ψ, hψ =>
    haveI := MeshFamily.compactSpace_total hM.1.2 hM.1.1
    ⟨F.pushFib hM.1.2 _ hψ.1, comap (push T hM.2 (shiftψ F ψ) hψ.2)
      (F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm.continuous id
      fun q ↦ MeshFamily.tot_pushHomeo_symm hM.1.2 hψ.1 hM.1.1 q⟩

/-- **Pushforwards of closed towers are closed.** -/
theorem isClosedTower_push : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    [T2Space B] → {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsClosedTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsFramed ψ) → (push M hM ψ hψ).IsClosedTower
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, ⟨F, T⟩, hM, ψ, hψ => by
    have := MeshFamily.compactSpace_total hM.1.2 hM.1.1
    exact ⟨F.isClosedBundle_pushFib hM.1.2 hψ.1 hM.1.1,
      IsClosedTower.comap (isClosedTower_push T hM.2 _ hψ.2) _ _ _ _⟩

lemma pushHomeo_symm_pushMap {B : Type u} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {S : Type v} {σ : B → S} {F : MeshFamily σ} (hcl : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
    {φ : B → ℝ → ℝ} (hφ : F.FibPush φ) (hF : F.IsBundle) (q : F.total) :
    (F.pushHomeo hcl hφ hF).symm (F.pushMap hcl hφ q) = q := by
  rw [Homeomorph.symm_apply_eq]; rfl

/-- The pushforward contains the images of the stages. -/
theorem mem_push_of_mem : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    [T2Space B] → {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsClosedTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsFramed ψ) → (k : ℕ) →
    (x : B × (Fin k → ℝ)) → M.Mem k x → (push M hM ψ hψ).Mem k (frameMap ψ k x)
  | _, _, _, _, _, _, _, _, _, _, _, 0, _, _ => mem_zero _ _
  | 0, _, _, _, _, _, _, _, _, _, _, _ + 1, _, h => h.elim
  | _ + 1, B, _, _, _, _, _, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, hx => by
    have := MeshFamily.compactSpace_total hM.1.2 hM.1.1
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    set q : F.total := ⟨(b, y), h⟩
    rw [show ((b, Fin.cons y w) : B × (Fin (k + 1) → ℝ)) = (q.1.1, Fin.cons q.1.2 w) from rfl,
      frameMap_cons]
    refine ⟨(F.pushMap hM.1.2 hψ.1 q).2, ?_⟩
    rw [mem_comap]
    change (push T hM.2 _ hψ.2).Mem k
      ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushMap hM.1.2 hψ.1 q), _)
    rw [pushHomeo_symm_pushMap]
    exact mem_push_of_mem T hM.2 _ hψ.2 k (q, w) hT

/-- Every point of the pushforward is the image of a point of the stage. -/
theorem exists_of_mem_push : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    [T2Space B] → {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsClosedTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsFramed ψ) → (k : ℕ) →
    (x : B × (Fin k → ℝ)) → (push M hM ψ hψ).Mem k x → ∃ z, M.Mem k z ∧ frameMap ψ k z = x
  | _, _, _, _, _, _, _, M, _, _, _, 0, x, _ =>
    ⟨x, M.mem_zero _, Prod.ext rfl (funext fun i ↦ i.elim0)⟩
  | 0, _, _, _, _, _, _, _, _, _, _, _ + 1, _, h => h.elim
  | _ + 1, B, _, _, _, _, _, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, hx => by
    have := MeshFamily.compactSpace_total hM.1.2 hM.1.1
    obtain ⟨b, y', w', rfl⟩ := exists_cons x
    obtain ⟨h', hT⟩ := hx
    set e := F.pushHomeo hM.1.2 hψ.1 hM.1.1
    have hT' := (mem_comap _ _ _ _ _ k _).1 hT
    obtain ⟨⟨q, w⟩, hq, hfx⟩ := exists_of_mem_push T hM.2 _ hψ.2 k _ hT'
    have hq₁ : q = e.symm ⟨(b, y'), h'⟩ := congrArg Prod.fst hfx
    have heq : F.pushMap hM.1.2 hψ.1 q = ⟨(b, y'), h'⟩ := by
      rw [hq₁]; exact e.apply_symm_apply _
    refine ⟨(q.1.1, Fin.cons q.1.2 w), (mem_cons F T k _ _ w).2 ⟨q.2, hq⟩, ?_⟩
    rw [frameMap_cons]
    have hb : q.1.1 = b := congrArg (fun r : (F.pushFib hM.1.2 _ hψ.1).total ↦ r.1.1) heq
    have hy : ψ 0 (q.1.1, Fin.elim0) q.1.2 = y' :=
      congrArg (fun r : (F.pushFib hM.1.2 _ hψ.1).total ↦ r.1.2) heq
    have hw : (frameMap (shiftψ F ψ) k (q, w)).2 = w' := congrArg Prod.snd hfx
    rw [hy, hw, hb]

/-- **The strata of the pushforward are the images of the strata.** -/
theorem rel_push : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → [CompactSpace B] →
    [T2Space B] → {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (hM : M.IsClosedTower) →
    (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) → (hψ : M.IsFramed ψ) → (k : ℕ) →
    (x z : B × (Fin k → ℝ)) → M.Mem k x → M.Mem k z →
    ((push M hM ψ hψ).Rel k (frameMap ψ k x) (frameMap ψ k z) ↔ M.Rel k x z)
  | _, _, _, _, _, _, _, M, hM, ψ, hψ, 0, x, z, _, _ => by
    rw [rel_zero, rel_zero]; rfl
  | 0, _, _, _, _, _, _, _, _, _, _, _ + 1, _, _, h, _ => h.elim
  | _ + 1, B, _, _, _, _, σ, ⟨F, T⟩, hM, ψ, hψ, k + 1, x, z, hx, hz => by
    have := MeshFamily.compactSpace_total hM.1.2 hM.1.1
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    obtain ⟨h, hT⟩ := (mem_cons F T k b y w).1 hx
    obtain ⟨h', hT'⟩ := (mem_cons F T k b' y' w').1 hz
    set q : F.total := ⟨(b, y), h⟩
    set q' : F.total := ⟨(b', y'), h'⟩
    have hk : ∀ a a' : (F.pushFib hM.1.2 _ hψ.1).total,
        F.tot ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm a) =
          F.tot ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm a') →
        (F.pushFib hM.1.2 _ hψ.1).tot a = (F.pushFib hM.1.2 _ hψ.1).tot a' := by
      intro a a' ha
      rwa [MeshFamily.tot_pushHomeo_symm, MeshFamily.tot_pushHomeo_symm] at ha
    rw [show ((b, Fin.cons y w) : B × (Fin (k + 1) → ℝ)) = (q.1.1, Fin.cons q.1.2 w) from rfl,
      show ((b', Fin.cons y' w') : B × (Fin (k + 1) → ℝ)) = (q'.1.1, Fin.cons q'.1.2 w') from rfl,
      frameMap_cons, frameMap_cons, rel_cons F T k]
    have key := rel_push T hM.2 _ hψ.2 k (q, w) (q', w') hT hT'
    constructor
    · rintro ⟨_, _, hr⟩
      refine ⟨q.2, q'.2, key.1 ?_⟩
      have := (rel_comap _ _ _ _ _ hk k _ _).1 hr
      change (push T hM.2 _ hψ.2).Rel k
        ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushMap hM.1.2 hψ.1 q), _)
        ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushMap hM.1.2 hψ.1 q'), _) at this
      rwa [pushHomeo_symm_pushMap, pushHomeo_symm_pushMap] at this
    · rintro ⟨_, _, hr⟩
      refine ⟨(F.pushMap hM.1.2 hψ.1 q).2, (F.pushMap hM.1.2 hψ.1 q').2, ?_⟩
      refine (rel_comap _ _ _ _ _ hk k _ _).2 ?_
      change (push T hM.2 _ hψ.2).Rel k
        ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushMap hM.1.2 hψ.1 q), _)
        ((F.pushHomeo hM.1.2 hψ.1 hM.1.1).symm (F.pushMap hM.1.2 hψ.1 q'), _)
      rw [pushHomeo_symm_pushMap, pushHomeo_symm_pushMap]
      exact key.2 hr

end MeshTower

/-! ### Framed fibre maps in flattened coordinates -/

namespace MeshTower

lemma init_cons_eq {k : ℕ} (y : ℝ) (w : Fin (k + 1) → ℝ) :
    Fin.init (Fin.cons y w : Fin (k + 2) → ℝ) = Fin.cons y (Fin.init w) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl

/-- **Framed fibre maps in flattened coordinates**: at every stage the fibre maps are increasing
on the fibres and continuous on the stage. -/
def IsFlatFramed {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (M : MeshTower n σ) (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ k, (∀ b u a a', M.Mem (k + 1) (b, Fin.snoc u a) → M.Mem (k + 1) (b, Fin.snoc u a') →
      a < a' → ψ k (b, u) a < ψ k (b, u) a') ∧
    Continuous fun x : {x : B × (Fin (k + 1) → ℝ) // M.Mem (k + 1) x} ↦
      ψ k (x.1.1, Fin.init x.1.2) (x.1.2 (Fin.last k))

theorem isFramed_of_isFlatFramed : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (M : MeshTower n σ) → (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) →
    M.IsFlatFramed ψ → M.IsFramed ψ
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, B, _, _, _, ⟨F, T⟩, ψ, h => by
    refine ⟨⟨fun b y hy y' hy' hyy' ↦ ?_, ?_⟩, isFramed_of_isFlatFramed T _ fun k ↦ ⟨?_, ?_⟩⟩
    · exact (h 0).1 b Fin.elim0 y y' ⟨hy, mem_zero _ _⟩ ⟨hy', mem_zero _ _⟩ hyy'
    · have hι : Continuous fun p : F.total ↦
          (⟨(p.1.1, fun _ : Fin 1 ↦ p.1.2), ⟨p.2, mem_zero _ _⟩⟩ :
            {x : B × (Fin 1 → ℝ) // Mem (n := _ + 1) (σ := _) ⟨F, T⟩ 1 x}) :=
        ((continuous_subtypeVal.fst).prodMk
          (continuous_pi fun _ ↦ continuous_subtypeVal.snd)).subtype_mk _
      refine ((h 0).2.comp hι).congr fun p ↦ ?_
      change ψ 0 (p.1.1, Fin.init (α := fun _ ↦ ℝ) _) p.1.2 = ψ 0 (p.1.1, Fin.elim0) p.1.2
      congr 2
      funext i
      exact i.elim0
    · intro q u a a' ha ha' hlt
      refine (h (k + 1)).1 q.1.1 (Fin.cons q.1.2 u) a a' ?_ ?_ hlt
      · rw [← Fin.cons_snoc_eq_snoc_cons]; exact (mem_cons F T (k + 1) _ _ _).2 ⟨q.2, ha⟩
      · rw [← Fin.cons_snoc_eq_snoc_cons]; exact (mem_cons F T (k + 1) _ _ _).2 ⟨q.2, ha'⟩
    · have c₁ : Continuous fun x : {x : F.total × (Fin (k + 1) → ℝ) // T.Mem (k + 1) x} ↦
          x.1.1.1 := continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
      have hι : Continuous fun x : {x : F.total × (Fin (k + 1) → ℝ) // T.Mem (k + 1) x} ↦
          (⟨(x.1.1.1.1, Fin.cons x.1.1.1.2 x.1.2), (mem_cons F T (k + 1) _ _ _).2 ⟨x.1.1.2, x.2⟩⟩ :
            {x : B × (Fin (k + 2) → ℝ) // Mem (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 2) x}) :=
        (c₁.fst.prodMk (Continuous.finCons c₁.snd
          (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
      refine ((h (k + 1)).2.comp hι).congr fun x ↦ ?_
      show ψ (k + 1) (x.1.1.1.1, Fin.init (α := fun _ ↦ ℝ)
          (Fin.cons x.1.1.1.2 x.1.2 : Fin (k + 2) → ℝ))
          ((Fin.cons x.1.1.1.2 x.1.2 : Fin (k + 2) → ℝ) (Fin.last (k + 1))) =
        ψ (k + 1) (x.1.1.1.1, Fin.cons x.1.1.1.2 (Fin.init (α := fun _ ↦ ℝ) x.1.2))
          (x.1.2 (Fin.last k))
      rw [init_cons_eq, Fin.cons_last]

lemma frameMap_snoc {B : Type u} (ψ : ∀ k, B × (Fin k → ℝ) → ℝ → ℝ) {k : ℕ} (b : B)
    (v : Fin (k + 1) → ℝ) :
    (frameMap ψ (k + 1) (b, v)).2 =
      Fin.snoc (frameMap ψ k (b, Fin.init v)).2 (ψ k (b, Fin.init v) (v (Fin.last k))) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

end MeshTower

/-! ### Framed homeomorphisms of supports -/

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **A framed homeomorphism** of stagewise supports `Z k, W k ⊆ ℝᵏ`: stagewise homeomorphisms
that descend along the projections `ℝ^(k+1) → ℝᵏ` and are increasing on the fibres of the
projections (the framed maps of 1-dimensional spaces are the increasing ones). -/
structure FramedHomeo (Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) where
  /-- The stagewise homeomorphisms. -/
  e : ∀ k, Z k ≃ₜ W k
  framed : ∀ (k : ℕ) (hk : k < n) (z : Z ⟨k + 1, by omega⟩)
    (hz : Fin.init z.1 ∈ Z ⟨k, by omega⟩),
    Fin.init (e ⟨k + 1, by omega⟩ z).1 = (e ⟨k, by omega⟩ ⟨Fin.init z.1, hz⟩).1
  mono : ∀ (k : ℕ) (hk : k < n) (z z' : Z ⟨k + 1, by omega⟩), Fin.init z.1 = Fin.init z'.1 →
    z.1 (Fin.last k) < z'.1 (Fin.last k) →
    (e ⟨k + 1, by omega⟩ z).1 (Fin.last k) < (e ⟨k + 1, by omega⟩ z').1 (Fin.last k)

namespace FramedHomeo

/-- The identity is a framed homeomorphism. -/
def refl (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : FramedHomeo Z Z where
  e _ := Homeomorph.refl _
  framed _ _ _ _ := rfl
  mono _ _ _ _ _ h := h

variable {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} (E : FramedHomeo Z W)

open Classical in
/-- The fibre maps of a framed homeomorphism: the last coordinate of the image. -/
def ψ (k : ℕ) (x : PUnit.{1} × (Fin k → ℝ)) (a : ℝ) : ℝ :=
  if hk : k < n then
    if hz : Fin.snoc x.2 a ∈ Z ⟨k + 1, by omega⟩ then (E.e ⟨k + 1, by omega⟩ ⟨_, hz⟩).1 (Fin.last k)
    else a
  else a

lemma ψ_apply {k : ℕ} (hk : k < n) (w : Fin (k + 1) → ℝ) (hw : w ∈ Z ⟨k + 1, by omega⟩) :
    E.ψ k ((), Fin.init w) (w (Fin.last k)) = (E.e ⟨k + 1, by omega⟩ ⟨w, hw⟩).1 (Fin.last k) := by
  have h' : Fin.snoc (Fin.init w) (w (Fin.last k)) ∈ Z ⟨k + 1, by omega⟩ := by
    rw [Fin.snoc_init_self]; exact hw
  simp only [ψ, hk, h', ↓reduceDIte]
  exact congrArg (fun z ↦ (E.e ⟨k + 1, by omega⟩ z).1 (Fin.last k))
    (Subtype.ext (Fin.snoc_init_self w) : (⟨_, h'⟩ : Z ⟨k + 1, by omega⟩) = ⟨w, hw⟩)

/-- Projection closed stagewise supports. -/
def ProjClosed (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) : Prop :=
  ∀ (k : ℕ) (hk : k < n) (v : Fin (k + 1) → ℝ), v ∈ Z ⟨k + 1, by omega⟩ →
    Fin.init v ∈ Z ⟨k, by omega⟩

variable {E}

/-- **Framed homeomorphisms are triangular**: on projection closed supports, the framed
homeomorphism is the triangular map of its fibre maps. -/
theorem frameMap_ψ (hZ : ProjClosed Z) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : Fin k → ℝ) (hv : v ∈ Z ⟨k, by omega⟩),
      frameMap E.ψ k ((), v) = ((), (E.e ⟨k, by omega⟩ ⟨v, hv⟩).1)
  | 0, _, v, _ => Prod.ext rfl (funext fun i ↦ i.elim0)
  | k + 1, hk, v, hv => by
    have hi : Fin.init v ∈ Z ⟨k, by omega⟩ := hZ k (by omega) v hv
    refine Prod.ext rfl ?_
    rw [frameMap_snoc, frameMap_ψ hZ k (by omega) _ hi, E.ψ_apply (by omega) v hv,
      ← E.framed k (by omega) ⟨v, hv⟩ hi]
    exact Fin.snoc_init_self _

/-- **The inverse of a framed homeomorphism** of projection closed supports is framed. -/
def symm (hZ : ProjClosed Z) (E : FramedHomeo Z W) : FramedHomeo W Z where
  e k := (E.e k).symm
  framed k hk w hw := by
    set z := (E.e ⟨k + 1, by omega⟩).symm w
    have hz : Fin.init z.1 ∈ Z ⟨k, by omega⟩ := hZ k hk z.1 z.2
    have h := E.framed k hk z hz
    simp only [z, Homeomorph.apply_symm_apply] at h
    have : (E.e ⟨k, by omega⟩).symm ⟨Fin.init w.1, hw⟩ = ⟨Fin.init z.1, hz⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext h
    rw [this]
  mono k hk w w' hww' hlt := by
    set z := (E.e ⟨k + 1, by omega⟩).symm w
    set z' := (E.e ⟨k + 1, by omega⟩).symm w'
    have hz : Fin.init z.1 ∈ Z ⟨k, by omega⟩ := hZ k hk z.1 z.2
    have hz' : Fin.init z'.1 ∈ Z ⟨k, by omega⟩ := hZ k hk z'.1 z'.2
    have h := E.framed k hk z hz
    have h' := E.framed k hk z' hz'
    simp only [z, z', Homeomorph.apply_symm_apply] at h h'
    have hinit : Fin.init z.1 = Fin.init z'.1 := by
      have : (⟨Fin.init z.1, hz⟩ : Z ⟨k, by omega⟩) = ⟨Fin.init z'.1, hz'⟩ :=
        (E.e ⟨k, by omega⟩).injective (Subtype.ext (h.symm.trans (hww'.trans h')))
      exact congrArg Subtype.val this
    rcases lt_trichotomy (z.1 (Fin.last k)) (z'.1 (Fin.last k)) with hc | hc | hc
    · exact hc
    · have : z = z' := Subtype.ext (by
        rw [← Fin.snoc_init_self z.1, ← Fin.snoc_init_self z'.1, hinit, hc])
      have : w = w' := by
        rw [← (E.e ⟨k + 1, by omega⟩).apply_symm_apply w,
          ← (E.e ⟨k + 1, by omega⟩).apply_symm_apply w']
        exact congrArg _ this
      exact absurd hlt (by rw [this]; exact lt_irrefl _)
    · have := E.mono k hk z' z hinit.symm hc
      simp only [z, z', Homeomorph.apply_symm_apply] at this
      exact absurd hlt (not_lt.2 this.le)

end FramedHomeo

end NMesh

/-! ### Transport of closed `n`-meshes -/

namespace NMesh

open MeshTower

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- The stages of a closed mesh are projection closed. -/
lemma projClosed_of_mem {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    FramedHomeo.ProjClosed Z := by
  intro k hk v hv
  rw [← hMZ]
  refine (M.mem_iff_exists_snoc hk _ _).2 ⟨v (Fin.last k), ?_⟩
  rw [Fin.snoc_init_self]
  exact (hMZ ⟨k + 1, by omega⟩ v).2 hv

lemma isFlatFramed_ψ {M : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) : M.IsFlatFramed E.ψ := by
  intro k
  by_cases hk : k < n
  · have hm : ∀ x : PUnit.{1} × (Fin (k + 1) → ℝ), M.Mem (k + 1) x ↔ x.2 ∈ Z ⟨k + 1, by omega⟩ :=
      fun x ↦ hMZ ⟨k + 1, by omega⟩ x.2
    refine ⟨fun b u a a' ha ha' hlt ↦ ?_, ?_⟩
    · have hz := (hm _).1 ha
      have hz' := (hm _).1 ha'
      have e₁ := E.ψ_apply hk _ hz
      have e₂ := E.ψ_apply hk _ hz'
      simp only [Fin.init_snoc, Fin.snoc_last] at e₁ e₂
      change E.ψ k ((), u) a < E.ψ k ((), u) a'
      rw [e₁, e₂]
      exact E.mono k hk ⟨_, hz⟩ ⟨_, hz'⟩ (by simp only [Fin.init_snoc])
        (by simp only [Fin.snoc_last]; exact hlt)
    · have hc : Continuous fun x : {x : PUnit.{1} × (Fin (k + 1) → ℝ) // M.Mem (k + 1) x} ↦
          (E.e ⟨k + 1, by omega⟩ ⟨x.1.2, (hm _).1 x.2⟩).1 (Fin.last k) :=
        (continuous_apply _).comp (continuous_subtypeVal.comp ((E.e _).continuous.comp
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)))
      refine hc.congr fun x ↦ ?_
      exact (E.ψ_apply hk x.1.2 ((hm _).1 x.2)).symm
  · have : IsEmpty {x : PUnit.{1} × (Fin (k + 1) → ℝ) // M.Mem (k + 1) x} :=
      ⟨fun x ↦ hk (Nat.lt_of_succ_le x.2.le)⟩
    refine ⟨fun b u a a' ha _ _ ↦ absurd (Nat.lt_of_succ_le ha.le) hk, ?_⟩
    exact continuous_of_discreteTopology

/-- **Pushforward of closed `n`-meshes along framed homeomorphisms** (the transport of meshes in
the proof of DD arXiv Lemma 5.29, for closed meshes): a closed `n`-mesh with stagewise support `Z`
pushes forward along a framed homeomorphism `Z ≅ W` to a closed `n`-mesh with support `W`, whose
strata in every stage are the images of the strata. -/
theorem exists_push {M : NMesh n} (hM : M.IsClosedTower)
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (E : FramedHomeo Z W) :
    ∃ N : NMesh n, N.IsClosedTower ∧
      (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) ∧
      ∀ k : Fin (n + 1),
        N.stageSetoid k (W k) = Setoid.congrEquiv (E.e k).toEquiv (M.stageSetoid k (Z k)) := by
  have hZ := projClosed_of_mem hMZ
  have hψ := isFramed_of_isFlatFramed M E.ψ (isFlatFramed_ψ hMZ E)
  have hfr : ∀ (k : Fin (n + 1)) (v : Z k), frameMap E.ψ k ((), v.1) = ((), (E.e k v).1) :=
    fun k v ↦ FramedHomeo.frameMap_ψ hZ k (Nat.lt_succ_iff.1 k.2) v.1 v.2
  set N := push M hM E.ψ hψ
  have hNW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k := by
    intro k w
    constructor
    · intro h
      obtain ⟨⟨_, v⟩, hv, he⟩ := exists_of_mem_push M hM E.ψ hψ k _ h
      have hv' := (hMZ k v).1 hv
      rw [hfr k ⟨v, hv'⟩] at he
      obtain rfl : (E.e k ⟨v, hv'⟩).1 = w := congrArg Prod.snd he
      exact (E.e k ⟨v, hv'⟩).2
    · intro hw
      set v := (E.e k).symm ⟨w, hw⟩
      have := mem_push_of_mem M hM E.ψ hψ k ((), v.1) ((hMZ k v.1).2 v.2)
      rwa [hfr k v, Homeomorph.apply_symm_apply] at this
  refine ⟨N, isClosedTower_push M hM E.ψ hψ, hNW, fun k ↦ Setoid.ext fun a c ↦ ?_⟩
  change NMesh.stageSetoid N k (W k) a c ↔
    M.stageSetoid k (Z k) ((E.e k).symm a) ((E.e k).symm c)
  rw [stageSetoid_iff (fun v hv ↦ (hNW k v).2 hv), stageSetoid_iff (fun v hv ↦ (hMZ k v).2 hv)]
  have ha := hfr k ((E.e k).symm a)
  have hc := hfr k ((E.e k).symm c)
  rw [Homeomorph.apply_symm_apply] at ha hc
  rw [← ha, ← hc]
  exact rel_push M hM E.ψ hψ k _ _ ((hMZ k _).2 ((E.e k).symm a).2)
    ((hMZ k _).2 ((E.e k).symm c).2)

lemma congrEquiv_ker_of_iff {X Y I I' : Type*} {f : X → I} {g : Y → I'} (e : X ≃ Y)
    (hfg : ∀ z z', f z = f z' ↔ g (e z) = g (e z')) :
    Setoid.congrEquiv e (Setoid.ker f) = Setoid.ker g := by
  ext w w'
  change f (e.symm w) = f (e.symm w') ↔ g w = g w'
  rw [hfg]
  simp

/-- **Framed homeomorphisms carry refining closed meshes to refining closed meshes.** -/
theorem image_refiningClosedMeshes {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) '' refiningClosedMeshes Z f =
      refiningClosedMeshes W g := by
  have hgf : ∀ w w', g w = g w' ↔ f ((E.e _).symm w) = f ((E.e _).symm w') := fun w w' ↦ by
    rw [hfg]; simp
  ext s
  constructor
  · rintro ⟨r, ⟨M, hM, hMZ, hr, hrf⟩, rfl⟩
    obtain ⟨N, hN, hNW, hNs⟩ := exists_push hM hMZ E
    refine ⟨N, hN, hNW, fun k ↦ ?_, ?_⟩
    · change Setoid.congrEquiv _ (r k) = _
      rw [hr, hNs]
    · change Setoid.congrEquiv _ (r (Fin.last n)) ≤ _
      rw [← congrEquiv_ker_of_iff (E.e _).toEquiv hfg]
      exact (Setoid.congrEquiv _).monotone hrf
  · rintro ⟨N, hN, hNW, hs, hsg⟩
    obtain ⟨M, hM, hMZ, hMs⟩ := exists_push hN hNW (E.symm hZ)
    refine ⟨fun k ↦ M.stageSetoid k (Z k), ⟨M, hM, hMZ, fun _ ↦ rfl, ?_⟩, ?_⟩
    · change M.stageSetoid _ (Z (Fin.last n)) ≤ _
      rw [hMs, ← congrEquiv_ker_of_iff ((E.symm hZ).e _).toEquiv hgf]
      exact (Setoid.congrEquiv _).monotone (hs _ ▸ hsg)
    · funext k
      change Setoid.congrEquiv _ (M.stageSetoid k (Z k)) = s k
      rw [hMs, hs]
      ext a c
      change (N.stageSetoid k (W k)) ((E.e k) ((E.e k).symm a)) ((E.e k) ((E.e k).symm c)) ↔ _
      simp

/-- **Framed homeomorphisms preserve coarsest refining closed meshes** (DD arXiv Lemma 5.29,
closed meshes): a framed homeomorphism of stagewise supports carrying the strata of `f` to the
strata of `g` carries the coarsest refining closed mesh of `f` to that of `g`. -/
theorem coarsest_closedMesh_transport_framed {I I' : Type*} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I'} (E : FramedHomeo Z W)
    (hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) {m : ∀ k, Setoid (Z k)}
    {m' : ∀ k, Setoid (W k)} (hm : IsCoarsest (refiningClosedMeshes Z f) m)
    (hm' : IsCoarsest (refiningClosedMeshes W g) m') :
    piSetoidCongr (fun k ↦ (E.e k).toEquiv) m = m' := by
  obtain ⟨M, -, hMZ, -⟩ := hm.mem
  exact coarsest_closedMesh_transport _ (image_refiningClosedMeshes E (projClosed_of_mem hMZ) hfg)
    hm hm'

end NMesh

end FCT.Mesh
