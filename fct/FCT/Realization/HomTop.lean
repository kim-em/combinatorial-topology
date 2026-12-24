module

public import FCT.Realization.HomSpace
public import FCT.Coarsening.StratTruss

/-!
# Hom spaces of meshes through their top components

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Notn 4.62.

DD topologize the hom set of two `n`-meshes as a subspace of the product
`Map(M₁, N₁) × ⋯ × Map(Mₙ, Nₙ)` of the spaces of maps of all stages (`MeshTower.HomSp`, a subspace
of `MeshTower.MapData`). Since the projections of a mesh are surjective, a map of meshes is
determined by its top component. Here we show that the topology is determined by it as well: out
of a bundle tower, the top component is a topological embedding of the hom space into
`Map(Mₙ, Nₙ)`. So the hom space can equivalently be taken as a subspace of the space of maps of the
top total spaces alone.

* `MeshFamily.midSec`, **`MeshFamily.continuous_midSec`**: the midpoint of the fibre is a section
  of a family of 1-meshes, continuous when the framing bounds are (a 1-mesh bundle).
* `MeshTower.MapData.top`: the top component of a tuple of maps of stages, given a map of bases;
  **`MeshTower.Hom.data_top`**: on the data of a map of mesh towers it is the top map.
* `MeshTower.HomSpAll`: the maps of mesh towers over all base maps, as a subspace of
  `C(B, B') × MapData T T'`; **`MeshTower.isEmbedding_top_homSpAll`**: out of a bundle tower, the
  top component is an embedding of it.
* **`MeshTower.isEmbedding_top_homSp`**: the same for the hom space over a fixed base map;
  `MeshTower.TopHomSp`, the top components of the maps of mesh towers, and
  **`MeshTower.homSpTopHomeo`**, **`NMesh.homSpTopHomeo`**: the hom space of DD Notn 4.62 is
  homeomorphic, through the top component, to this subspace of `C(Mₙ, Nₙ)`.

The lower components are recovered continuously from the top one by composing with the midpoint
sections and the projections: `g_{k-1} = p' ∘ g_k ∘ s`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace FCT.Mesh

universe u v

/-! ### Continuous sections of 1-mesh bundles -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

lemma mid_mem_supp (b : B) : (F.lo b + F.hi b) / 2 ∈ F.supp b := by
  rcases (F.lo_le_hi b).lt_or_eq with h | h
  · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · obtain ⟨h₁, h₂⟩ := F.closed_of_eq b h
    exact ⟨Or.inr ⟨h₁, by rw [h]; ring⟩, Or.inr ⟨h₂, by rw [h]; ring⟩⟩

/-- The **midpoint section** of a family of 1-meshes: the midpoint of the framing interval lies in
every fibre. -/
def midSec (b : B) : F.total := ⟨(b, (F.lo b + F.hi b) / 2), F.mid_mem_supp b⟩

@[simp] lemma midSec_fst (b : B) : (F.midSec b).1.1 = b := rfl

/-- The midpoint section of a 1-mesh bundle is continuous. -/
theorem continuous_midSec (hF : F.IsBundle) : Continuous F.midSec :=
  (continuous_id.prodMk ((hF.continuous_lo.add hF.continuous_hi).div_const 2)).subtype_mk _

/-- The midpoint section as a continuous map. -/
def midSecC (hF : F.IsBundle) : C(B, F.total) := ⟨F.midSec, F.continuous_midSec hF⟩

/-- The projection of the total space, as a continuous map. -/
def projC : C(F.total, B) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtypeVal⟩

end MeshFamily

/-! ### Top components -/

namespace MeshTower

/-- The **top component** of a tuple of maps of stages, given a map of the bases (for `n = 0` the
top total space is the base). -/
def MapData.top : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    (T : MeshTower n σ) → (T' : MeshTower n σ') → C(B, B') → MapData T T' → C(T.TopSp, T'.TopSp)
  | 0, _, _, _, _, _, _, _, _, _, _, f₀, _ => f₀
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, _, e => MapData.top T T' e.1 e.2

/-- A stratified map as a continuous map. -/
def _root_.FCT.Mesh.StratMap.cmap {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
    {Y : Type u} [TopologicalSpace Y] {J : Type v} {τ' : Y → J} (f : StratMap τ τ') : C(X, Y) :=
  ⟨f.toFun, f.continuous⟩

/-- **On the data of a map of mesh towers, the top component is the top map.** -/
theorem Hom.data_top : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → (h : T.Hom T' f) →
    ∀ p, MapData.top T T' f.cmap h.data p = h.topMap.toFun p
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, h⟩, p => Hom.data_top h p

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- The **maps of mesh towers over all base maps**: base maps together with the data of a map of
mesh towers over them, as a subspace of `C(B, B') × MapData T T'`. -/
def HomSpAll (T : MeshTower n σ) (T' : MeshTower n σ') : Set (C(B, B') × MapData T T') :=
  {x | ∃ (f : StratMap σ σ') (h : T.Hom T' f), f.cmap = x.1 ∧ h.data = x.2}

end MeshTower

namespace MeshTower

/-- **Out of a bundle tower, the top component is an embedding of the maps over all base maps.**
The lower components are recovered continuously from the top one, through the midpoint sections
of the source and the projections of the target. -/
theorem isEmbedding_top_homSpAll : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → (T : MeshTower n σ) → (T' : MeshTower n σ') → T.IsBundleTower →
    IsEmbedding fun x : HomSpAll T T' ↦ MapData.top T T' x.1.1 x.1.2
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨IsInducing.of_comp (g := fun y ↦ ((y, PUnit.unit) : C(_, _) × PUnit)) ?_
      (by fun_prop) ?_, fun x y hxy ↦ Subtype.ext (Prod.ext hxy rfl)⟩
    · exact continuous_fst.comp continuous_subtypeVal
    · exact IsInducing.subtypeVal
  | _ + 1, B, _, _, σ, B', _, _, σ', T, T', hT => by
    let Φ : C(T.1.total, T'.1.total) → C(B, B') :=
      fun c ↦ (T'.1.projC.comp c).comp (T.1.midSecC hT.1)
    have hΦ : Continuous Φ :=
      (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)
    have key : ∀ x : HomSpAll T T', x.1.1 = Φ x.1.2.1 ∧ x.1.2 ∈ HomSpAll T.2 T'.2 := by
      intro x
      obtain ⟨f, ⟨c, k⟩, hf, hd⟩ := x.2
      rw [← hf, ← hd]
      refine ⟨ContinuousMap.ext fun b ↦ ?_, c.toStratMap, k, rfl, rfl⟩
      change f.toFun b = (c.toFun (T.1.midSec b)).1.1
      rw [c.fst]; rfl
    let q : HomSpAll T T' → HomSpAll T.2 T'.2 := fun x ↦ ⟨x.1.2, (key x).2⟩
    have hq : Continuous q := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
    let G : C(T.1.total, T'.1.total) × MapData T.2 T'.2 → C(B, B') × MapData T T' :=
      fun y ↦ (Φ y.1, y)
    have hG : Continuous (G ∘ (Subtype.val : HomSpAll T.2 T'.2 → _)) :=
      ((hΦ.comp continuous_fst).prodMk continuous_id).comp continuous_subtypeVal
    have hGq : ∀ x, G (q x).1 = x.1 := fun x ↦ Prod.ext (key x).1.symm rfl
    have hqe : IsEmbedding q := by
      refine ⟨IsInducing.of_comp hq hG ?_, fun x y hxy ↦ Subtype.ext ?_⟩
      · have : (G ∘ Subtype.val) ∘ q = Subtype.val := funext hGq
        rw [this]
        exact IsInducing.subtypeVal
      · rw [← hGq x, ← hGq y, hxy]
    exact (isEmbedding_top_homSpAll T.2 T'.2 hT.2).comp hqe

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **Out of a bundle tower, the top component is an embedding of the hom space** over a fixed
base map (DD Notn 4.62): the product topology over all stages is induced by the top stage. -/
theorem isEmbedding_top_homSp (T : MeshTower n σ) (T' : MeshTower n σ') (hT : T.IsBundleTower)
    (f : StratMap σ σ') : IsEmbedding fun e : HomSp T T' f ↦ MapData.top T T' f.cmap e.1 := by
  let ι : HomSp T T' f → HomSpAll T T' := fun e ↦
    ⟨(f.cmap, e.1), by obtain ⟨h, hh⟩ := e.2; exact ⟨f, h, rfl, hh⟩⟩
  have hι : Continuous ι := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have hιe : IsEmbedding ι :=
    ⟨IsInducing.of_comp hι (continuous_snd.comp continuous_subtypeVal) IsInducing.subtypeVal,
      fun x y hxy ↦ Subtype.ext (congrArg (fun z : HomSpAll T T' ↦ z.1.2) hxy)⟩
  exact (isEmbedding_top_homSpAll T T' hT).comp hιe

/-- The **top components of the maps of mesh towers** over a base map, as a subspace of the space
of maps of the top total spaces. -/
def TopHomSp (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    Set C(T.TopSp, T'.TopSp) :=
  {g | ∃ h : T.Hom T' f, ∀ p, h.topMap.toFun p = g p}

lemma range_top_homSp (T : MeshTower n σ) (T' : MeshTower n σ') (f : StratMap σ σ') :
    range (fun e : HomSp T T' f ↦ MapData.top T T' f.cmap e.1) = TopHomSp T T' f := by
  ext g
  constructor
  · rintro ⟨⟨_, h, rfl⟩, rfl⟩
    exact ⟨h, fun p ↦ (Hom.data_top h p).symm⟩
  · rintro ⟨h, hg⟩
    exact ⟨⟨h.data, h, rfl⟩, ContinuousMap.ext fun p ↦ (Hom.data_top h p).trans (hg p)⟩

/-- **The hom space is homeomorphic to the space of top components** (DD Notn 4.62): out of a
bundle tower, taking the top component is a homeomorphism from the hom space, a subspace of the
product of the spaces of maps of all stages, onto its image in the space of maps of the top total
spaces. -/
def homSpTopHomeo (T : MeshTower n σ) (T' : MeshTower n σ') (hT : T.IsBundleTower)
    (f : StratMap σ σ') : HomSp T T' f ≃ₜ TopHomSp T T' f :=
  (isEmbedding_top_homSp T T' hT f).toHomeomorph.trans
    (Homeomorph.setCongr (range_top_homSp T T' f))

@[simp] lemma homSpTopHomeo_apply (T : MeshTower n σ) (T' : MeshTower n σ')
    (hT : T.IsBundleTower) (f : StratMap σ σ') (h : T.Hom T' f) (p : T.TopSp) :
    (homSpTopHomeo T T' hT f ⟨h.data, h, rfl⟩).1 p = h.topMap.toFun p :=
  Hom.data_top h p

end MeshTower

/-- **For `n`-meshes, the hom space of DD Notn 4.62 is homeomorphic to the space of top
components**, a subspace of `C(Mₙ, Nₙ)`. -/
def NMesh.homSpTopHomeo {n : ℕ} (M M' : NMesh n) (hM : M.IsBundleTower) :
    MeshTower.HomSp M M' (StratMap.id pointStrat) ≃ₜ
      MeshTower.TopHomSp M M' (StratMap.id pointStrat) :=
  MeshTower.homSpTopHomeo M M' hM _

end FCT.Mesh
