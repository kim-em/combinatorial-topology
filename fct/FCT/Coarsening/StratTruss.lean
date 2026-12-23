module

public import FCT.Coarsening.JoinRegEnds
public import FCT.Realization.EtrsCoarsening
public import FCT.Truss.StratifiedEndPres
public import FCT.Truss.TowerRelabel

/-!
# Stratified entrance path trusses of refining meshes

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Def 5.2 (stratified
`n`-trusses), Rmk 5.34 (labels of stratified trusses are connected-quotient maps), and the
stratified entrance path truss of a stratified mesh (Def 5.40, Def 5.44):
a mesh `M` refining a stratification `f` of its support has a labelled truss, the entrance path
truss `ETrs M` labelled by the entrance path poset map of the refinement into the entrance path
poset of `f`.

## Main declarations

* `Truss.Tower.Hom.top`: the top total map of a map of truss towers, and
  **`Truss.Tower.Hom.isEPCoarsening_toSnoc`**: a map of truss towers over the identity that is a
  coarsening and endpoint-preserving at every level is an endpoint-preserving coarsening of the
  snoc towers (`STower.IsEPCoarsening`).  This connects `ETrsGen.map` with the labelled
  coarsenings `LSTower.Coarsening` of the normal form theory.
* `MeshTower.TopSp`, `MeshTower.topStrat`: the top total space of a mesh tower and its
  stratification; `MeshTower.topFlat`, the homeomorphism onto the flattened top stage, carrying
  strata to strata (`rel_topFlat`); `MeshTower.topIso`, the identification of the top total
  poset of `ETrsGen` with the entrance path poset of `topStrat`; `MeshTower.Hom.topMap`, and
  **`MeshTower.topIso_top_map`**: `ETrsGen.map` acts on top total posets by the entrance path
  poset map of the top map.
* `refineMap`, **`isCQuot_refineMap`**: a finite stratification refining a stratification with
  preconnected strata induces a connected-quotient map of entrance path posets.
* `MeshTower.homOfStage`: a map of mesh towers built from homeomorphisms of the flattened stages
  that are compatible with the projections, increasing on fibres and carry strata into strata;
  **`isCoarsening_homOfStage`**, **`topFlat_topMap_homOfStage`**.
* `NMesh.Refines M Z f`, **`NMesh.strTruss`** (the stratified entrance path truss
  `ETrs (M, f)`), **`NMesh.isStrat_strTruss`**, and `NMesh.strCoarsening`, the labelled
  endpoint-preserving coarsening induced by a mesh coarsening of stratified meshes.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

/-! ### Top maps of truss tower maps, and the snoc form of tower coarsenings -/

namespace FCT.Truss

universe u

namespace Tower

/-- The **top total map** of a map of truss towers. -/
def Hom.top : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} → {T' : Tower n B'} →
    {α : B →o B'} → T.Hom T' α → (T.top →o T'.top)
  | 0, _, _, _, _, α, _ => α
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨_, h⟩ => Hom.top (T := t) (T' := t') h

@[simp] lemma Hom.top_zero {B B' : PartOrd.{u}} {T : Tower 0 B} {T' : Tower 0 B'} {α : B →o B'}
    (h : T.Hom T' α) : h.top = α := rfl

end Tower

namespace STower

/-- An **endpoint-preserving coarsening ladder over a base map** `a`: the snoc form of a map of
towers over a moving base whose levels are coarsenings and endpoint-preserving. -/
def IsEPCOver : {n : ℕ} → {E E' F F' : PartOrd.{u}} → STower E n F → STower E' n F' →
    (E →o E') → (F →o F') → Prop
  | 0, _, _, _, _, base, base, a, f => f = a
  | _ + 1, _, _, _, _, snoc T p, snoc T' p', a, f =>
    ∃ g, IsEPCOver T T' a g ∧
      ∃ c : Bundle.HomOver p p' g, c.toFun = f ∧ c.IsCoarsening ∧ c.IsEndPres

/-- Over the identity, the ladder is an endpoint-preserving coarsening. -/
theorem IsEPCOver.isEPCoarsening {B : PartOrd.{u}} {n : ℕ} {F F' : PartOrd.{u}}
    {T : STower B n F} {T' : STower B n F'} {f : F →o F'} (h : IsEPCOver T T' OrderHom.id f) :
    T.IsEPCoarsening T' f := by
  induction T generalizing F' with
  | base => cases T'; exact h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨g, hg, c, hc⟩ := h
    exact ⟨g, ih hg, c, hc⟩

/-- Putting an endpoint-preserving coarsening of bottom bundles underneath a ladder. -/
theorem IsEPCOver.cons {B B' E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B' E'}
    {a : B →o B'} (c : Bundle.HomOver p p' a) (hc : c.IsCoarsening) (he : c.IsEndPres) {n : ℕ}
    {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'}
    (h : IsEPCOver T T' c.toFun f) : IsEPCOver (cons p T) (cons p' T') a f := by
  induction T generalizing F' with
  | base =>
    cases T'
    exact ⟨a, rfl, c, h.symm, hc, he⟩
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    obtain ⟨g, hg, d, hd⟩ := h
    exact ⟨g, ih hg, d, hd⟩

end STower

namespace Tower

/-- **The snoc form of a levelwise endpoint-preserving coarsening of truss towers.** -/
theorem Hom.isEPCOver_toSnoc : {n : ℕ} → {B B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (h : T.Hom T' α) → h.IsCoarsening → h.IsEndPres →
    STower.IsEPCOver T.toSnoc T'.toSnoc α h.top
  | 0, _, _, _, _, _, _, _, _ => (rfl : _ = _)
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨c, h⟩, ⟨hc, hh⟩, ⟨he, hhe⟩ =>
    STower.IsEPCOver.cons c hc he (Hom.isEPCOver_toSnoc (T := t) (T' := t') h hh hhe)

/-- **A map of truss towers over the identity that is a coarsening and endpoint-preserving at
every level is an endpoint-preserving coarsening of snoc towers** (DD arXiv:2112.14700,
Term 2.217 with Term 2.214). -/
theorem Hom.isEPCoarsening_toSnoc {n : ℕ} {B : PartOrd.{u}} {T T' : Tower n B}
    (h : T.Hom T' OrderHom.id) (hc : h.IsCoarsening) (he : h.IsEndPres) :
    T.toSnoc.IsEPCoarsening T'.toSnoc h.top :=
  (h.isEPCOver_toSnoc hc he).isEPCoarsening

end Tower

end FCT.Truss

/-! ### Top total spaces of mesh towers -/

namespace FCT.Mesh

universe u v

open FCT.Truss

namespace MeshTower

/-- The **top total space** of a mesh tower. -/
def TopSp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Type u
  | 0, B, _, _, _, _ => B
  | _ + 1, _, _, _, _, ⟨_, T⟩ => TopSp T

/-- The topology of the top total space. -/
@[instance_reducible] def topSpTop : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → (T : MeshTower n σ) → TopologicalSpace T.TopSp
  | 0, _, i, _, _, _ => i
  | _ + 1, _, _, _, _, ⟨_, T⟩ => topSpTop T

instance {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (T : MeshTower n σ) : TopologicalSpace T.TopSp := topSpTop T

/-- The labels of the strata of the top total space. -/
def TopLab : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    MeshTower n σ → Type v
  | 0, _, _, S, _, _ => S
  | _ + 1, _, _, _, _, ⟨_, T⟩ => TopLab T

/-- The **stratification of the top total space**. -/
def topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.TopSp → T.TopLab
  | 0, _, _, _, σ, _ => σ
  | _ + 1, _, _, _, _, ⟨_, T⟩ => topStrat T

theorem isEntrAntisymm_topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) →
    IsEntrAntisymm T.topStrat
  | 0, _, _, _, _, h, _ => h.out
  | _ + 1, _, _, _, _, _, ⟨_, T⟩ => isEntrAntisymm_topStrat T

instance {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    [Fact (IsEntrAntisymm σ)] (T : MeshTower n σ) : Fact (IsEntrAntisymm T.topStrat) :=
  ⟨isEntrAntisymm_topStrat T⟩

/-- Over a base with finitely many strata, the top total space has finitely many strata. -/
theorem finite_range_topStrat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → (range σ).Finite → (range T.topStrat).Finite
  | 0, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, ⟨F, T⟩, h => finite_range_topStrat T (F.finite_range_tot h)

/-- The **top total space is the flattened top stage**. -/
def topFlat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    (T : MeshTower n σ) → T.TopSp ≃ₜ T.Stage n
  | 0, _, _, _, _, T => (stageZeroHomeo T).symm
  | n + 1, _, _, _, _, ⟨F, T⟩ => (topFlat T).trans (consHomeo F T n)

/-- **The flattening carries strata to strata.** -/
theorem rel_topFlat : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (T : MeshTower n σ) → (p q : T.TopSp) →
    (T.Rel n (T.topFlat p).1 (T.topFlat q).1 ↔ T.topStrat p = T.topStrat q)
  | 0, _, _, _, _, T, _, _ => T.rel_zero _ _
  | n + 1, _, _, _, _, ⟨_, T⟩, p, q =>
    (show _ ↔ T.Rel n (T.topFlat p).1 (T.topFlat q).1 from
      ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(T.topFlat p).1.1.2, (T.topFlat q).1.1.2, h⟩⟩).trans
      (rel_topFlat T p q)

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  [Fact (IsEntrAntisymm σ)]

/-- **The top total poset of the entrance path truss is the entrance path poset of the top
stratification.** -/
def topIso : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    [Fact (IsEntrAntisymm σ)] → (T : MeshTower n σ) → (hT : T.HasEntrBundles) →
    (ETrsGen T hT).top ≃o FPos T.topStrat
  | 0, _, _, _, _, _, _, _ => OrderIso.refl _
  | _ + 1, _, _, _, _, _, ⟨_, T⟩, ⟨_, hT⟩ => topIso T hT

/-- The **top map** of a map of mesh towers: the stratified map of top total spaces. -/
def Hom.topMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → T.Hom T' f →
    StratMap T.topStrat T'.topStrat
  | 0, _, _, _, _, _, _, _, _, _, _, f, _ => f
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, _, ⟨_, h⟩ => Hom.topMap (T := T) (T' := T') h

/-- **`ETrsGen.map` acts on top total posets by the entrance path poset map of the top map.** -/
theorem topIso_top_map : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {B' : Type u} → [TopologicalSpace B'] →
    {S' : Type v} → {σ' : B' → S'} → [Fact (IsEntrAntisymm σ')] → {T : MeshTower n σ} →
    {T' : MeshTower n σ'} → (hT : T.HasEntrBundles) → (hT' : T'.HasEntrBundles) →
    {f : StratMap σ σ'} → (c : T.Hom T' f) → (e : (ETrsGen T hT).top) →
    topIso T' hT' ((ETrsGen.map hT hT' c).top e) = c.topMap.fpos (topIso T hT e)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, _, _, _, _, ⟨_, T⟩, ⟨_, T'⟩, ⟨_, hT⟩, ⟨_, hT'⟩, _, ⟨_, h⟩, e =>
    topIso_top_map (T := T) (T' := T') hT hT' h e

end MeshTower

end FCT.Mesh

/-! ### Refinements induce connected-quotient maps of entrance path posets -/

namespace FCT.Mesh

universe u v w

open FCT.Truss

section Refine

variable {X : Type u} [TopologicalSpace X] {J : Type v} {τ : X → J} {Y : Type w}
  [TopologicalSpace Y] {I : Type*} {f : Y → I}

/-- A chosen point of a nonempty stratum. -/
def FPos.rep (t : FPos τ) : X := t.2.some

omit [TopologicalSpace X] in
lemma FPos.strat_rep (t : FPos τ) : τ t.rep = t.1 := t.2.some_mem

/-- The label of the stratum of a point. -/
def FPos.of (τ : X → J) (x : X) : FPos τ := ⟨τ x, x, rfl⟩

omit [TopologicalSpace X] in
lemma FPos.of_rep (t : FPos τ) : FPos.of τ t.rep = t := Subtype.ext t.strat_rep

/-- The points whose strata lie in `s`. -/
def FPos.pts (s : Set (FPos τ)) : Set X := {x | FPos.of τ x ∈ s}

/-- **Closures of finite unions of strata**: a point in the closure of the strata in a finite
set `s` lies above one of them. -/
lemma FPos.exists_le_of_mem_closure [Fact (IsEntrAntisymm τ)] (hfin : (range τ).Finite)
    (s : Set (FPos τ)) {x : X} (hx : x ∈ closure (FPos.pts s)) :
    ∃ t ∈ s, t ≤ FPos.of τ x := by
  have : Finite (range τ) := hfin.to_subtype
  have hf : Finite (FPos τ) :=
    Finite.of_injective (β := range τ) (fun t ↦ ⟨t.1, t.rep, t.strat_rep⟩)
      fun a b h ↦ Subtype.ext (congrArg Subtype.val h)
  have hU : FPos.pts s = ⋃ t ∈ s, τ ⁻¹' {t.1} := by
    ext y
    simp only [FPos.pts, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
    refine ⟨fun h ↦ ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨t, ht, hy⟩
    rwa [show FPos.of τ y = t from Subtype.ext hy]
  rw [hU, (Set.toFinite s).closure_biUnion] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hxt⟩ := hx
  exact ⟨t, ht, Relation.ReflTransGen.single ⟨x, hxt, rfl⟩⟩

variable [Fact (IsEntrAntisymm τ)] [Fact (IsEntrAntisymm f)]

/-- **The entrance path poset map of a refinement**: a continuous map `h` carrying each stratum
of `τ` into a stratum of `f` induces a map of entrance path posets. -/
def refineMap (h : X → Y) (hc : Continuous h) (hr : ∀ x x', τ x = τ x' → f (h x) = f (h x')) :
    FPos τ →o FPos f where
  toFun t := FPos.of f (h t.rep)
  monotone' a b hab := by
    have key : ∀ x y : FPos τ, ClosureMeets τ x.1 y.1 →
        ClosureMeets f (f (h x.rep)) (f (h y.rep)) := by
      rintro x y ⟨z, hz, hzy⟩
      refine ⟨h z, map_mem_closure hc hz fun w hw ↦ ?_, ?_⟩
      · exact hr _ _ (hw.trans x.strat_rep.symm)
      · exact hr _ _ (hzy.trans y.strat_rep.symm)
    suffices ∀ c, Relation.ReflTransGen (fun x y : FPos τ ↦ ClosureMeets τ x.1 y.1) a c →
        Entr f (f (h a.rep)) (f (h c.rep)) from this b (FPos.reflTransGen_of_entr a hab b.2)
    intro c hc
    induction hc with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail (key _ _ hst)

variable {h : X → Y} {hc : Continuous h} {hr : ∀ x x', τ x = τ x' → f (h x) = f (h x')}

lemma refineMap_of (x : X) : refineMap h hc hr (FPos.of τ x) = FPos.of f (h x) :=
  Subtype.ext (hr _ _ (FPos.strat_rep _))

lemma refineMap_val (t : FPos τ) {x : X} (hx : τ x = t.1) : (refineMap h hc hr t).1 = f (h x) :=
  hr _ _ (t.strat_rep.trans hx.symm)

/-- **A finite refinement of a stratification with preconnected strata induces a
connected-quotient map of entrance path posets** (DD arXiv:2112.14700, Rmk 5.34): it is
surjective, the target carries the quotient order, and the preimages of points are connected. -/
theorem isCQuot_refineMap (e : X ≃ₜ Y) (hr : ∀ x x', τ x = τ x' → f (e x) = f (e x'))
    (hfin : (range τ).Finite) (hconn : ∀ i, IsPreconnected (f ⁻¹' {i})) :
    IsCQuot (refineMap e e.continuous hr) := by
  set r := refineMap e e.continuous hr
  have hrof : ∀ x, r (FPos.of τ x) = FPos.of f (e x) := fun x ↦ refineMap_of x
  have hsurj : Function.Surjective r := by
    intro u
    obtain ⟨y, hy⟩ := u.2
    refine ⟨FPos.of τ (e.symm y), ?_⟩
    rw [hrof, e.apply_symm_apply]
    exact Subtype.ext hy
  -- the strata of `f`, pulled back along `e`
  have hpre : ∀ (s : Set (FPos f)), e ⁻¹' {y | FPos.of f y ∈ s} = FPos.pts (r ⁻¹' s) := by
    intro s
    ext x
    simp only [mem_preimage, mem_ofPred_eq, FPos.pts, hrof]
  refine ⟨r.monotone, hsurj, fun s hs ↦ ?_, fun i ↦ ?_⟩
  · intro a b hba ha
    suffices step : ∀ c d : FPos f, ClosureMeets f c.1 d.1 → d ∈ s → c ∈ s by
      have hch := FPos.reflTransGen_of_entr b hba a.2
      clear hba
      induction hch using Relation.ReflTransGen.head_induction_on with
      | refl => exact ha
      | head hcd _ ih => exact step _ _ hcd ih
    rintro c d ⟨z, hz, hzd⟩ hd
    have hz' : e.symm z ∈ closure (FPos.pts (r ⁻¹' {c})) := by
      rw [← hpre, ← e.preimage_closure]
      simp only [mem_preimage, e.apply_symm_apply]
      refine closure_mono (fun y hy ↦ ?_) hz
      exact Subtype.ext hy
    obtain ⟨t, ht, hle⟩ := FPos.exists_le_of_mem_closure hfin _ hz'
    have h1 : FPos.of τ (e.symm z) ∈ r ⁻¹' s := by
      simp only [mem_preimage, hrof, e.apply_symm_apply]
      rwa [show FPos.of f z = d from Subtype.ext hzd]
    have h2 := hs hle h1
    have ht' : r t = c := ht
    rw [mem_preimage, ht'] at h2
    exact h2
  · refine ⟨hsurj.nonempty_preimage.2 ⟨i, rfl⟩, ?_⟩
    intro a ha b hb
    by_contra hab
    set A := r ⁻¹' {i}
    set C := {t | Relation.ReflTransGen (ZigStep A) a t}
    have hP : IsPreconnected (e ⁻¹' (f ⁻¹' {i.1})) := (e.isPreconnected_preimage).2 (hconn i.1)
    have hmemA : ∀ x ∈ e ⁻¹' (f ⁻¹' {i.1}), FPos.of τ x ∈ A := by
      intro x hx
      change r (FPos.of τ x) = i
      rw [hrof]
      exact Subtype.ext hx
    obtain ⟨x, hxP, hxU, hxV⟩ := (isPreconnected_closed_iff.1 hP)
      (closure (FPos.pts (A ∩ C))) (closure (FPos.pts (A ∩ Cᶜ))) isClosed_closure
      isClosed_closure
      (fun x hx ↦ by
        by_cases hxC : FPos.of τ x ∈ C
        · exact Or.inl (subset_closure ⟨hmemA x hx, hxC⟩)
        · exact Or.inr (subset_closure ⟨hmemA x hx, hxC⟩))
      ⟨a.rep, by
        change f (e a.rep) = i.1
        have := congrArg Subtype.val (hrof a.rep)
        rw [FPos.of_rep] at this
        rw [← (show r a = i from ha)]
        exact this.symm, subset_closure (by
          show FPos.of τ a.rep ∈ A ∩ C; rw [FPos.of_rep]; exact ⟨ha, .refl⟩)⟩
      ⟨b.rep, by
        change f (e b.rep) = i.1
        have := congrArg Subtype.val (hrof b.rep)
        rw [FPos.of_rep] at this
        rw [← (show r b = i from hb)]
        exact this.symm, subset_closure (by
          show FPos.of τ b.rep ∈ A ∩ Cᶜ; rw [FPos.of_rep]; exact ⟨hb, hab⟩)⟩
    obtain ⟨t₁, ⟨_, ht₁C⟩, hle₁⟩ := FPos.exists_le_of_mem_closure hfin _ hxU
    obtain ⟨t₂, ⟨ht₂A, ht₂C⟩, hle₂⟩ := FPos.exists_le_of_mem_closure hfin _ hxV
    have hxA := hmemA x hxP
    have hxC : FPos.of τ x ∈ C := Relation.ReflTransGen.tail ht₁C ⟨‹_›, hxA, .inl hle₁⟩
    exact ht₂C (Relation.ReflTransGen.tail hxC ⟨hxA, ht₂A, .inr hle₂⟩)

end Refine

end FCT.Mesh

/-! ### Maps of mesh towers from maps of flattened stages -/

namespace FCT.Mesh

universe u v

open FCT.Truss

namespace MeshTower

section StageMap

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The projection of the flattened `(k + 1)`-st stage to the `k`-th. -/
def Stage.init {M : MeshTower n σ} {k : ℕ} (x : M.Stage (k + 1)) : M.Stage k :=
  ⟨(x.1.1, Fin.init x.1.2), (mem_iff_exists_snoc M x.2.le _ _).2
    ⟨x.1.2 (Fin.last k), by rw [Fin.snoc_init_self]; exact x.2⟩⟩

@[simp] lemma Stage.init_val {M : MeshTower n σ} {k : ℕ} (x : M.Stage (k + 1)) :
    x.init.1 = (x.1.1, Fin.init x.1.2) := rfl

/-- The projection commutes with peeling off the first coordinate. -/
lemma consHomeo_init {F : MeshFamily σ} {T : MeshTower n F.tot} {k : ℕ} (a : T.Stage (k + 1)) :
    (consHomeo F T (k + 1) a).init = consHomeo F T k a.init :=
  Subtype.ext (Prod.ext rfl (init_cons_eq _ _))

lemma consHomeo_symm_init {F : MeshFamily σ} {T : MeshTower n F.tot} {k : ℕ}
    (x : Stage (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 2)) :
    ((consHomeo F T (k + 1)).symm x).init = (consHomeo F T k).symm x.init := by
  rw [Homeomorph.eq_symm_apply, ← consHomeo_init, Homeomorph.apply_symm_apply]

variable {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}

/-- **Data for a map of mesh towers in flattened coordinates**: homeomorphisms of the flattened
stages over a stratified map of bases, compatible with the projections between stages,
increasing on fibres, and carrying strata into strata. -/
structure StageMap (M : MeshTower n σ) (M' : MeshTower n σ') (g : StratMap σ σ') where
  /-- The maps of flattened stages. -/
  φ : ∀ k, k ≤ n → M.Stage k ≃ₜ M'.Stage k
  base : ∀ x : M.Stage 0, (φ 0 (Nat.zero_le _) x).1.1 = g.toFun x.1.1
  init : ∀ k (hk : k + 1 ≤ n) (x : M.Stage (k + 1)),
    (φ (k + 1) hk x).init = φ k (by omega) x.init
  mono : ∀ k (hk : k + 1 ≤ n) (x y : M.Stage (k + 1)), x.init = y.init →
    x.1.2 (Fin.last k) ≤ y.1.2 (Fin.last k) →
    (φ (k + 1) hk x).1.2 (Fin.last k) ≤ (φ (k + 1) hk y).1.2 (Fin.last k)
  rel : ∀ k (hk : k ≤ n) (x y : M.Stage k), M.Rel k x.1 y.1 →
    M'.Rel k (φ k hk x).1 (φ k hk y).1

/-- The total space of the bottom family is the flattened first stage. -/
def oneHomeo (F : MeshFamily σ) (T : MeshTower n F.tot) :
    F.total ≃ₜ Stage (n := n + 1) (σ := σ) ⟨F, T⟩ 1 :=
  T.stageZeroHomeo.symm.trans (consHomeo F T 0)

lemma rel_oneHomeo (F : MeshFamily σ) (T : MeshTower n F.tot) (p q : F.total) :
    Rel (n := n + 1) (σ := σ) ⟨F, T⟩ 1 (oneHomeo F T p).1 (oneHomeo F T q).1 ↔ F.tot p = F.tot q :=
  (show _ ↔ T.Rel 0 _ _ from ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨p.2, q.2, h⟩⟩).trans (T.rel_zero _ _)

namespace StageMap

variable {F : MeshFamily σ} {T : MeshTower n F.tot} {F' : MeshFamily σ'}
  {T' : MeshTower n F'.tot} {g : StratMap σ σ'}
  (Φ : StageMap (n := n + 1) (σ := σ) (σ' := σ') ⟨F, T⟩ ⟨F', T'⟩ g)

/-- The homeomorphism of bottom total spaces. -/
def levelHomeo : F.total ≃ₜ F'.total :=
  (oneHomeo F T).trans ((Φ.φ 1 (by omega)).trans (oneHomeo F' T').symm)

lemma levelHomeo_fst (p : F.total) : (Φ.levelHomeo p).1.1 = g.toFun p.1.1 := by
  have h : ((Φ.φ 1 (by omega) (oneHomeo F T p)).init).1.1 =
      (Φ.φ 0 (by omega) (oneHomeo F T p).init).1.1 :=
    congrArg (fun x : Stage (n := n + 1) (σ := σ') ⟨F', T'⟩ 0 ↦ x.1.1)
      (Φ.init 0 (by omega) (oneHomeo F T p))
  rw [Φ.base] at h
  exact h

lemma rel_levelHomeo {p q : F.total} (h : F.tot p = F.tot q) :
    F'.tot (Φ.levelHomeo p) = F'.tot (Φ.levelHomeo q) := by
  have := Φ.rel 1 (by omega) _ _ ((rel_oneHomeo F T p q).2 h)
  rw [← rel_oneHomeo F' T']
  simpa [levelHomeo] using this

open Classical in
/-- **The map of bottom families.** -/
def level : MeshFamily.Hom F F' g where
  toFun := Φ.levelHomeo
  continuous := Φ.levelHomeo.continuous
  lab t := if h : ∃ p, F.tot p = t then F'.tot (Φ.levelHomeo h.choose) else (g.lab t.1, t.2)
  comm p := by
    rw [dite_eq_left_of_eq_true (eq_true ⟨p, rfl⟩)]
    exact Φ.rel_levelHomeo (Exists.choose_spec (⟨p, rfl⟩ : ∃ q, F.tot q = F.tot p)).symm
  fst := Φ.levelHomeo_fst
  mono p q hpq h := by
    have hi : (oneHomeo F T p).init = (oneHomeo F T q).init :=
      Subtype.ext (Prod.ext hpq (Subsingleton.elim _ _))
    exact Φ.mono 0 (by omega) _ _ hi h

lemma level_toFun (p : F.total) : Φ.level.toFun p = Φ.levelHomeo p := rfl

/-- The maps of the stages of the upper towers. -/
def upφ (k : ℕ) (hk : k ≤ n) : T.Stage k ≃ₜ T'.Stage k :=
  (consHomeo F T k).trans ((Φ.φ (k + 1) (by omega)).trans (consHomeo F' T' k).symm)

/-- **The upper towers.** -/
def up : StageMap T T' Φ.level.toStratMap where
  φ := Φ.upφ
  base a := by
    change ((consHomeo F' T' 0).symm (Φ.φ 1 _ (consHomeo F T 0 a))).1.1 =
      Φ.levelHomeo a.1.1
    conv_lhs => rw [← T.stageZeroHomeo.symm_apply_apply a]
    rfl
  init k hk a := by
    simp only [upφ, Homeomorph.trans_apply]
    rw [consHomeo_symm_init, Φ.init (k + 1) (by omega), consHomeo_init]
  mono k hk a b hab h := by
    simp only [upφ, Homeomorph.trans_apply]
    have hi : (consHomeo F T (k + 1) a).init = (consHomeo F T (k + 1) b).init := by
      rw [consHomeo_init, consHomeo_init, hab]
    have := Φ.mono (k + 1) (by omega) _ _ hi (by
      change Fin.cons (α := fun _ ↦ ℝ) a.1.1.1.2 a.1.2 (Fin.last (k + 1)) ≤
        Fin.cons (α := fun _ ↦ ℝ) b.1.1.1.2 b.1.2 (Fin.last (k + 1))
      rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]
      exact h)
    have e : ∀ y : Stage (n := n + 1) (σ := σ') ⟨F', T'⟩ (k + 2),
        ((consHomeo F' T' (k + 1)).symm y).1.2 (Fin.last k) = y.1.2 (Fin.last (k + 1)) :=
      fun y ↦ by
        change Fin.tail y.1.2 (Fin.last k) = _
        rw [Fin.tail, Fin.succ_last]
    rw [e, e]
    exact this
  rel k hk a b h := by
    obtain ⟨_, _, h'⟩ := Φ.rel (k + 1) (by omega) (consHomeo F T k a) (consHomeo F T k b)
      ⟨a.1.1.2, b.1.1.2, h⟩
    exact h'

end StageMap

/-- **The map of mesh towers given by a map of flattened stages.** -/
def homOfStage : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → StageMap M M' g →
    M.Hom M' g
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => PUnit.unit
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, Φ => ⟨Φ.level, homOfStage Φ.up⟩

/-- **Maps of flattened stages give mesh coarsenings**: every level is a homeomorphism of total
spaces. -/
theorem isCoarsening_homOfStage : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (Φ : StageMap M M' g) →
    (homOfStage Φ).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, Φ =>
    ⟨⟨Φ.levelHomeo, fun _ ↦ rfl⟩, isCoarsening_homOfStage Φ.up⟩

/-- **The top map of `homOfStage` is the map of top stages.** -/
theorem topFlat_topMap_homOfStage : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} →
    (Φ : StageMap M M' g) → (p : M.TopSp) →
    M'.topFlat ((homOfStage Φ).topMap.toFun p) = Φ.φ n le_rfl (M.topFlat p)
  | 0, _, _, _, _, _, _, _, _, M, _, _, Φ, p =>
    Subtype.ext (Prod.ext (Φ.base (M.topFlat p)).symm (Subsingleton.elim _ _))
  | n + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, _, Φ, p => by
    have ih := topFlat_topMap_homOfStage Φ.up p
    change consHomeo F' T' n (T'.topFlat ((homOfStage Φ.up).topMap.toFun p)) =
      Φ.φ (n + 1) le_rfl (consHomeo F T n (T.topFlat p))
    rw [ih]
    exact (consHomeo F' T' n).apply_symm_apply _

end StageMap

end MeshTower

end FCT.Mesh

/-! ### Stratified entrance path trusses -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I}

/-- **`M` is a mesh refining `f`**: an `n`-mesh with stagewise support `Z` whose top strata lie
in the strata of the stratification `f` of `Z (Fin.last n)` (DD arXiv:2112.14700, Def 5.1 and
Def 5.40, stratified meshes). -/
structure Refines (M : NMesh n) (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) (f : Z (Fin.last n) → I) :
    Prop where
  supp : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k
  le : M.stageSetoid (Fin.last n) (Z (Fin.last n)) ≤ Setoid.ker f

/-- The flattened top stage of a mesh with support `Z` is the top support. -/
def supHomeo (M : NMesh n) (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    M.Stage n ≃ₜ Z (Fin.last n) where
  toFun x := ⟨x.1.2, (hM (Fin.last n) _).1 x.2⟩
  invFun z := ⟨((), z.1), (hM (Fin.last n) _).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _

/-- The top total space of a mesh with support `Z` is the top support. -/
def zHomeo (M : NMesh n) (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) :
    M.TopSp ≃ₜ Z (Fin.last n) :=
  M.topFlat.trans (M.supHomeo hM)

lemma Refines.strat {M : NMesh n} (hR : M.Refines Z f) (p q : M.TopSp)
    (h : M.topStrat p = M.topStrat q) : f (M.zHomeo hR.supp p) = f (M.zHomeo hR.supp q) :=
  hR.le (Or.inr ((rel_topFlat M p q).2 h))

variable [Fact (IsEntrAntisymm f)]

/-- The label of the stratified entrance path truss. -/
def strLabel (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f) :
    (ETrsGen M hM).top →o FPos f where
  toFun e := refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat (topIso M hM e)
  monotone' _ _ h := (refineMap _ _ _).monotone ((topIso M hM).monotone h)

/-- **The stratified entrance path truss** `ETrs (M, f)` of a mesh `M` refining `f`
(DD arXiv:2112.14700, Def 5.44): the entrance path truss of `M`,
labelled by the entrance path poset map of the refinement into the entrance path poset of `f`. -/
def strTruss (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f) :
    LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f) :=
  LTower.snocEquiv n _ _ ⟨ETrsGen M hM, (M.strLabel hM hR).monotone.functor⟩

lemma strTruss_label_obj (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f)
    (e : (ETrsGen M hM).top) : (M.strTruss hM hR).label.obj e = M.strLabel hM hR e := rfl

/-- **Stratified entrance path trusses are stratified** (DD arXiv:2112.14700, Def 5.2 with
Rmk 5.34): if the strata of `f` are preconnected, the label is a connected-quotient map onto the
entrance path poset of `f`. -/
theorem isStrat_strTruss (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f)
    (hconn : ∀ i, IsPreconnected (f ⁻¹' {i})) : (M.strTruss hM hR).IsStrat := by
  have hfin : (range M.topStrat).Finite :=
    finite_range_topStrat M ((Set.finite_singleton PUnit.unit).subset (by
      rintro _ ⟨b, rfl⟩; rfl))
  have h := isCQuot_refineMap (M.zHomeo hR.supp) hR.strat hfin hconn
  refine IsCQuot.of_comp (c := (topIso M hM).symm) (topIso M hM).symm.monotone
    (topIso M hM).symm.surjective (M.strLabel hM hR).monotone ?_
  change IsCQuot ((M.strLabel hM hR) ∘ (topIso M hM).symm)
  have e : (M.strLabel hM hR) ∘ (topIso M hM).symm =
      refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat := funext fun t ↦ by
    change refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat
      (topIso M hM ((topIso M hM).symm t)) = _
    rw [OrderIso.apply_symm_apply]
  rw [e]
  exact h

/-- **Labels along a map of flattened stages**: if a map of flattened stages between a mesh
refining `f` and a mesh refining `g` carries the strata of `f` to the strata of `g` along a map
`λ` of entrance path posets, then the induced map of entrance path trusses carries labels along
`λ`. -/
theorem strLabel_top_of {I' : Type*} {g : W (Fin.last n) → I'} [Fact (IsEntrAntisymm g)]
    {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (hR : M.Refines Z f) (hR' : M'.Refines W g)
    (Φ : StageMap M M' (StratMap.id pointStrat.{0, 0})) (lam : FPos f →o FPos g)
    (hΦ : ∀ x, FPos.of g (M'.supHomeo hR'.supp (Φ.φ n le_rfl x)) =
      lam (FPos.of f (M.supHomeo hR.supp x)))
    (e : (ETrsGen M hM).top) :
    M'.strLabel hM' hR' ((ETrsGen.map hM hM' (homOfStage Φ)).top e) = lam (M.strLabel hM hR e) := by
  change refineMap (M'.zHomeo hR'.supp) (M'.zHomeo hR'.supp).continuous hR'.strat
      (topIso M' hM' ((ETrsGen.map hM hM' (homOfStage Φ)).top e)) =
    lam (refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat (topIso M hM e))
  rw [topIso_top_map]
  set t := topIso M hM e
  rw [← FPos.of_rep t]
  have h1 : (homOfStage Φ).topMap.fpos (FPos.of M.topStrat t.rep) =
      FPos.of M'.topStrat ((homOfStage Φ).topMap.toFun t.rep) :=
    Subtype.ext ((homOfStage Φ).topMap.comm t.rep).symm
  rw [h1, refineMap_of, refineMap_of]
  change FPos.of g (M'.supHomeo hR'.supp (M'.topFlat _)) =
    lam (FPos.of f (M.supHomeo hR.supp (M.topFlat _)))
  rw [topFlat_topMap_homOfStage, hΦ]

/-- The labels are carried along a map of flattened stages over the identity of the top support. -/
theorem strLabel_top {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (hR : M.Refines Z f) (hR' : M'.Refines Z f)
    (Φ : StageMap M M' (StratMap.id pointStrat.{0, 0}))
    (hΦ : ∀ x, M'.supHomeo hR'.supp (Φ.φ n le_rfl x) = M.supHomeo hR.supp x)
    (e : (ETrsGen M hM).top) :
    M'.strLabel hM' hR' ((ETrsGen.map hM hM' (homOfStage Φ)).top e) = M.strLabel hM hR e :=
  strLabel_top_of hM hM' hR hR' Φ OrderHom.id (fun x ↦ by rw [hΦ]; rfl) e

/-- **Mesh coarsenings of stratified meshes induce endpoint-preserving truss coarsenings of
stratified trusses** (DD arXiv:2112.14700, Term 5.42 and Obs 5.46): a map of flattened stages
between meshes refining `f` over the identity of the top support gives a label-preserving
endpoint-preserving coarsening of the stratified entrance path trusses. -/
def strCoarsening {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (hR : M.Refines Z f) (hR' : M'.Refines Z f)
    (Φ : StageMap M M' (StratMap.id pointStrat.{0, 0}))
    (hΦ : ∀ x, M'.supHomeo hR'.supp (Φ.φ n le_rfl x) = M.supHomeo hR.supp x) :
    LSTower.Coarsening (M.strTruss hM hR) (M'.strTruss hM' hR') where
  toFun := (ETrsGen.map hM hM' (homOfStage Φ)).top
  isCoarsening := (Tower.Hom.isEPCoarsening_toSnoc (ETrsGen.map hM hM' (homOfStage Φ))
    (NMesh.isEPC_etrsGenMap hM hM' _ (isCoarsening_homOfStage Φ)).1
    (NMesh.isEPC_etrsGenMap hM hM' _ (isCoarsening_homOfStage Φ)).2).isCoarsening
  label := CategoryTheory.Functor.ext (fun e ↦ strLabel_top hM hM' hR hR' Φ hΦ e)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

lemma strCoarsening_isEP {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    (hR : M.Refines Z f) (hR' : M'.Refines Z f)
    (Φ : StageMap M M' (StratMap.id pointStrat.{0, 0}))
    (hΦ : ∀ x, M'.supHomeo hR'.supp (Φ.φ n le_rfl x) = M.supHomeo hR.supp x) :
    (strCoarsening hM hM' hR hR' Φ hΦ).IsEP :=
  Tower.Hom.isEPCoarsening_toSnoc (ETrsGen.map hM hM' (homOfStage Φ))
    (NMesh.isEPC_etrsGenMap hM hM' _ (isCoarsening_homOfStage Φ)).1
    (NMesh.isEPC_etrsGenMap hM hM' _ (isCoarsening_homOfStage Φ)).2

end NMesh

end FCT.Mesh
