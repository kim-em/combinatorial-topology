module

public import FCT.Coarsening.Classify

/-!
# Isomorphic normalized stratified trusses have framed homeomorphic stratifications

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Thm 5.4, in the direction from
trusses to stratifications.

* **`NMesh.exists_framedHomeo_of_coarsenings`**: if refining meshes `M₁` of `f` and `M₂` of `g`
  have stratified entrance path trusses `ETrs (M₁, f)` (relabelled along `ψ : FPos f ≃o FPos g`)
  and `ETrs (M₂, g)` with endpoint-preserving label-preserving coarsenings to a common stratified
  truss `N`, then a framed homeomorphism `Z ≅ W` carries each stratum `s` of `f` to the stratum
  `ψ s` of `g`.  Both coarsenings are realized by mesh coarsenings onto the classifying mesh of
  `N` (DD arXiv Constr 4.125), after identifying each `Mᵢ` with the classifying mesh of its
  entrance path truss (DD arXiv Prop 4.83); a mesh coarsening is a framed homeomorphism of the
  supports, and cells are tracked through the natural squares `ETrs (CMsh T) ≅ T`.
* **`NMesh.IsNormalizedOf.exists_framedHomeo`** and the instances
  **`IsNormalizedOf.exists_framedHomeo_open`** (every `n`) and
  **`IsNormalizedOf.exists_framedHomeo_of_le_two`** (`n ≤ 2`, any end types).
* **`NMesh.classify_iff_open`**: for open refining meshes, normalized stratified trusses of `f`
  and `g` are isomorphic after relabelling if and only if `f` and `g` are framed stratified
  homeomorphic.

## Auxiliary declarations

* `STower.IsEPCOver.uncons`, **`Tower.exists_hom_of_isEPCoarsening`**: an endpoint-preserving
  coarsening of snoc towers out of `T.toSnoc` is a levelwise endpoint-preserving coarsening of
  truss towers (converse of `Tower.Hom.isEPCoarsening_toSnoc`); `Tower.Hom.isOpen_of_isCoarsening`.
* `Tower.Iso.topIso`, `Tower.Hom.IsNatSq.top`: natural squares on top total posets.
* `MeshTower.Hom.isCoarsening_comp`, `Hom.isCoarsening_of_eqv`, **`MeshTower.stageMapOfHom`**
  (the maps of flattened stages of a mesh coarsening, converse of `homOfStage`),
  `topFlat_topMap`; `StageMap.toFramed`, `NMesh.FramedHomeo.trans`.
* `NMesh.cellOf`, `map_top_cellOf`, `strLabel_cellOf`; the classifying mesh `realMsh N` of the
  tower of a labelled truss, with supports `realSupp N`; the partial cellular model `ptPCell` of the
  base of an entrance path truss of an `n`-mesh.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

/-! ### From snoc coarsenings to maps of truss towers -/

namespace FCT.Truss

universe u

namespace STower

variable {B B' : PartOrd.{u}}

/-- Over the identity, an endpoint-preserving coarsening is a ladder. -/
theorem IsEPCoarsening.isEPCOver {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsEPCoarsening T' f) :
    IsEPCOver T T' OrderHom.id f := by
  induction T generalizing F' with
  | base => cases T'; exact h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨g, hg, c, hc⟩ := h
    exact ⟨g, ih hg, c, hc⟩

/-- **Taking the bottom bundle off a ladder**: a ladder between towers with bottom bundles `p`,
`p'` over `a` starts with an endpoint-preserving coarsening `p → p'` over `a`. -/
theorem IsEPCOver.uncons {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B' E'}
    {a : B →o B'} {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'}
    {f : F →o F'} (h : IsEPCOver (STower.cons p T) (STower.cons p' T') a f) :
    ∃ c : Bundle.HomOver p p' a, c.IsCoarsening ∧ c.IsEndPres ∧ IsEPCOver T T' c.toFun f := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain ⟨g, rfl, c, hcf, hc, he⟩ := h
    exact ⟨c, hc, he, hcf.symm⟩
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    obtain ⟨g, hg, d, hd⟩ := h
    obtain ⟨c, hc, he, hT⟩ := ih hg
    exact ⟨c, hc, he, g, hT, d, hd⟩

end STower

namespace Tower

/-- **A ladder out of a tower is a levelwise endpoint-preserving coarsening of truss towers**:
the converse of `Tower.Hom.isEPCOver_toSnoc`. -/
theorem exists_hom_of_isEPCOver : {n : ℕ} → {B B' : PartOrd.{u}} → (T : Tower n B) →
    {F : PartOrd.{u}} → (S : STower B' n F) → (a : B →o B') → (f : T.top →o F) →
    STower.IsEPCOver T.toSnoc S a f →
    ∃ c : T.Hom S.toTower a, c.IsCoarsening ∧ c.IsEndPres ∧ ∀ e, HEq (c.top e) (f e)
  | 0, _, _, _, _, S, a, f, h => by
    cases S
    exact ⟨PUnit.unit, trivial, trivial, fun e ↦ by
      have h' : f = a := h
      subst h'; rfl⟩
  | _ + 1, _, _, ⟨E, p, t⟩, F, S, a, f, h => by
    rw [← STower.cons_uncons S] at h
    obtain ⟨c, hc, he, h'⟩ := STower.IsEPCOver.uncons h
    obtain ⟨d, hd, hde, hdt⟩ := exists_hom_of_isEPCOver t S.uncons.2.2 c.toFun f h'
    exact ⟨⟨c, d⟩, ⟨hc, hd⟩, ⟨he, hde⟩, hdt⟩

/-- **An endpoint-preserving coarsening out of a tower is a levelwise endpoint-preserving
coarsening of truss towers** over the identity. -/
theorem exists_hom_of_isEPCoarsening {n : ℕ} {B : PartOrd.{u}} (T : Tower n B) {F : PartOrd.{u}}
    (S : STower B n F) (f : T.top →o F) (h : T.toSnoc.IsEPCoarsening S f) :
    ∃ c : T.Hom S.toTower OrderHom.id, c.IsCoarsening ∧ c.IsEndPres ∧
      ∀ e, HEq (c.top e) (f e) :=
  exists_hom_of_isEPCOver T S OrderHom.id f h.isEPCOver

/-- **Coarsenings keep towers open**, over a surjective base map. -/
theorem Hom.isOpen_of_isCoarsening : {n : ℕ} → {B B' : PartOrd.{0}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B →o B'} → (c : T.Hom T' α) → c.IsCoarsening →
    Function.Surjective α → T.IsOpen → T'.IsOpen
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, ⟨_, p, t⟩, ⟨_, p', t'⟩, α, ⟨c, h⟩, ⟨hc, hh⟩, hα, ⟨hp, ht⟩ => by
    refine ⟨fun y ↦ ?_, Hom.isOpen_of_isCoarsening h hh (fun e' ↦ ?_) ht⟩
    · obtain ⟨x, rfl⟩ := hα y
      exact (hc x).isOpen (hp x)
    · obtain ⟨x, hx⟩ := hα (p'.proj e')
      obtain ⟨⟨e, he⟩, hee⟩ := (hc x).2 ⟨e', hx.symm⟩
      exact ⟨e, congrArg Subtype.val hee⟩

/-- The top isomorphism of an isomorphism of towers. -/
def Iso.topIso : {n : ℕ} → {B : PartOrd.{u}} → {B' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {α : B ≃o B'} → Tower.Iso T T' α → (T.top ≃o T'.top)
  | 0, _, _, _, _, α, _ => α
  | _ + 1, _, _, ⟨_, _, t⟩, ⟨_, _, t'⟩, _, ⟨_, J⟩ => Iso.topIso (T := t) (T' := t') J

/-- **Natural squares commute on top total posets.** -/
theorem Hom.IsNatSq.top : {n : ℕ} → {B B' : PartOrd.{u}} → {C C' : PartOrd.{u}} →
    {T : Tower n B} → {T' : Tower n B'} → {S : Tower n C} → {S' : Tower n C'} → {a : B →o B'} →
    {β : B ≃o C} → {β' : B' ≃o C'} → {a' : C →o C'} → {x : T.Hom T' a} → {I : Tower.Iso T S β} →
    {J : Tower.Iso T' S' β'} → {y : S.Hom S' a'} →
    (∀ b, β' (a b) = a' (β b)) → Tower.Hom.IsNatSq x I J y →
    ∀ e, J.topIso (x.top e) = y.top (I.topIso e)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _ => hb
  | _ + 1, _, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _, _, ⟨_, h⟩, ⟨_, j⟩,
    ⟨_, j'⟩, ⟨_, k⟩, _, ⟨h₁, h₂⟩ => Hom.IsNatSq.top (x := h) (I := j) (J := j') (y := k) h₁ h₂

lemma Hom.top_comp_apply : {n : ℕ} → {B B' B'' : PartOrd.{u}} → {T : Tower n B} →
    {T' : Tower n B'} → {T'' : Tower n B''} → {α : B →o B'} → {β : B' →o B''} → (h : T.Hom T' α) →
    (k : T'.Hom T'' β) → ∀ e, (h.comp k).top e = k.top (h.top e)
  | 0, _, _, _, _, _, _, _, _, _, _ => fun _ ↦ rfl
  | _ + 1, _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩ => Hom.top_comp_apply h k

lemma Hom.top_id_apply : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) → ∀ e, (Hom.id T).top e = e
  | 0, _, _ => fun _ ↦ rfl
  | _ + 1, _, ⟨_, _, t⟩ => fun e ↦ Hom.top_id_apply t e

lemma Iso.topIso_refl : {n : ℕ} → {B : PartOrd.{u}} → (T : Tower n B) →
    ∀ e, (Tower.Iso.refl T).topIso e = e
  | 0, _, _ => fun _ ↦ rfl
  | _ + 1, _, ⟨_, _, t⟩ => fun e ↦ Iso.topIso_refl t e

lemma Iso.topIso_cast {n : ℕ} {B B' : PartOrd.{u}} {T : Tower n B} {T' : Tower n B'}
    {α α' : B ≃o B'} (I : Tower.Iso T T' α) (h : α = α') (e : T.top) :
    (I.cast h).topIso e = I.topIso e := by
  subst h; rfl

end Tower

end FCT.Truss

/-! ### Mesh coarsenings in flattened coordinates -/

namespace FCT.Mesh

universe u v

open FCT.Truss

namespace MeshTower

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {B'' : Type u} [TopologicalSpace B''] {S'' : Type v} {σ'' : B'' → S''}

/-- **Mesh coarsenings compose.** -/
theorem Hom.isCoarsening_comp : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {B'' : Type u} → [TopologicalSpace B''] → {S'' : Type v} → {σ'' : B'' → S''} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {T'' : MeshTower n σ''} →
    {f : StratMap σ σ'} → {g : StratMap σ' σ''} → (h : T.Hom T' f) → (k : T'.Hom T'' g) →
    h.IsCoarsening → k.IsCoarsening → (h.comp k).IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, h⟩, ⟨_, k⟩,
    ⟨⟨e, he⟩, hh⟩, ⟨⟨e', he'⟩, hk⟩ =>
    ⟨⟨e.trans e', fun z ↦ by simp only [Homeomorph.trans_apply, he, he']; rfl⟩,
      Hom.isCoarsening_comp h k hh hk⟩

/-- **Maps of mesh towers with inverses are mesh coarsenings.** -/
theorem Hom.isCoarsening_of_eqv : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} → {g : StratMap σ' σ} →
    (h : T.Hom T' f) → (k : T'.Hom T g) → (h.comp k).Eqv (Hom.id T) →
    (k.comp h).Eqv (Hom.id T') → h.IsCoarsening
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨c, h⟩, ⟨d, k⟩, ⟨e₁, e₂⟩, ⟨e₃, e₄⟩ =>
    ⟨⟨{ toFun := c.toFun, invFun := d.toFun, left_inv := e₁, right_inv := e₃,
        continuous_toFun := c.continuous, continuous_invFun := d.continuous }, fun _ ↦ rfl⟩,
      Hom.isCoarsening_of_eqv h k e₂ e₄⟩

variable {n m : ℕ} in
/-- The homeomorphism of flattened `0`-th stages over a homeomorphism of bases. -/
def stageZeroMap (M : MeshTower n σ) (M' : MeshTower m σ') (eB : B ≃ₜ B') :
    M.Stage 0 ≃ₜ M'.Stage 0 :=
  M.stageZeroHomeo.trans (eB.trans M'.stageZeroHomeo.symm)

variable {n m : ℕ} in
@[simp] lemma stageZeroMap_fst (M : MeshTower n σ) (M' : MeshTower m σ') (eB : B ≃ₜ B')
    (x : M.Stage 0) : (stageZeroMap M M' eB x).1.1 = eB x.1.1 := rfl

/-- The maps of flattened stages of a mesh coarsening. -/
def stageMapφ : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} → {σ : B → S} →
    {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (eB : B ≃ₜ B') →
    (h : M.Hom M' g) → h.IsCoarsening → ∀ k, k ≤ n → M.Stage k ≃ₜ M'.Stage k
  | 0, _, _, _, _, _, _, _, _, M, M', _, eB, _, _, 0, _ => stageZeroMap M M' eB
  | _ + 1, _, _, _, _, _, _, _, _, M, M', _, eB, _, _, 0, _ => stageZeroMap M M' eB
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, _, _, ⟨_, h⟩, hc, k + 1, hk =>
    (consHomeo F T k).symm.trans ((stageMapφ hc.1.choose h hc.2 k (by omega)).trans
      (consHomeo F' T' k))

lemma stageMapφ_zero {n : ℕ} {M : MeshTower n σ} {M' : MeshTower n σ'} {g : StratMap σ σ'}
    (eB : B ≃ₜ B') (h : M.Hom M' g) (hc : h.IsCoarsening) (hk : 0 ≤ n) :
    stageMapφ eB h hc 0 hk = stageZeroMap M M' eB := by
  cases n <;> rfl

lemma stageMapφ_succ {n : ℕ} {F : MeshFamily σ} {T : MeshTower n F.tot} {F' : MeshFamily σ'}
    {T' : MeshTower n F'.tot} {g : StratMap σ σ'} (eB : B ≃ₜ B')
    (c : MeshFamily.Hom F F' g) (h : T.Hom T' c.toStratMap)
    (hc : MeshTower.Hom.IsCoarsening (n := n + 1) (T := (⟨F, T⟩ : MeshTower (n + 1) σ))
      (T' := (⟨F', T'⟩ : MeshTower (n + 1) σ')) (f := g) ⟨c, h⟩)
    (k : ℕ) (hk : k + 1 ≤ n + 1) :
    stageMapφ (n := n + 1) (M := (⟨F, T⟩ : MeshTower (n + 1) σ))
      (M' := (⟨F', T'⟩ : MeshTower (n + 1) σ')) (g := g) eB ⟨c, h⟩ hc (k + 1) hk =
      (consHomeo F T k).symm.trans ((stageMapφ hc.1.choose h hc.2 k (by omega)).trans
        (consHomeo F' T' k)) := rfl

theorem stageMapφ_init : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (eB : B ≃ₜ B') →
    (∀ b, eB b = g.toFun b) → (h : M.Hom M' g) → (hc : h.IsCoarsening) →
    ∀ k (hk : k + 1 ≤ n) (x : M.Stage (k + 1)),
      (stageMapφ eB h hc (k + 1) hk x).init = stageMapφ eB h hc k (by omega) x.init
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k, hk, _ => absurd hk (by omega)
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, heB, ⟨c, h⟩, hc, 0, hk, x => by
    rw [stageMapφ_succ]
    simp only [stageMapφ_zero, Homeomorph.trans_apply]
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ i.elim0))
    change ((stageZeroMap T T' hc.1.choose ((consHomeo F T 0).symm x)).1.1 : F'.total).1.1 =
      eB x.1.1
    rw [stageZeroMap_fst, hc.1.choose_spec, c.fst, heB]
    rfl
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, heB, ⟨c, h⟩, hc, k + 1, hk, x => by
    rw [stageMapφ_succ, stageMapφ_succ]
    simp only [Homeomorph.trans_apply]
    rw [consHomeo_init, stageMapφ_init hc.1.choose hc.1.choose_spec h hc.2 k (by omega),
      consHomeo_symm_init]

theorem stageMapφ_mono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (eB : B ≃ₜ B') →
    (h : M.Hom M' g) → (hc : h.IsCoarsening) →
    ∀ k (hk : k + 1 ≤ n) (x y : M.Stage (k + 1)), x.init = y.init →
      x.1.2 (Fin.last k) ≤ y.1.2 (Fin.last k) →
      (stageMapφ eB h hc (k + 1) hk x).1.2 (Fin.last k) ≤
        (stageMapφ eB h hc (k + 1) hk y).1.2 (Fin.last k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k, hk, _, _, _, _ => absurd hk (by omega)
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, ⟨c, h⟩, hc, 0, hk, x, y, hxy,
    hle => by
    rw [stageMapφ_succ]
    simp only [Homeomorph.trans_apply]
    rw [stageMapφ_zero]
    change ((stageZeroMap T T' hc.1.choose _).1.1 : F'.total).1.2 ≤
      ((stageZeroMap T T' hc.1.choose _).1.1 : F'.total).1.2
    rw [stageZeroMap_fst, stageZeroMap_fst, hc.1.choose_spec, hc.1.choose_spec]
    refine c.mono _ _ (congrArg (fun z : Stage (n := _ + 1) (σ := _) ⟨F, T⟩ 0 ↦ z.1.1) hxy) ?_
    exact (by simpa only [Fin.last_zero] using hle : x.1.2 0 ≤ y.1.2 0)
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, ⟨c, h⟩, hc, k + 1, hk, x, y, hxy,
    hle => by
    rw [stageMapφ_succ]
    simp only [Homeomorph.trans_apply]
    have hi : ((consHomeo F T (k + 1)).symm x).init = ((consHomeo F T (k + 1)).symm y).init := by
      rw [consHomeo_symm_init, consHomeo_symm_init, hxy]
    have e : ∀ (z : Stage (n := _ + 1) (σ := _) ⟨F, T⟩ (k + 2)),
        ((consHomeo F T (k + 1)).symm z).1.2 (Fin.last k) = z.1.2 (Fin.last (k + 1)) :=
      fun z ↦ by
        change Fin.tail z.1.2 (Fin.last k) = _
        rw [Fin.tail, Fin.succ_last]
    have := stageMapφ_mono hc.1.choose h hc.2 k (by omega) _ _ hi (by rw [e, e]; exact hle)
    have e' : ∀ a : T'.Stage (k + 1),
        (consHomeo F' T' (k + 1) a).1.2 (Fin.last (k + 1)) = a.1.2 (Fin.last k) := fun a ↦ by
      change Fin.cons (α := fun _ ↦ ℝ) a.1.1.1.2 a.1.2 (Fin.last (k + 1)) = _
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [e', e']
    exact this

theorem stageMapφ_rel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (eB : B ≃ₜ B') →
    (∀ b, eB b = g.toFun b) → (h : M.Hom M' g) → (hc : h.IsCoarsening) →
    ∀ k (hk : k ≤ n) (x y : M.Stage k), M.Rel k x.1 y.1 →
      M'.Rel k (stageMapφ eB h hc k hk x).1 (stageMapφ eB h hc k hk y).1
  | _, _, _, _, σ, _, _, _, σ', M, M', g, eB, heB, h, hc, 0, hk, x, y, hr => by
    rw [stageMapφ_zero]
    refine (M'.rel_zero _ _).2 ?_
    change σ' (eB x.1.1) = σ' (eB y.1.1)
    rw [heB, heB, g.comm, g.comm, (M.rel_zero _ _).1 hr]
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k + 1, hk, _, _, _ => absurd hk (by omega)
  | _ + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, heB, ⟨c, h⟩, hc, k + 1, hk, x, y,
    ⟨_, _, hr⟩ => by
    rw [stageMapφ_succ]
    have := stageMapφ_rel hc.1.choose hc.1.choose_spec h hc.2 k (by omega)
      ((consHomeo F T k).symm x) ((consHomeo F T k).symm y) hr
    exact ⟨_, _, this⟩

theorem topFlat_topMap : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {M : MeshTower n σ} → {M' : MeshTower n σ'} → {g : StratMap σ σ'} → (eB : B ≃ₜ B') →
    (∀ b, eB b = g.toFun b) → (h : M.Hom M' g) → (hc : h.IsCoarsening) → (p : M.TopSp) →
    M'.topFlat (h.topMap.toFun p) = stageMapφ eB h hc n le_rfl (M.topFlat p)
  | 0, _, _, _, _, _, _, _, _, M, M', g, eB, heB, h, hc, p => by
    rw [stageMapφ_zero]
    exact Subtype.ext (Prod.ext (heB p).symm (Subsingleton.elim _ _))
  | n + 1, _, _, _, _, _, _, _, _, ⟨F, T⟩, ⟨F', T'⟩, g, eB, heB, ⟨c, h⟩, hc, p => by
    rw [stageMapφ_succ]
    change consHomeo F' T' n (T'.topFlat (h.topMap.toFun p)) =
      consHomeo F' T' n (stageMapφ hc.1.choose h hc.2 n _
        ((consHomeo F T n).symm (consHomeo F T n (T.topFlat p))))
    rw [Homeomorph.symm_apply_apply, topFlat_topMap hc.1.choose hc.1.choose_spec h hc.2 p]

/-- **The map of flattened stages of a mesh coarsening** over a homeomorphism of bases. -/
def stageMapOfHom {n : ℕ} {M : MeshTower n σ} {M' : MeshTower n σ'} {g : StratMap σ σ'}
    (eB : B ≃ₜ B') (heB : ∀ b, eB b = g.toFun b) (h : M.Hom M' g) (hc : h.IsCoarsening) :
    StageMap M M' g where
  φ := stageMapφ eB h hc
  base x := by rw [stageMapφ_zero, stageZeroMap_fst, heB]
  init := stageMapφ_init eB heB h hc
  mono := stageMapφ_mono eB h hc
  rel := stageMapφ_rel eB heB h hc

end MeshTower

end FCT.Mesh

/-! ### Framed homeomorphisms from mesh coarsenings -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

variable {n : ℕ} {Z W Y : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

namespace FramedHomeo

/-- **Composition of framed homeomorphisms** of projection closed supports. -/
def trans (hZ : FramedHomeo.ProjClosed Z) (E : FramedHomeo Z W) (E' : FramedHomeo W Y) :
    FramedHomeo Z Y where
  e k := (E.e k).trans (E'.e k)
  framed k hk z hz := by
    have h1 := E.framed k hk z hz
    have hw : Fin.init (E.e ⟨k + 1, by omega⟩ z).1 ∈ W ⟨k, by omega⟩ := by
      rw [h1]; exact (E.e ⟨k, by omega⟩ ⟨_, hz⟩).2
    simp only [Homeomorph.trans_apply]
    rw [E'.framed k hk _ hw]
    exact congrArg (fun w ↦ (E'.e ⟨k, by omega⟩ w).1)
      (Subtype.ext h1 : (⟨_, hw⟩ : W ⟨k, by omega⟩) = E.e ⟨k, by omega⟩ ⟨_, hz⟩)
  mono k hk z z' hi hlt := by
    have hz := hZ k hk z.1 z.2
    have hz' := hZ k hk z'.1 z'.2
    refine E'.mono k hk _ _ ?_ (E.mono k hk z z' hi hlt)
    change Fin.init (E.e ⟨k + 1, by omega⟩ z).1 = Fin.init (E.e ⟨k + 1, by omega⟩ z').1
    rw [E.framed k hk z hz, E.framed k hk z' hz']
    exact congrArg (fun w ↦ (E.e ⟨k, by omega⟩ w).1)
      (Subtype.ext hi : (⟨_, hz⟩ : Z ⟨k, by omega⟩) = ⟨_, hz'⟩)

end FramedHomeo

/-- **A map of flattened stages of `n`-meshes is a framed homeomorphism of their supports.** -/
def _root_.FCT.Mesh.MeshTower.StageMap.toFramed {M N : NMesh n}
    {g : StratMap pointStrat.{0, 0} pointStrat.{0, 0}} (Φ : StageMap M N g)
    (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) :
    FramedHomeo Z W where
  e k := (M.stageHomeo hM k).symm.trans ((Φ.φ k (by omega)).trans (N.stageHomeo hN k))
  framed k hk z hz := by
    have := congrArg (fun y : N.Stage k ↦ y.1.2)
      (Φ.init k hk ((M.stageHomeo hM ⟨k + 1, by omega⟩).symm z))
    exact this
  mono k hk z z' hi hlt := by
    set x := (M.stageHomeo hM ⟨k + 1, by omega⟩).symm z
    set x' := (M.stageHomeo hM ⟨k + 1, by omega⟩).symm z'
    have hxi : x.init = x'.init := Subtype.ext (Prod.ext rfl hi)
    have hle := Φ.mono k hk x x' hxi hlt.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hφi : (Φ.φ (k + 1) hk x).init = (Φ.φ (k + 1) hk x').init := by
      rw [Φ.init, Φ.init, hxi]
    have : Φ.φ (k + 1) hk x = Φ.φ (k + 1) hk x' := by
      refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)
      rw [← Fin.snoc_init_self (Φ.φ (k + 1) hk x).1.2,
        ← Fin.snoc_init_self (Φ.φ (k + 1) hk x').1.2]
      have h2 := congrArg (fun y : N.Stage k ↦ y.1.2) hφi
      simp only [Stage.init_val] at h2
      rw [h2]
      exact congrArg _ heq
    have hxx := (Φ.φ (k + 1) hk).injective this
    have : z = z' := by
      rw [← (M.stageHomeo hM ⟨k + 1, by omega⟩).apply_symm_apply z,
        ← (M.stageHomeo hM ⟨k + 1, by omega⟩).apply_symm_apply z']
      exact congrArg _ hxx
    exact absurd hlt (by rw [this]; exact lt_irrefl _)

/-- On top stages, the framed homeomorphism of a mesh coarsening is its top map. -/
lemma toFramed_stageMapOfHom_top {M N : NMesh n}
    {g : StratMap pointStrat.{0, 0} pointStrat.{0, 0}} (h : M.Hom N g) (hc : h.IsCoarsening)
    (hM : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hN : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), N.Mem k ((), v) ↔ v ∈ W k) (p : M.TopSp) :
    ((stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) h hc).toFramed hM hN).e (Fin.last n)
      (M.zHomeo hM p) = N.zHomeo hN (h.topMap.toFun p) := by
  change N.stageHomeo hN (Fin.last n) (stageMapφ (Homeomorph.refl _) h hc n _ (M.topFlat p)) =
    N.supHomeo hN (N.topFlat (h.topMap.toFun p))
  rw [topFlat_topMap (Homeomorph.refl _) (fun _ ↦ rfl) h hc p]
  rfl

variable {I : Type*} {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)]

/-- The cell of a point of the top total space, in the entrance path truss. -/
def cellOf (M : NMesh n) (hM : M.HasEntrBundles) (p : M.TopSp) : (ETrsGen M hM).top :=
  (topIso M hM).symm (FPos.of M.topStrat p)

/-- **`ETrs` of a map of meshes carries cells to cells.** -/
lemma map_top_cellOf {M M' : NMesh n} (hM : M.HasEntrBundles) (hM' : M'.HasEntrBundles)
    {g : StratMap pointStrat.{0, 0} pointStrat.{0, 0}} (h : M.Hom M' g) (p : M.TopSp) :
    (ETrsGen.map hM hM' h).top (cellOf M hM p) = cellOf M' hM' (h.topMap.toFun p) := by
  apply (topIso M' hM').injective
  rw [topIso_top_map]
  unfold cellOf
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact Subtype.ext (h.topMap.comm p).symm

/-- The label of the cell of a point is the stratum of the point. -/
lemma strLabel_cellOf (M : NMesh n) (hM : M.HasEntrBundles) (hR : M.Refines Z f)
    (z : Z (Fin.last n)) :
    M.strLabel hM hR (cellOf M hM ((M.zHomeo hR.supp).symm z)) = FPos.of f z := by
  change refineMap (M.zHomeo hR.supp) (M.zHomeo hR.supp).continuous hR.strat
    (topIso M hM ((topIso M hM).symm _)) = _
  rw [OrderIso.apply_symm_apply, refineMap_of, Homeomorph.apply_symm_apply]

end NMesh

end FCT.Mesh

/-! ### Two meshes coarsening to the same truss -/

namespace FCT.Mesh

open FCT.Truss MeshTower

namespace NMesh

/-- The base of the entrance path truss of an `n`-mesh goes to the point. -/
def ptI : PartOrd.of (FPos pointStrat.{0, 0}) →o PUnit.{1} :=
  ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩

/-- The point goes to the base of the entrance path truss of an `n`-mesh. -/
def ptR : PUnit.{1} →o PartOrd.of (FPos pointStrat.{0, 0}) :=
  ⟨fun _ ↦ default, fun _ _ _ ↦ le_rfl⟩

lemma ptR_ptI (x : PartOrd.of (FPos pointStrat.{0, 0})) : ptR (ptI x) = x :=
  Subsingleton.elim _ _

lemma range_ptI : range ptI = univ :=
  eq_univ_of_forall fun _ ↦ ⟨default, rfl⟩

/-- The point model of the point, as a partial cellular model of the base of the entrance path
truss of an `n`-mesh. -/
def ptPCell : PCellModel pointStrat.{0, 0} PUnit.{1} (range ptI) where
  φ := pointModel.{0, 0, 0}.toPCell.φ
  isEmbedding := pointModel.{0, 0, 0}.toPCell.isEmbedding
  range_eq := by
    rw [pointModel.{0, 0, 0}.toPCell.range_eq, range_ptI]
    exact congrArg _ (eq_univ_of_forall fun x ↦ ⟨x, rfl⟩)
  ι := pointModel.{0, 0, 0}.toPCell.ι
  injOn _ _ _ _ _ := Subsingleton.elim _ _
  label := pointModel.{0, 0, 0}.toPCell.label

lemma ptPCell_crsCompat :
    ptPCell.CrsCompat ptPCell (CrsMap.refl pointStrat.{0, 0}) OrderHom.id where
  leastVertex_apply _ := rfl
  lab_ι _ _ := rfl

lemma isLowerSet_range_ptI : IsLowerSet (range ptI) := by
  rw [range_ptI]; exact isLowerSet_univ

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type*}
  {f : Z (Fin.last n) → I} [Fact (IsEntrAntisymm f)] {I' : Type*} {g : W (Fin.last n) → I'}
  [Fact (IsEntrAntisymm g)]

section RealMsh

variable {n : ℕ} {P : Type*} [Category P] (N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P)

/-- The classifying mesh of the tower of `N`. -/
abbrev realMsh : NMesh n := CMshGenAux N.tower.toTower ptI ptR ptR_ptI ptPCell

/-- Its stagewise supports. -/
def realSupp : ∀ k : Fin (n + 1), Set (Fin k → ℝ) := fun k ↦ {v | (realMsh N).Mem k ((), v)}

lemma realSupp_iff (k : Fin (n + 1)) (v : Fin k → ℝ) :
    (realMsh N).Mem k ((), v) ↔ v ∈ realSupp N k := Iff.rfl

lemma hasEntrBundles_realMsh : (realMsh N).HasEntrBundles :=
  hasEntrBundles_CMshGenAux N.tower.toTower ptI ptR ptR_ptI ptPCell

end RealMsh

/-- **Two refining meshes coarsening to the same stratified truss have framed homeomorphic
stratifications** (DD arXiv:2112.14700, Thm 5.4, from trusses to stratifications).  Let `M₁`
refine `f` and `M₂` refine `g`, and let `ETrs (M₁, f)`, relabelled along `ψ : FPos f ≃o FPos g`,
and `ETrs (M₂, g)` have endpoint-preserving label-preserving coarsenings to the same stratified
truss `N`.  Then a framed homeomorphism `E : Z ≅ W` carries the stratum of `z` to the stratum
`ψ` assigns to it.

Hypotheses: the meshes are bundle towers with singular limits, their entrance path trusses and
`N` have monotone regular ends below the top.  The proof realizes the two coarsenings by mesh
coarsenings to the classifying mesh of `N` (DD arXiv Constr 4.125, `CrsMshGenAux`), after
identifying each mesh with the classifying mesh of its entrance path truss (DD arXiv Prop 4.83,
`exists_iso_CMshGenAux`); mesh coarsenings are framed homeomorphisms of supports. -/
theorem exists_framedHomeo_of_coarsenings {M₁ : NMesh n} (hB₁ : M₁.IsBundleTower)
    (hL₁ : M₁.HasSingularLimits) (hΦ₁ : M₁.HasEntrBundles) (hR₁ : M₁.Refines Z f)
    (hE₁ : (ETrsGen M₁ hΦ₁).RegEndsMono) {M₂ : NMesh n} (hB₂ : M₂.IsBundleTower)
    (hL₂ : M₂.HasSingularLimits) (hΦ₂ : M₂.HasEntrBundles) (hR₂ : M₂.Refines W g)
    (hE₂ : (ETrsGen M₂ hΦ₂).RegEndsMono)
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN : N.tower.toTower.RegEndsMono) (ψ : FPos f ≃o FPos g)
    (c₁ : LSTower.Coarsening ((M₁.strTruss hΦ₁ hR₁).mapLabel ψ.monotone.functor) N)
    (hc₁ : c₁.IsEP) (c₂ : LSTower.Coarsening (M₂.strTruss hΦ₂ hR₂) N) (hc₂ : c₂.IsEP) :
    ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨d₁, hd₁c, hd₁e, hd₁t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen M₁ hΦ₁) N.tower c₁.toFun hc₁
  obtain ⟨d₂, hd₂c, hd₂e, hd₂t⟩ :=
    Tower.exists_hom_of_isEPCoarsening (ETrsGen M₂ hΦ₂) N.tower c₂.toFun hc₂
  have e₀ : ∀ {α β : FPos pointStrat.{0, 0} ≃o PartOrd.of (FPos pointStrat.{0, 0})}, α = β :=
    DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _
  have hΦV := hasEntrBundles_realMsh N
  have hΦV₁ := hasEntrBundles_CMshGenAux (ETrsGen M₁ hΦ₁) ptI ptR ptR_ptI ptPCell
  have hΦV₂ := hasEntrBundles_CMshGenAux (ETrsGen M₂ hΦ₂) ptI ptR ptR_ptI ptPCell
  obtain ⟨k₁, k₁', hk₁, hk₁', nk₁, -⟩ := exists_iso_CMshGenAux M₁ hB₁ hL₁ hΦ₁ (ETrsGen M₁ hΦ₁)
    hE₁ ptI ptR ptR_ptI (fun _ ↦ isLowerSet_range_ptI) ptPCell (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl _).cast e₀) hΦV₁
  obtain ⟨k₂, k₂', hk₂, hk₂', nk₂, -⟩ := exists_iso_CMshGenAux M₂ hB₂ hL₂ hΦ₂ (ETrsGen M₂ hΦ₂)
    hE₂ ptI ptR ptR_ptI (fun _ ↦ isLowerSet_range_ptI) ptPCell (StratHomeo.refl pointStrat)
    ((Tower.Iso.refl _).cast e₀) hΦV₂
  let r₁ := CrsMshGenAux d₁ hd₁c hd₁e hN ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
  let r₂ := CrsMshGenAux d₂ hd₂c hd₂e hN ptR_ptI ptR_ptI (β := OrderHom.id) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
  have nr₁ := isNatSq_etrsCrsMshGenAux d₁ hd₁c hd₁e hN ptR_ptI ptR_ptI (β := OrderHom.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
    hΦV₁ hΦV
  have nr₂ := isNatSq_etrsCrsMshGenAux d₂ hd₂c hd₂e hN ptR_ptI ptR_ptI (β := OrderHom.id)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ ↦ isLowerSet_range_ptI) ptPCell_crsCompat
    hΦV₂ hΦV
  have hh₁ : (k₁.comp r₁).IsCoarsening := Hom.isCoarsening_comp _ _
    (Hom.isCoarsening_of_eqv k₁ k₁' hk₁ hk₁') (isCoarsening_CrsMshGenAux _ _ _ _ _ _ _ _ _ _ _)
  have hh₂ : (k₂.comp r₂).IsCoarsening := Hom.isCoarsening_comp _ _
    (Hom.isCoarsening_of_eqv k₂ k₂' hk₂ hk₂') (isCoarsening_CrsMshGenAux _ _ _ _ _ _ _ _ _ _ _)
  have hV := realSupp_iff N
  set E₁ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₁).toFramed hR₁.supp hV
  set E₂ := (stageMapOfHom (Homeomorph.refl _) (fun _ ↦ rfl) _ hh₂).toFramed hR₂.supp hV
  refine ⟨FramedHomeo.trans (projClosed_of_mem hR₁.supp) E₁
    (E₂.symm (projClosed_of_mem hR₂.supp)), fun z ↦ ?_⟩
  set w := (E₂.e (Fin.last n)).symm (E₁.e (Fin.last n) z)
  change FPos.of g w = _
  set p₁ := (M₁.zHomeo hR₁.supp).symm z
  set p₂ := (M₂.zHomeo hR₂.supp).symm w
  have hz := toFramed_stageMapOfHom_top _ hh₁ hR₁.supp hV p₁
  have hw := toFramed_stageMapOfHom_top _ hh₂ hR₂.supp hV p₂
  have hpp : (k₁.comp r₁).topMap.toFun p₁ = (k₂.comp r₂).topMap.toFun p₂ := by
    have h1 : E₁.e _ (M₁.zHomeo hR₁.supp p₁) = E₂.e _ (M₂.zHomeo hR₂.supp p₂) := by
      simp only [p₁, p₂, w, Homeomorph.apply_symm_apply]
    exact (NMesh.zHomeo _ hV).injective (hz.symm.trans (h1.trans hw))
  set G := etrsCMshGenAuxIso N.tower.toTower ptI ptR ptR_ptI ptPCell
  have key : ∀ {M : NMesh n} (hΦ : M.HasEntrBundles) (hΦ' : (CMshGenAux (ETrsGen M hΦ) ptI ptR
      ptR_ptI ptPCell).HasEntrBundles) (k : M.Hom _ (StratHomeo.refl pointStrat).toStratMap)
      (r : (CMshGenAux (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell).Hom (realMsh N)
        (CrsMap.refl pointStrat.{0, 0}).toStratMap)
      (d : (ETrsGen M hΦ).Hom N.tower.toTower OrderHom.id),
      Tower.Hom.IsNatSq (ETrsGen.map hΦ hΦ' k) ((Tower.Iso.refl _).cast (α' :=
        (StratHomeo.refl pointStrat).fposIso.trans (baseIso ptR_ptI ptPCell)) e₀)
        (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell) (Tower.Hom.id _) →
      Tower.Hom.IsNatSq (ETrsGen.map hΦ' hΦV r)
        (etrsCMshGenAuxIso (ETrsGen M hΦ) ptI ptR ptR_ptI ptPCell) G d →
      ∀ p, G.topIso (cellOf (realMsh N) hΦV ((k.comp r).topMap.toFun p)) =
        d.top (cellOf M hΦ p) := by
    intro M hΦ hΦ' k r d nk nr p
    rw [← map_top_cellOf hΦ hΦV]
    have e1 : (ETrsGen.map hΦ hΦV (k.comp r)).top (cellOf M hΦ p) =
        (ETrsGen.map hΦ' hΦV r).top ((ETrsGen.map hΦ hΦ' k).top (cellOf M hΦ p)) :=
      (congrArg (fun h ↦ Tower.Hom.top h (cellOf M hΦ p))
        (ETrsGen.map_comp hΦ hΦ' hΦV k r)).trans (Tower.Hom.top_comp_apply _ _ _)
    rw [e1, Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nr,
      Tower.Hom.IsNatSq.top (fun _ ↦ Subsingleton.elim (α := FPos pointStrat.{0, 0}) _ _) nk,
      Tower.Hom.top_id_apply,
      Tower.Iso.topIso_cast, Tower.Iso.topIso_refl]
  have hdd : d₁.top (cellOf M₁ hΦ₁ p₁) = d₂.top (cellOf M₂ hΦ₂ p₂) := by
    rw [← key hΦ₁ hΦV₁ k₁ r₁ d₁ nk₁ nr₁, ← key hΦ₂ hΦV₂ k₂ r₂ d₂ nk₂ nr₂, hpp]
  have hcc : c₁.toFun (cellOf M₁ hΦ₁ p₁) = c₂.toFun (cellOf M₂ hΦ₂ p₂) :=
    eq_of_heq (((hd₁t _).symm.trans (heq_of_eq hdd)).trans (hd₂t _))
  have l₁ := Functor.congr_obj c₁.label (cellOf M₁ hΦ₁ p₁)
  have l₂ := Functor.congr_obj c₂.label (cellOf M₂ hΦ₂ p₂)
  change N.label.obj (c₁.toFun _) = ψ (M₁.strLabel hΦ₁ hR₁ _) at l₁
  change N.label.obj (c₂.toFun _) = M₂.strLabel hΦ₂ hR₂ _ at l₂
  rw [← strLabel_cellOf M₂ hΦ₂ hR₂ w, ← strLabel_cellOf M₁ hΦ₁ hR₁ z, ← l₂, ← l₁, hcc]

/-- The entrance path truss of a refining mesh coarsening to `N`, with open source: `N` is open. -/
lemma isOpen_of_coarsening {M : NMesh n} (hMo : M.IsOpenTower) (hΦ : M.HasEntrBundles)
    {P : Type*} [Category P] {lab : (ETrsGen M hΦ).top ⥤ P}
    {N : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n P}
    (c : LSTower.Coarsening (LTower.snocEquiv n _ _ ⟨ETrsGen M hΦ, lab⟩) N) (hc : c.IsEP) :
    N.tower.toTower.IsOpen := by
  obtain ⟨d, hd, -, -⟩ := Tower.exists_hom_of_isEPCoarsening (ETrsGen M hΦ) N.tower c.toFun hc
  exact Tower.Hom.isOpen_of_isCoarsening d hd Function.surjective_id (isOpen_ETrsGen M hMo hΦ)

/-- Points in the same stratum. -/
lemma eq_iff_of_fpos (E : FramedHomeo Z W) (ψ : FPos f ≃o FPos g)
    (hE : ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z)) (z z' : Z (Fin.last n)) :
    f z = f z' ↔ g (E.e _ z) = g (E.e _ z') := by
  have h : ∀ z z', g (E.e _ z) = g (E.e _ z') ↔ FPos.of f z = FPos.of f z' := fun z z' ↦ by
    rw [← ψ.injective.eq_iff, ← hE, ← hE]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [h]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- **Normalized stratified trusses related by an endpoint-preserving coarsening come from framed
stratified homeomorphic stratifications** (DD arXiv:2112.14700, Thm 5.4, from trusses to
stratifications): if a normalized stratified truss `N₁` of `f`, relabelled along
`ψ : FPos f ≃o FPos g`, has an endpoint-preserving coarsening (for instance an isomorphism) to a
normalized stratified truss `N₂` of `g`, then a framed homeomorphism `Z ≅ W` carries each stratum
`s` of `f` to the stratum `ψ s` of `g`.

Hypotheses: the refining meshes witnessing `N₁` and `N₂` have singular limits and entrance path
trusses with monotone regular ends below the top, and so does the tower of `N₂`. -/
theorem IsNormalizedOf.exists_framedHomeo {o : Prop}
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (hL : ∀ M : NMesh n, M.IsBundleTower → (o → M.IsOpenTower) → M.HasSingularLimits)
    (hE : ∀ (M : NMesh n) (hΦ : M.HasEntrBundles), M.IsBundleTower → (o → M.IsOpenTower) →
      (ETrsGen M hΦ).RegEndsMono)
    (hreg : N₂.tower.toTower.RegEndsMono) (ψ : FPos f ≃o FPos g)
    (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂) (hI : I.IsEP) :
    ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨-, -, M₁, hΦ₁, hR₁, hB₁, hO₁, c₁, hc₁⟩ := hN₁
  obtain ⟨-, -, M₂, hΦ₂, hR₂, hB₂, hO₂, c₂, hc₂⟩ := hN₂
  exact exists_framedHomeo_of_coarsenings hB₁ (hL M₁ hB₁ hO₁) hΦ₁ hR₁ (hE M₁ hΦ₁ hB₁ hO₁) hB₂
    (hL M₂ hB₂ hO₂) hΦ₂ hR₂ (hE M₂ hΦ₂ hB₂ hO₂) hreg ψ ((c₁.mapLabel _).comp I)
    ((show (c₁.mapLabel ψ.monotone.functor).IsEP from hc₁).comp hI) c₂
    hc₂

/-- **The converse of the classification for open meshes** (DD arXiv:2112.14700, Thm 5.4, from
trusses to stratifications, open case, every `n`): if normalized stratified trusses of `f` and
`g` with respect to open refining meshes are isomorphic after relabelling along
`ψ : FPos f ≃o FPos g`, then a framed homeomorphism `Z ≅ W` carries each stratum `s` of `f` to
the stratum `ψ s` of `g`. -/
theorem IsNormalizedOf.exists_framedHomeo_open
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf True Z f N₁) (hN₂ : IsNormalizedOf True W g N₂)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) := by
  obtain ⟨-, -, M₂, hΦ₂, hR₂, -, hO₂, c₂, hc₂⟩ := id hN₂
  exact hN₁.exists_framedHomeo hN₂ (fun M _ hO ↦ hasSingularLimits_of_isOpenTower M (hO trivial))
    (fun M hΦ _ hO ↦ Tower.regEndsMono_of_isOpen _ (isOpen_ETrsGen M (hO trivial) hΦ))
    (Tower.regEndsMono_of_isOpen _ (isOpen_of_coarsening (hO₂ trivial) hΦ₂ c₂ hc₂)) ψ I hI

/-- **The converse of the classification in dimension at most two** (DD arXiv:2112.14700,
Thm 5.4, from trusses to stratifications, any end types, `n ≤ 2`). -/
theorem IsNormalizedOf.exists_framedHomeo_of_le_two (hn : n ≤ 2) {o : Prop}
    {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf o Z f N₁) (hN₂ : IsNormalizedOf o W g N₂)
    (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂)
    (hI : I.IsEP) : ∃ E : FramedHomeo Z W, ∀ z, FPos.of g (E.e _ z) = ψ (FPos.of f z) :=
  haveI : Subsingleton (PartOrd.of (FPos pointStrat.{0, 0})) :=
    inferInstanceAs (Subsingleton (FPos pointStrat.{0, 0}))
  hN₁.exists_framedHomeo hN₂ (fun M hB _ ↦ hasSingularLimits_of_le_three M (by omega) hB)
    (fun _ _ _ _ ↦ Tower.regEndsMono_of_le_two _ hn) (Tower.regEndsMono_of_le_two _ hn) ψ I hI

/-- **Normalized stratified trusses classify flat framed stratifications, open case**
(DD arXiv:2112.14700, Thm 5.4, both directions, every `n`): for normalized stratified trusses
`N₁` of `f` and `N₂` of `g` with respect to open refining meshes, there is a framed homeomorphism
`Z ≅ W` carrying the strata of `f` to the strata of `g` if and only if `N₁` and `N₂` are
isomorphic after relabelling along an isomorphism of entrance path posets. -/
theorem classify_iff_open {N₁ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos f)}
    {N₂ : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) n (FPos g)}
    (hN₁ : IsNormalizedOf True Z f N₁) (hN₂ : IsNormalizedOf True W g N₂) :
    (∃ E : FramedHomeo Z W, ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z')) ↔
      ∃ (ψ : FPos f ≃o FPos g) (I : LSTower.Coarsening (N₁.mapLabel ψ.monotone.functor) N₂),
        I.IsIso := by
  constructor
  · rintro ⟨E, hfg⟩
    obtain ⟨I, hI, -⟩ := classify_iso_open hN₁ hN₂ E hfg
    exact ⟨_, I, hI⟩
  · rintro ⟨ψ, I, hI⟩
    obtain ⟨E, hE⟩ := hN₁.exists_framedHomeo_open hN₂ ψ I hI.isEP
    exact ⟨E, eq_iff_of_fpos E ψ hE⟩

end NMesh

end FCT.Mesh

/-! ### Checks -/

namespace FCT.Mesh.NMesh.Tests

open FCT.Mesh FCT.Truss

/-- Normalized stratified trusses of the point are isomorphic, so the converse returns a framed
homeomorphism of the point. -/
example (N N' : LSTower (PartOrd.of (FPos pointStrat.{0, 0})) 0 (FPos ptf))
    (hN : IsNormalizedOf True ptZ ptf N) (hN' : IsNormalizedOf True ptZ ptf N') :
    ∃ E : FramedHomeo ptZ ptZ, ∀ z z', ptf z = ptf z' ↔ ptf (E.e _ z) = ptf (E.e _ z') :=
  (classify_iff_open hN hN').2 (by
    obtain ⟨h, hh, -⟩ := hN.unique_open hN'
    exact ⟨OrderIso.refl _, h, hh⟩)

end FCT.Mesh.NMesh.Tests
