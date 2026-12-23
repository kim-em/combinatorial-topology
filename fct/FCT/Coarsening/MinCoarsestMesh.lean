module

public import FCT.Coarsening.OpenJoin

/-!
# Minimal coarsest refining open `n`-meshes

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), canonical meshes of embedded
stratifications: minimal coarsest refining meshes of a stratified subset `(W, g)` of `ℝ^n`, their
existence, and their uniqueness once the support is fixed; `docs/ReferenceResults.md` row DD10.
`FCT.Coarsening.MinCoarsest` treats `n = 1` in full, with uniqueness of the cuts.

An open `n`-mesh `M` *refines* `(W, g)` (`NMesh.RefinesEmb`) when its top stage contains `W` and
every stratum of `g` is a union of top strata of `M`.  It is *minimal coarsest*
(`NMesh.IsMinCoarsest`) when it refines `(W, g)`, no refining open `n`-mesh with the same stages
is a strict coarsening of it, and it has no proper union of strata (at every stage) carrying a
refining open `n`-mesh with the same strata.

## Main declarations

* `NMesh.stageSupp`, `NMesh.strataCount`: the stages of an `n`-mesh and its total number of
  strata.
* `NMesh.strataCount_lt_of_coarsens`, `NMesh.strataCount_lt_of_shrink`: strict coarsenings and
  proper unions of strata with the same strata have fewer strata in total.
* **`NMesh.exists_isMinCoarsest`**: a stratified subset with a refining open `n`-mesh has a minimal
  coarsest one, namely any refining open `n`-mesh with the fewest strata in total.
* `NMesh.refiningEmbMeshes`, **`NMesh.exists_coarsest_refinesEmb`**: on a fixed support, the
  refining open `n`-meshes have a coarsest one (by join stability of open meshes).
* **`NMesh.IsMinCoarsest.isCoarsest`**: a minimal coarsest refining mesh is the coarsest refining
  open mesh of its own support.
* **`NMesh.IsMinCoarsest.rel_iff`**: two minimal coarsest refining meshes with the same stages
  have the same strata at every stage.

Uniqueness up to mesh isomorphism for different supports is not proved.
-/

@[expose] public section

noncomputable section

open Set Relation

namespace FCT.Mesh

namespace NMesh

open MeshTower

variable {n : ℕ}

/-! ### Strata counts -/

/-- The stages of an `n`-mesh, as subsets of `ℝ^k`. -/
def stageSupp (M : NMesh n) (k : Fin (n + 1)) : Set (Fin k → ℝ) := {v | M.Mem k ((), v)}

/-- The total number of strata of all stages of an `n`-mesh. -/
def strataCount (M : NMesh n) : ℕ :=
  totalCard fun k : Fin (n + 1) ↦ M.stageSetoid k (M.stageSupp k)

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- A comparison of stage partitions is a comparison of stage strata. -/
lemma rel_of_stageSetoid_le {M M' : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ Z k)
    (k : Fin (n + 1)) (h : M.stageSetoid k (Z k) ≤ M'.stageSetoid k (Z k))
    (x y : PUnit.{1} × (Fin k → ℝ)) (hxy : M.Rel k x y) : M'.Rel k x y := by
  have hx : x.2 ∈ Z k := (hMZ k x.2).1 hxy.mem.1
  have hy : y.2 ∈ Z k := (hMZ k y.2).1 hxy.mem.2
  rcases Setoid.le_def.1 h (x := ⟨x.2, hx⟩) (y := ⟨y.2, hy⟩) (Or.inr hxy) with he | he
  · have he : x = y := Prod.ext rfl (congrArg Subtype.val he)
    subst he
    exact Rel.refl ((hM'Z k x.2).2 hx)
  · exact he

/-- Comparing stage partitions is comparing stage strata. -/
lemma stageSetoid_le_iff {M M' : NMesh n}
    (hMZ : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k)
    (hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ Z k) :
    (∀ k : Fin (n + 1), M.stageSetoid k (Z k) ≤ M'.stageSetoid k (Z k)) ↔
      ∀ k x y, M.Rel k x y → M'.Rel k x y := by
  constructor
  · intro h k x y hxy
    have hk : k < n + 1 := Nat.lt_succ_of_le hxy.mem.1.le
    exact rel_of_stageSetoid_le hMZ hM'Z ⟨k, hk⟩ (h _) x y hxy
  · intro h k
    exact Setoid.le_def.2 fun {_ _} hab ↦ hab.imp_right (h _ _ _)

lemma finite_stageSupp (M : NMesh n) (k : Fin (n + 1)) :
    Finite (Quotient (M.stageSetoid k (M.stageSupp k))) :=
  finite_stageSetoid (Z := M.stageSupp) (fun _ _ ↦ Iff.rfl) k

/-- **Strict coarsenings have fewer strata.** -/
theorem strataCount_lt_of_coarsens {M M' : NMesh n} (hmem : ∀ k x, M'.Mem k x ↔ M.Mem k x)
    (hle : ∀ k x y, M.Rel k x y → M'.Rel k x y) {k : ℕ} {x y : PUnit.{1} × (Fin k → ℝ)}
    (hxy : M'.Rel k x y) (hn : ¬ M.Rel k x y) : strataCount M' < strataCount M := by
  have hs : M'.stageSupp = M.stageSupp := funext fun k ↦ Set.ext fun v ↦ hmem k ((), v)
  unfold strataCount
  rw [hs]
  have hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ M.stageSupp k :=
    fun k v ↦ hmem k ((), v)
  have hle' := (stageSetoid_le_iff (fun _ _ ↦ Iff.rfl) hM'Z).2 hle
  have hk : k < n + 1 := Nat.lt_succ_of_le hxy.mem.1.le
  refine totalCard_lt_of_lt (finite_stageSupp M) (Pi.lt_def.2 ⟨hle', ⟨k, hk⟩,
    lt_of_le_of_ne (hle' _) fun he ↦ hn ?_⟩)
  exact rel_of_stageSetoid_le hM'Z (fun _ _ ↦ Iff.rfl) ⟨k, hk⟩ he.ge x y hxy

/-- The cardinality of a finite type is at most that of a finite type it injects into, and
strictly less if the injection misses a point. -/
lemma natCard_lt_of_injective {α β : Type*} [Finite β] {f : α → β} (hf : Function.Injective f)
    {b : β} (hb : b ∉ range f) : Nat.card α < Nat.card β := by
  have := Finite.of_injective f hf
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hb

lemma natCard_le_of_injective {α β : Type*} [Finite β] {f : α → β}
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have := Finite.of_injective f hf
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/-- **Proper unions of strata with the same strata have fewer strata.** -/
theorem strataCount_lt_of_shrink {M M' : NMesh n} (hsub : ∀ k x, M'.Mem k x → M.Mem k x)
    (hsat : ∀ k x y, M'.Mem k x → M.Rel k x y → M'.Mem k y)
    (hrel : ∀ k x y, M'.Mem k x → M'.Mem k y → (M'.Rel k x y ↔ M.Rel k x y))
    {k : ℕ} {x : PUnit.{1} × (Fin k → ℝ)} (hx : M.Mem k x) (hx' : ¬ M'.Mem k x) :
    strataCount M' < strataCount M := by
  have hk : k < n + 1 := Nat.lt_succ_of_le hx.le
  -- the inclusion of stage partitions
  let ι : ∀ j : Fin (n + 1), Quotient (M'.stageSetoid j (M'.stageSupp j)) →
      Quotient (M.stageSetoid j (M.stageSupp j)) := fun j ↦
    Quotient.map (fun v ↦ ⟨v.1, hsub j ((), v.1) v.2⟩) fun a b hab ↦
      hab.imp (fun h ↦ by rw [h]) ((hrel j _ _ a.2 b.2).1)
  have hinj : ∀ j, Function.Injective (ι j) := by
    intro j a b hab
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        obtain h | h := Quotient.exact hab
        · have h : a.1 = b.1 := congrArg (fun v : M.stageSupp j ↦ (v : Fin j → ℝ)) h
          exact Or.inl (Subtype.ext h)
        · exact Or.inr ((hrel j _ _ a.2 b.2).2 h)
  unfold strataCount totalCard
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
  · have := finite_stageSupp M j
    exact natCard_le_of_injective (hinj j)
  · have := finite_stageSupp M ⟨k, hk⟩
    refine natCard_lt_of_injective (hinj _) (b := Quotient.mk _ ⟨x.2, hx⟩) ?_
    rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn with
    | h a =>
      rcases Quotient.exact ha with h | h
      · have h : a.1 = x.2 := congrArg (fun v : M.stageSupp ⟨k, hk⟩ ↦ (v : Fin k → ℝ)) h
        have hm : M'.Mem k ((), x.2) := h ▸ a.2
        exact hx' hm
      · exact hx' (hsat k _ _ a.2 h)

/-! ### Refining stratified subsets of `ℝ^n` -/

variable {W : Set (Fin n → ℝ)} {I : Type*} (g : W → I)

/-- **An open `n`-mesh refines the stratified subset `(W, g)`**: its top stage contains `W`, and
each stratum of `g` is a union of top strata of the mesh. -/
def RefinesEmb (M : NMesh n) : Prop :=
  M.IsOpenTower ∧ (∀ w ∈ W, M.Mem n ((), w)) ∧
    ∀ w : W, ∀ y, M.Rel n ((), y) ((), w.1) → ∃ h : y ∈ W, g ⟨y, h⟩ = g w

/-- **Minimal coarsest refining `n`-meshes**: refining open `n`-meshes that no refining open
`n`-mesh with the same stages strictly coarsens, and that have no proper union of strata (at
every stage) which carries a refining open `n`-mesh with the same strata. -/
def IsMinCoarsest (M : NMesh n) : Prop :=
  RefinesEmb g M ∧
    (∀ M' : NMesh n, RefinesEmb g M' → (∀ k x, M'.Mem k x ↔ M.Mem k x) →
      (∀ k x y, M.Rel k x y → M'.Rel k x y) → ∀ k x y, M'.Rel k x y → M.Rel k x y) ∧
    (∀ M' : NMesh n, RefinesEmb g M' → (∀ k x, M'.Mem k x → M.Mem k x) →
      (∀ k x y, M'.Mem k x → M.Rel k x y → M'.Mem k y) →
      (∀ k x y, M'.Mem k x → M'.Mem k y → (M'.Rel k x y ↔ M.Rel k x y)) →
      ∀ k x, M.Mem k x → M'.Mem k x)

variable {g}

/-- **Existence of minimal coarsest refining meshes** (DD arXiv:2112.14700, canonical meshes of
embedded stratifications, existence): a stratified subset of `ℝ^n` with a refining open `n`-mesh
has a minimal coarsest one, namely any refining open `n`-mesh with the fewest strata in total. -/
theorem exists_isMinCoarsest (hne : ∃ M : NMesh n, RefinesEmb g M) :
    ∃ M : NMesh n, IsMinCoarsest g M := by
  classical
  have hex : ∃ c, ∃ M : NMesh n, RefinesEmb g M ∧ strataCount M = c :=
    let ⟨M, hM⟩ := hne
    ⟨_, M, hM, rfl⟩
  obtain ⟨M, hM, hc⟩ := Nat.find_spec hex
  have hmin : ∀ M', RefinesEmb g M' → strataCount M ≤ strataCount M' := fun M' hM' ↦
    hc ▸ Nat.find_min' hex ⟨M', hM', rfl⟩
  refine ⟨M, hM, fun M' hM' hmem hle ↦ ?_, fun M' hM' hsub hsat hrel ↦ ?_⟩
  · intro k x y hxy
    by_contra hn
    exact absurd (hmin M' hM') (not_le.2 (strataCount_lt_of_coarsens hmem hle hxy hn))
  · intro k x hx
    by_contra hn
    exact absurd (hmin M' hM') (not_le.2 (strataCount_lt_of_shrink hsub hsat hrel hx hn))

/-! ### Minimal coarsest meshes with a given support -/

variable (g) in
/-- The towers of partitions of the stages `Z` given by the open `n`-meshes with support `Z`
refining `(W, g)`. -/
def refiningEmbMeshes (Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)) :
    Set (∀ k : Fin (n + 1), Setoid (Z k)) :=
  {r | ∃ M : NMesh n, RefinesEmb g M ∧
    (∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ Z k) ∧
    ∀ k, r k = M.stageSetoid k (Z k)}

/-- **Mesh joins of refining meshes refine**: the strata generated by two meshes refining
`(W, g)` keep the strata of `g`. -/
theorem refinesEmb_of_isJoinTower {M M' J : NMesh n} (hM : RefinesEmb g M)
    (hM' : RefinesEmb g M') (hJO : J.IsOpenTower) (hj : IsJoinTower M M' J) :
    RefinesEmb g J := by
  refine ⟨hJO, fun w hw ↦ (hj.mem n _).2 (hM.2.1 w hw), fun w y hy ↦ ?_⟩
  have h := (hj.rel n _ _ ((hj.mem n _).1 hy.mem.1) ((hj.mem n _).1 hy.mem.2)).1 hy
  let P : PUnit.{1} × (Fin n → ℝ) → Prop := fun a ↦ ∃ h : a.2 ∈ W, g ⟨a.2, h⟩ = g w
  have step : ∀ {N : NMesh n}, RefinesEmb g N → ∀ a b, N.Rel n a b → P b → P a := by
    rintro N hN a b hab ⟨hb, hgb⟩
    obtain ⟨ha, hga⟩ := hN.2.2 ⟨b.2, hb⟩ a.2 hab
    exact ⟨ha, hga.trans hgb⟩
  have key : ∀ a b, EqvGen (fun a b ↦ M.Rel n a b ∨ M'.Rel n a b) a b → (P a ↔ P b) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      rcases hr with hr | hr
      · exact ⟨step hM b a hr.symm, step hM a b hr⟩
      · exact ⟨step hM' b a hr.symm, step hM' a b hr⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ h).2 ⟨w.2, rfl⟩

/-- **Coarsest refining open meshes of a stratified subset with a given support**: if `(W, g)` has
a refining open `n`-mesh with support `Z`, it has a unique coarsest one, and every other one has
strictly more strata in total (join stability of open meshes, DD arXiv:2112.14700, Key
Lemma 5.20). -/
theorem exists_coarsest_refinesEmb (hne : (refiningEmbMeshes g Z).Nonempty) :
    ∃ m, IsCoarsest (refiningEmbMeshes g Z) m ∧ ∀ b ∈ refiningEmbMeshes g Z, b ≠ m →
      totalCard m < totalCard b := by
  refine exists_isCoarsest_pi ?_ ?_ hne
  · rintro r ⟨M, -, hMZ, hr⟩ k
    rw [hr k]
    exact finite_stageSetoid hMZ k
  · rintro r ⟨M, hM, hMZ, hr⟩ s ⟨M', hM', hM'Z, hs⟩
    obtain ⟨J, hJ, hjn⟩ := exists_isJoinTower_of_isOpenTower M M' hM.1 hM'.1
      (mem_iff_of_support hMZ hM'Z)
    obtain ⟨hJZ, he⟩ := stageSetoid_sup_of_isJoinTower hjn hMZ hM'Z
    exact ⟨J, refinesEmb_of_isJoinTower hM hM' hJ hjn, hJZ, fun k ↦ by
      rw [Pi.sup_apply, hr, hs, he]⟩

/-- **A minimal coarsest refining mesh is the coarsest refining open mesh of its support.** -/
theorem IsMinCoarsest.isCoarsest {M : NMesh n} (hM : IsMinCoarsest g M) :
    IsCoarsest (refiningEmbMeshes g M.stageSupp)
      fun k : Fin (n + 1) ↦ M.stageSetoid k (M.stageSupp k) := by
  have hmem : (fun k : Fin (n + 1) ↦ M.stageSetoid k (M.stageSupp k)) ∈
      refiningEmbMeshes g M.stageSupp :=
    ⟨M, hM.1, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  obtain ⟨m, hm, -⟩ := exists_coarsest_refinesEmb ⟨_, hmem⟩
  obtain ⟨N, hN, hNZ, hNm⟩ := hm.mem
  have hle : ∀ k x y, M.Rel k x y → N.Rel k x y :=
    (stageSetoid_le_iff (fun _ _ ↦ Iff.rfl) hNZ).1 fun k ↦ by
      rw [← hNm k]; exact hm.le _ hmem k
  have hge := hM.2.1 N hN (mem_iff_of_support hNZ fun _ _ ↦ Iff.rfl) hle
  have he : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (M.stageSupp k) := funext fun k ↦
    le_antisymm (by rw [hNm k]; exact (stageSetoid_le_iff hNZ fun _ _ ↦ Iff.rfl).2 hge k)
      (hm.le _ hmem k)
  exact he ▸ hm

/-- **Uniqueness of minimal coarsest refining meshes with given stages**: two minimal coarsest
refining open `n`-meshes of `(W, g)` with the same stages have the same strata at every
stage. -/
theorem IsMinCoarsest.rel_iff {M M' : NMesh n} (hM : IsMinCoarsest g M)
    (hM' : IsMinCoarsest g M') (hmem : ∀ k x, M'.Mem k x ↔ M.Mem k x) :
    ∀ k x y, M'.Rel k x y ↔ M.Rel k x y := by
  have hM'Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M'.Mem k ((), v) ↔ v ∈ M.stageSupp k :=
    fun k v ↦ hmem k ((), v)
  have hle := hM.isCoarsest.le _ ⟨M', hM'.1, hM'Z, fun _ ↦ rfl⟩
  have h₁ : ∀ k x y, M'.Rel k x y → M.Rel k x y :=
    (stageSetoid_le_iff hM'Z fun _ _ ↦ Iff.rfl).1 fun k ↦ hle k
  exact fun k x y ↦ ⟨h₁ k x y, hM'.2.1 M hM.1 (fun k x ↦ (hmem k x).symm) h₁ k x y⟩

end NMesh

end FCT.Mesh
