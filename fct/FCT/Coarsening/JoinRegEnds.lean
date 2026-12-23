module

public import FCT.Coarsening.OpenJoin

/-!
# Join stability of meshes with monotone open ends

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700): Key Lemma 5.20 (join
stability of meshes) and Thm 5.27 (coarsest refining meshes) for `n`-meshes of any end types whose
open ends are monotone below the top (`MeshTower.RegEndsMono`: along an entrance arrow of a stage,
an open frame end stays open); `docs/ReferenceResults.md` row DD10.

`FCT.Coarsening.OpenJoin` proves join stability for open meshes and for all meshes with `n ≤ 3`,
by an induction on `n` in which the join of the truncations must be cellular.  Meshes with
monotone open ends are cellular (`NMesh.forall_isCellular_of_meshRegEndsMono`), so the same
induction works for them once the join of the truncations has monotone open ends.  It does,
because monotone open ends only depend on the stages: a stratum of any other tower with the same
stages is covered by finitely many strata of the first, so each point of its closure lies in the
closure of one of them, and the fibres of the next stage are the same.

## Main declarations

* `MeshTower.stageFib`, `MeshTower.FlatRegEnds`: monotone open ends, stated through the flattened
  stages (`MeshTower.Mem`, `MeshTower.Rel`) only.  **`MeshTower.regEndsMono_iff_flatRegEnds`**: it
  is `MeshTower.RegEndsMono`.
* **`MeshTower.FlatRegEnds.of_mem_iff`**, **`NMesh.regEndsMono_of_mem_iff`**: towers with the same
  stages have the same monotone open ends.
* `MeshTower.IsOpenTower.regEndsMono`, `MeshTower.IsClosedTower.regEndsMono`: open and closed
  towers have monotone open ends; `MeshTower.RegEndsMono.trunc`.
* **`NMesh.hasSingularLimits_of_regEndsMono`**: meshes with monotone open ends have singular
  limits.
* **`NMesh.exists_isJoinTower_of_regEndsMono`** (Key Lemma 5.20 for meshes with monotone open
  ends, any `n`, any end types): the join is a mesh with the same stages, open if the first one is.
* **`NMesh.exists_coarsest_nMesh_of_regEndsMono`** (Thm 5.27 for supports carrying a mesh with
  monotone open ends).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Relation

namespace FCT.Mesh

universe u v w

/-! ### Closed ends through the support -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-- The fibre support has a least element exactly when its lower end is closed. -/
lemma exists_isLeast_supp_iff (b : B) : (∃ a, IsLeast (F.supp b) a) ↔ F.loClosed (σ b) := by
  constructor
  · rintro ⟨a, ha, hmin⟩
    by_contra hc
    have hlo : F.lo b < a := ha.1.resolve_right fun h ↦ hc h.1
    have hm : (F.lo b + a) / 2 ∈ F.supp b := by
      refine ⟨Or.inl (by linarith), Or.inl ?_⟩
      rcases ha.2 with h | ⟨_, h⟩ <;> linarith
    linarith [hmin hm]
  · intro h
    refine ⟨F.lo b, ⟨Or.inr ⟨h, rfl⟩, ?_⟩, fun a' ha' ↦ ?_⟩
    · rcases (F.lo_le_hi b).lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨(F.closed_of_eq b h').2, h'⟩
    · rcases ha'.1 with h' | ⟨_, h'⟩
      · exact h'.le
      · exact h'.ge

/-- The fibre support has a greatest element exactly when its upper end is closed. -/
lemma exists_isGreatest_supp_iff (b : B) :
    (∃ a, IsGreatest (F.supp b) a) ↔ F.hiClosed (σ b) := by
  constructor
  · rintro ⟨a, ha, hmax⟩
    by_contra hc
    have hhi : a < F.hi b := ha.2.resolve_right fun h ↦ hc h.1
    have hm : (F.hi b + a) / 2 ∈ F.supp b := by
      refine ⟨Or.inl ?_, Or.inl (by linarith)⟩
      rcases ha.1 with h | ⟨_, h⟩ <;> linarith
    linarith [hmax hm]
  · intro h
    refine ⟨F.hi b, ⟨?_, Or.inr ⟨h, rfl⟩⟩, fun a' ha' ↦ ?_⟩
    · rcases (F.lo_le_hi b).lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨(F.closed_of_eq b h').1, h'.symm⟩
    · rcases ha'.2 with h' | ⟨_, h'⟩
      · exact h'.le
      · exact h'.le

/-- Monotone open ends, stated on points of the base: an open end over a stratum stays open over
each point of its closure. -/
def PtRegEnds : Prop :=
  ∀ b b' : B, b' ∈ closure (σ ⁻¹' {σ b}) →
    (¬ F.loClosed (σ b) → ¬ F.loClosed (σ b')) ∧ (¬ F.hiClosed (σ b) → ¬ F.hiClosed (σ b'))

/-- **Monotone open ends are a condition on single entrance steps.** -/
lemma regEndsMono_iff_ptRegEnds [Fact (IsEntrAntisymm σ)] : F.RegEndsMono ↔ F.PtRegEnds := by
  constructor
  · intro h b b' hb
    exact h (x := ⟨σ b, b, rfl⟩) (y := ⟨σ b', b', rfl⟩)
      (Relation.ReflTransGen.single ⟨b', hb, rfl⟩)
  · intro h x y hxy
    have key : ∀ r s, Entr σ r s → (σ ⁻¹' {r}).Nonempty →
        (¬ F.loClosed r → ¬ F.loClosed s) ∧ (¬ F.hiClosed r → ¬ F.hiClosed s) := by
      intro r s hrs
      induction hrs with
      | refl => exact fun _ ↦ ⟨id, id⟩
      | tail _ hst ih =>
        intro hr
        obtain ⟨h₁, h₂⟩ := ih hr
        obtain ⟨b, hb⟩ := hst.nonempty_left
        obtain ⟨b', hb', hb's⟩ := hst
        have hb : σ b = _ := hb
        have hb's : σ b' = _ := hb's
        have := h b b' (by rw [hb]; exact hb')
        rw [hb, hb's] at this
        exact ⟨fun h ↦ this.1 (h₁ h), fun h ↦ this.2 (h₂ h)⟩
    exact key _ _ hxy x.2

end MeshFamily

/-! ### Monotone open ends through the flattened stages -/

namespace MeshTower

section Flat

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}

/-- The fibre of the `(k + 1)`-th stage over a point of the `k`-th stage. -/
def stageFib (M : MeshTower n σ) (k : ℕ) (x : B × (Fin k → ℝ)) : Set ℝ :=
  {a | M.Mem (k + 1) (x.1, Fin.snoc x.2 a)}

/-- **Monotone open ends below the top, flattened**: on every stage below the last two, an open
end of the fibre of the next stage over a stratum stays open over each point of its closure.
Only the stages and the stage strata enter. -/
def FlatRegEnds (M : MeshTower n σ) : Prop :=
  ∀ k, k + 2 ≤ n → ∀ x y : B × (Fin k → ℝ), M.Mem k x → M.Mem k y →
    y ∈ closure {z | M.Rel k x z} →
    ((¬ ∃ a, IsLeast (M.stageFib k x) a) → ¬ ∃ a, IsLeast (M.stageFib k y) a) ∧
    ((¬ ∃ a, IsGreatest (M.stageFib k x) a) → ¬ ∃ a, IsGreatest (M.stageFib k y) a)

lemma stageFib_zero_cons (F : MeshFamily σ) (T : MeshTower n F.tot) (x : B × (Fin 0 → ℝ)) :
    stageFib (n := n + 1) (σ := σ) ⟨F, T⟩ 0 x = F.supp x.1 := by
  ext a
  change (∃ h : (x.1, Fin.snoc (α := fun _ ↦ ℝ) x.2 a 0) ∈ F.total, _) ↔ _
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, T.mem_zero _⟩⟩

lemma stageFib_succ_cons (F : MeshFamily σ) (T : MeshTower n F.tot) (k : ℕ) (b : B) (y : ℝ)
    (w : Fin k → ℝ) (h : (b, y) ∈ F.total) :
    stageFib (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (b, Fin.cons y w) =
      T.stageFib k (⟨(b, y), h⟩, w) := by
  ext a
  change Mem (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 2) (b, Fin.snoc (Fin.cons y w) a) ↔ _
  rw [← Fin.cons_snoc_eq_snoc_cons, mem_cons]
  exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h, h'⟩⟩

/-- Ambient closures of stage strata are closures in the stage. -/
lemma mem_closure_stageStrat_iff (M : MeshTower n σ) (k : ℕ) (x y : M.Stage k) :
    y ∈ closure {z : M.Stage k | M.Rel k x.1 z.1} ↔ y.1 ∈ closure {z | M.Rel k x.1 z} := by
  have hs : Subtype.val '' {z : M.Stage k | M.Rel k x.1 z.1} = {z | M.Rel k x.1 z} := by
    ext z
    exact ⟨fun ⟨z', hz', he⟩ ↦ he ▸ hz', fun hz ↦ ⟨⟨z, hz.mem.2⟩, hz, rfl⟩⟩
  rw [closure_subtype, hs]

/-- **Least and greatest fibre elements are constant on stage strata.** -/
theorem isLeast_stageFib_congr : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) → M.Rel k x z →
    ((∃ a, IsLeast (M.stageFib k x) a) ↔ ∃ a, IsLeast (M.stageFib k z) a) ∧
    ((∃ a, IsGreatest (M.stageFib k x) a) ↔ ∃ a, IsGreatest (M.stageFib k z) a)
  | 0, _, _, _, _, M, k, x, z, h => by
    have e : ∀ x, M.stageFib k x = ∅ := by
      intro x
      ext a
      exact iff_of_false (fun h ↦ h) id
    rw [e x, e z]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | _ + 1, _, _, _, σ, ⟨F, T⟩, 0, x, z, h => by
    rw [stageFib_zero_cons, stageFib_zero_cons, F.exists_isLeast_supp_iff,
      F.exists_isLeast_supp_iff, F.exists_isGreatest_supp_iff, F.exists_isGreatest_supp_iff,
      (rel_zero _ x z).1 h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | _ + 1, _, _, _, _, ⟨F, T⟩, k + 1, x, z, h => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    obtain ⟨hx, hz, h⟩ := (rel_cons F T k _ _ _ _ _ _).1 h
    rw [stageFib_succ_cons F T k b y w hx, stageFib_succ_cons F T k b' y' w' hz]
    exact isLeast_stageFib_congr T k _ _ h

variable [Fact (IsEntrAntisymm σ)]

omit [Fact (IsEntrAntisymm σ)] in
/-- Strata of the flattened `0`-th stage. -/
lemma closure_rel_zero (M : MeshTower n σ) (x y : B × (Fin 0 → ℝ)) :
    y ∈ closure {z | M.Rel 0 x z} ↔ y.1 ∈ closure (σ ⁻¹' {σ x.1}) := by
  have hs : {z : B × (Fin 0 → ℝ) | M.Rel 0 x z} = Prod.fst ⁻¹' (σ ⁻¹' {σ x.1}) := by
    ext z
    rw [mem_ofPred_eq, rel_zero]
    exact eq_comm
  rw [hs]
  let e : B × (Fin 0 → ℝ) ≃ₜ B := Homeomorph.prodUnique B (Fin 0 → ℝ)
  have he : (Prod.fst : B × (Fin 0 → ℝ) → B) = e := rfl
  rw [he, ← e.preimage_closure]
  rfl

end Flat

/-- The flattened `(k + 1)`-th stage strata of `⟨F, T⟩` are the flattened `k`-th stage strata of
`T`, also in closure. -/
lemma closure_rel_succ_cons {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
    (F : MeshFamily σ) (T : MeshTower n F.tot) (k : ℕ) (a c : T.Stage k) :
    (consHomeo F T k c).1 ∈
        closure {z | Rel (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (consHomeo F T k a).1 z} ↔
      c.1 ∈ closure {z | T.Rel k a.1 z} := by
  refine (mem_closure_stageStrat_iff (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (consHomeo F T k a)
    (consHomeo F T k c)).symm.trans (Iff.trans ?_ (mem_closure_stageStrat_iff T k a c))
  set e := consHomeo F T k
  have hs : {z : Stage (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) |
      Rel (n := n + 1) (σ := σ) ⟨F, T⟩ (k + 1) (e a).1 z.1} =
        e '' {z : T.Stage k | T.Rel k a.1 z.1} := by
    ext z
    obtain ⟨z', rfl⟩ := e.surjective z
    rw [e.injective.mem_set_image]
    simp only [mem_ofPred_eq, e, consHomeo_val]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.1.1.2, z'.1.1.2, h⟩⟩
  rw [hs, ← e.image_closure, e.injective.mem_set_image]

/-- **Unfolding `FlatRegEnds` along the first family.** -/
theorem flatRegEnds_cons_iff {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} [Fact (IsEntrAntisymm σ)] (F : MeshFamily σ) (T : MeshTower n F.tot) :
    FlatRegEnds (n := n + 1) (σ := σ) ⟨F, T⟩ ↔ (n ≠ 0 → F.PtRegEnds) ∧ T.FlatRegEnds := by
  constructor
  · intro h
    refine ⟨fun hn b b' hb ↦ ?_, fun k hk a c ha hc hac ↦ ?_⟩
    · have := h 0 (by omega) (b, Fin.elim0) (b', Fin.elim0) (mem_zero _ _) (mem_zero _ _)
        ((closure_rel_zero _ _ _).2 hb)
      simpa only [stageFib_zero_cons, F.exists_isLeast_supp_iff,
        F.exists_isGreatest_supp_iff] using this
    · let a' : T.Stage k := ⟨a, ha⟩
      let c' : T.Stage k := ⟨c, hc⟩
      have := h (k + 1) (by omega) _ _ (consHomeo F T k a').2 (consHomeo F T k c').2
        ((closure_rel_succ_cons F T k a' c').2 hac)
      simp only [consHomeo_val] at this
      rwa [stageFib_succ_cons F T k _ _ _ a.1.2, stageFib_succ_cons F T k _ _ _ c.1.2] at this
  · rintro ⟨h₀, hT⟩ k hk x z hx hz hxz
    cases k with
    | zero =>
      have := h₀ (by omega) x.1 z.1 ((closure_rel_zero _ _ _).1 hxz)
      simpa only [stageFib_zero_cons, F.exists_isLeast_supp_iff,
        F.exists_isGreatest_supp_iff] using this
    | succ k =>
      obtain ⟨a, ha⟩ := (consHomeo F T k).surjective ⟨x, hx⟩
      have hx' : x = (consHomeo F T k a).1 := by rw [ha]
      subst hx'
      obtain ⟨c, hc⟩ := (consHomeo F T k).surjective ⟨z, hz⟩
      have hz' : z = (consHomeo F T k c).1 := by rw [hc]
      subst hz'
      have := hT k (by omega) a.1 c.1 a.2 c.2 ((closure_rel_succ_cons F T k a c).1 hxz)
      simp only [consHomeo_val]
      rwa [stageFib_succ_cons F T k _ _ _ a.1.1.2, stageFib_succ_cons F T k _ _ _ c.1.1.2]

/-- **Monotone open ends are a condition on the flattened stages.** -/
theorem regEndsMono_iff_flatRegEnds : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → (M : MeshTower n σ) →
    (M.RegEndsMono ↔ M.FlatRegEnds)
  | 0, _, _, _, _, _, _ => iff_of_true trivial fun _ hk ↦ absurd hk (by omega)
  | _ + 1, _, _, _, _, _, ⟨F, T⟩ => by
    rw [flatRegEnds_cons_iff, ← regEndsMono_iff_flatRegEnds T, ← F.regEndsMono_iff_ptRegEnds]
    rfl

/-- **Monotone open ends only depend on the stages**: if `M` has monotone open ends (over a base
with finitely many strata), so does every tower `J` with the same stages.  A stratum of `J` is
covered by finitely many strata of `M`, so each point of its closure lies in the closure of one of
them, and both towers have the same fibres. -/
theorem FlatRegEnds.of_mem_iff {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} {R : Type w} {ρ : B → R} {M : MeshTower n σ} {J : MeshTower n ρ}
    (hM : M.FlatRegEnds) (hfin : (range σ).Finite) (hmem : ∀ k x, J.Mem k x ↔ M.Mem k x) :
    J.FlatRegEnds := by
  intro k hk x y hx hy hxy
  have hfib : ∀ x, J.stageFib k x = M.stageFib k x := fun x ↦ Set.ext fun a ↦ hmem _ _
  obtain ⟨t, ht⟩ := exists_finset_rel M hfin k
  have hsub : {z | J.Rel k x z} ⊆ ⋃ p ∈ t, {z | J.Rel k x z ∧ M.Rel k z p} := by
    intro z (hz : J.Rel k x z)
    obtain ⟨p, hp, hzp⟩ := ht z ((hmem k z).1 hz.mem.2)
    exact mem_biUnion hp ⟨hz, hzp⟩
  have hy' := closure_mono hsub hxy
  rw [Finset.closure_biUnion] at hy'
  obtain ⟨p, -, hyp⟩ := mem_iUnion₂.1 hy'
  obtain ⟨z₀, hxz₀, hz₀p⟩ : {z | J.Rel k x z ∧ M.Rel k z p}.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at hyp
    exact hyp
  have hyz : y ∈ closure {z | M.Rel k z₀ z} :=
    closure_mono (s := {z | J.Rel k x z ∧ M.Rel k z p})
      (fun z (hz : J.Rel k x z ∧ M.Rel k z p) ↦ hz₀p.trans hz.2.symm) hyp
  have hM' := hM k hk z₀ y hz₀p.mem.1 ((hmem k y).1 hy) hyz
  have hJ := isLeast_stageFib_congr J k x z₀ hxz₀
  rw [hfib, hfib] at hJ
  rw [hfib, hfib]
  exact ⟨fun h ↦ hM'.1 (hJ.1.not.1 h), fun h ↦ hM'.2 (hJ.2.not.1 h)⟩

/-- Open towers have monotone open ends. -/
theorem IsOpenTower.regEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {M : MeshTower n σ} →
    M.IsOpenTower → M.RegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ =>
    ⟨fun _ _ y _ ↦ by
      obtain ⟨b, hb⟩ := y.2
      have hb : _ = y.1 := hb
      rw [← hb]
      exact ⟨fun _ ↦ (hF.2 b).1, fun _ ↦ (hF.2 b).2⟩, IsOpenTower.regEndsMono hT⟩

/-- Closed towers have monotone open ends. -/
theorem IsClosedTower.regEndsMono : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {M : MeshTower n σ} →
    M.IsClosedTower → M.RegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ =>
    ⟨fun _ x _ _ ↦ by
      obtain ⟨b, hb⟩ := x.2
      have hb : _ = x.1 := hb
      rw [← hb]
      exact ⟨fun h ↦ absurd (hF.2 b).1 h, fun h ↦ absurd (hF.2 b).2 h⟩,
      IsClosedTower.regEndsMono hT⟩

/-- Truncations keep monotone open ends. -/
theorem RegEndsMono.trunc : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → [Fact (IsEntrAntisymm σ)] → {M : MeshTower (n + 1) σ} → M.RegEndsMono →
    M.trunc.RegEndsMono
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, ⟨_, _⟩, ⟨hF, hT⟩ => ⟨fun _ ↦ hF (by omega), RegEndsMono.trunc hT⟩

end MeshTower

/-! ### Join stability -/

namespace NMesh

open MeshTower

variable {n : ℕ}

/-- **Monotone open ends of `n`-meshes only depend on the stages.** -/
theorem regEndsMono_of_mem_iff {M M' : NMesh n} (hM : M.RegEndsMono)
    (hmem : ∀ k x, M'.Mem k x ↔ M.Mem k x) : M'.RegEndsMono :=
  (regEndsMono_iff_flatRegEnds M').2
    (((regEndsMono_iff_flatRegEnds M).1 hM).of_mem_iff (Set.finite_range _) hmem)

/-- **`n`-meshes with monotone open ends have singular limits**: by induction, the stages below
the top form such a mesh, with singular limits, hence cellular
(`forall_isCellular_of_meshRegEndsMono`), hence unibranch. -/
theorem hasSingularLimits_of_regEndsMono : ∀ {n : ℕ} (M : NMesh n), M.IsBundleTower →
    M.RegEndsMono → M.HasSingularLimits
  | 0, _, _, _ => trivial
  | _ + 1, M, hM, hE =>
    hasSingularLimits_of_trunc M hM isUnibranch_pointStrat
      ((forall_isCellular_of_meshRegEndsMono M.trunc hM.trunc
        (hasSingularLimits_of_regEndsMono M.trunc hM.trunc hE.trunc) hE.trunc).mono
        fun _ h ↦ h.isUnibranch)

/-- **Join stability of meshes with monotone open ends** (DD arXiv:2112.14700, Key Lemma 5.20,
any end types, any `n`): two `n`-meshes with the same stages, the first (hence both) with
monotone open ends below the top, have a mesh join, which is an `n`-mesh with the same stages
(so again with monotone open ends), open if the first one is. -/
theorem exists_isJoinTower_of_regEndsMono : ∀ {n : ℕ} (M M' : NMesh n), M.IsBundleTower →
    M'.IsBundleTower → M.RegEndsMono → (∀ k x, M.Mem k x ↔ M'.Mem k x) →
    ∃ J : NMesh n, J.IsBundleTower ∧ (M.IsOpenTower → J.IsOpenTower) ∧ IsJoinTower M M' J
  | 0, M, M', _, _, _, _ => ⟨PUnit.unit, trivial, fun _ ↦ trivial, isJoinTower_zero M M'⟩
  | _ + 1, M, M', hM, hM', hE, hsupp => by
    have hE' : M'.RegEndsMono := regEndsMono_of_mem_iff hE fun k x ↦ (hsupp k x).symm
    obtain ⟨J, hJB, -, hjoin⟩ := exists_isJoinTower_of_regEndsMono M.trunc M'.trunc hM.trunc
      hM'.trunc hE.trunc (mem_trunc_iff hsupp)
    have hJE : J.RegEndsMono := regEndsMono_of_mem_iff hE.trunc hjoin.mem
    obtain ⟨J', hJ'B, -, hJ'O, hj⟩ := exists_isJoinTower_succ M M' hM
      (hasSingularLimits_of_regEndsMono M hM hE) hM' (hasSingularLimits_of_regEndsMono M' hM' hE')
      hsupp J ((forall_isCellular_of_meshRegEndsMono J hJB
        (hasSingularLimits_of_regEndsMono J hJB hJE) hJE).mono fun _ h ↦ h.isUnibranch) hjoin
    exact ⟨J', hJ'B, hJ'O, hj⟩

variable {Z : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-- **Coarsest refining meshes with monotone open ends** (DD arXiv:2112.14700, Thm 5.27 with
Def 5.26, any end types, any `n`): if the stages `Z` carry an `n`-mesh with monotone open ends
below the top, and a stratification `f` of the top stage has a refining `n`-mesh with support `Z`,
then it has a unique coarsest one, and every other one has strictly more strata in total. -/
theorem exists_coarsest_nMesh_of_regEndsMono {M₀ : NMesh n} (hM₀ : M₀.RegEndsMono)
    (hM₀Z : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M₀.Mem k ((), v) ↔ v ∈ Z k) {I : Type*}
    (f : Z (Fin.last n) → I) (hne : (refiningNMeshes Z f).Nonempty) :
    ∃ m, IsCoarsest (refiningNMeshes Z f) m ∧ ∀ b ∈ refiningNMeshes Z f, b ≠ m →
      totalCard m < totalCard b := by
  refine exists_isCoarsest_pi ?_ ?_ hne
  · rintro r ⟨M, -, -, hMZ, hr, -⟩ k
    rw [hr k]
    exact finite_stageSetoid hMZ k
  · rintro r ⟨M, hM, -, hMZ, hr, hrf⟩ s ⟨M', hM', -, hM'Z, hs, hsf⟩
    have hE : M.RegEndsMono := regEndsMono_of_mem_iff hM₀ (mem_iff_of_support hMZ hM₀Z)
    obtain ⟨J, hJB, -, hjn⟩ := exists_isJoinTower_of_regEndsMono M M' hM hM' hE
      (mem_iff_of_support hMZ hM'Z)
    obtain ⟨hJZ, he⟩ := stageSetoid_sup_of_isJoinTower hjn hMZ hM'Z
    refine ⟨J, hJB, False.elim, hJZ, fun k ↦ ?_, ?_⟩
    · rw [Pi.sup_apply, hr, hs, he]
    · rw [Pi.sup_apply]
      exact sup_le hrf hsf

end NMesh

end FCT.Mesh
