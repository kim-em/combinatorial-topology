module

public import FCT.Coarsening.PLFibPt

/-!
# The section bridge and the flat framed Hauptvermutung for compact supports

Dorn–Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Cor 5.6 (flat framed
Hauptvermutung), without the homotopy, for compact supports and every `n`:
**`NMesh.flatFramedHauptvermutungCompact`**, from **`PLTower.sectionBridge`** (the named Prop
`PLTower.SectionBridge n` of FCT/Coarsening/PLTower.lean, proved for every `n`).

The source carries a section tower `T` whose positions refine the coarsest refining mesh `m` of
`f` (`PLSecMesh.exists_secTower_coarsest`), whose transport `m'` along the framed homeomorphism `E`
is the coarsest refining mesh of `g`.  The target sections are built level by level over the stage
maps already built: where a source section is a fibre point of `m` they take the matching fibre
point of `m'`, its **partner**, and elsewhere they are filled in by `PLPattern.exists_transfer`.

* Strata within a fibre, for any mesh tower: **`PLSecMesh.le_iff_of_rel`** (strata keep the order
  relative to an isolated point), **`PLSecMesh.rel_snoc_of_forall`** (a stratum is determined by
  the base stratum and the position relative to the isolated points),
  **`PLSecMesh.existsUnique_rel_snoc`** (lifts of isolated points are unique),
  **`PLSecMesh.isLeast_congr`** and **`PLSecMesh.isoPt_of_isLeast`** (the ends of fibres are kept
  by the strata and are isolated).
* **`PLSecMesh.continuousOn_of_rel`**: partners of isolated points along continuous data vary
  continuously, in a bundle tower with a compact stage (the graph is closed: a limit stays in the
  closure of one of finitely many strata, where lifts are unique).
* `PLMatch.Partner`; **`PLMatch.isFibPt_map`** (framed homeomorphisms carry fibre points to fibre
  points), **`PLMatch.existsUnique_partner`**, **`PLMatch.le_iff_of_partner`** (partners keep the
  order), **`PLMatch.continuousOn_partner`**, **`PLMatch.exists_partner`** (the partner functions are
  piecewise linear on the polyhedral loci of `PLFibPt.exists_fibSet_eq`, by
  `PLFibPt.isPLOn_of_select`), **`PLMatch.exists_partner_of_isFibPt`** (every target fibre point is a
  partner), **`PLMatch.partner_step`** (the stage map step keeps the parts),
  **`PLMatch.partner_isLeast`** (partners of the ends are the ends).
* **`PLMatch.exists_level`**: the target sections at one level.  **`PLMatch.build`**: the target
  tower `PLMatch.tgt`, chosen level by level over the stage maps `PLMatch.stp`, has tied
  coincidences, and its stage maps carry each part of `m` into its transport.
* **`PLTower.exists_secTowers_sameCells`** and
  **`NMesh.flatFramedHauptvermutungCompact_sameCells`**: the piecewise linear framed
  homeomorphism can be chosen to send every point into the same cell of the coarsest refining mesh
  of `g` as the given one, at every stage.  So the two induce the same map of coarsest refining
  meshes; this is the step of DD's proof of Cor 5.6 before the homotopy.
-/

@[expose] public section

noncomputable section

open Set Function

namespace FCT.Mesh

universe u v

/-! ### Heights in one fibre -/

namespace MeshFamily

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-- **Comparisons with a cut are comparisons of heights**: over two base points of one stratum,
with a cut `t` over the first and points of the same heights, comparisons with `t` agree. -/
lemma le_iff_of_height_eq {b b' : B} (hσ : σ b = σ b') {t s t' s' : ℝ} (ht : t ∈ F.cutSet b)
    (h1 : F.height b t = F.height b' t') (h2 : F.height b s = F.height b' s') :
    (t ≤ s ↔ t' ≤ s') ∧ (s ≤ t ↔ s' ≤ t') := by
  obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 ht
  have hi' : i < F.ncut (σ b') := hσ ▸ hi
  have e : t' = F.cut (σ b') i b' := by
    have := h1.symm.trans ((F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩)
    exact ((F.height_eq_odd_iff (i := i)).1 this).2
  subst e
  rw [MeshFamily.cut_le_iff_height (F := F) hi, MeshFamily.cut_le_iff_height (F := F) hi',
    MeshFamily.le_cut_iff_height (F := F) hi, MeshFamily.le_cut_iff_height (F := F) hi', h2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Heights are determined by the comparisons with the cuts**: over two base points of one
stratum, points comparing in the same way with the cuts of the same index have the same height. -/
lemma height_eq_of_forall {b b' : B} (hσ : σ b = σ b') {t t' : ℝ}
    (h : ∀ i < F.ncut (σ b), (F.cut (σ b) i b ≤ t ↔ F.cut (σ b') i b' ≤ t') ∧
      (t ≤ F.cut (σ b) i b ↔ t' ≤ F.cut (σ b') i b')) :
    F.height b t = F.height b' t' := by
  have hb := MeshFamily.height_le_two_ncut (F := F) b t
  have hb' := MeshFamily.height_le_two_ncut (F := F) b' t'
  rw [← hσ] at hb'
  have key : ∀ i < F.ncut (σ b), (2 * i + 1 ≤ F.height b t ↔ 2 * i + 1 ≤ F.height b' t') ∧
      (F.height b t ≤ 2 * i + 1 ↔ F.height b' t' ≤ 2 * i + 1) := by
    intro i hi
    have hi' : i < F.ncut (σ b') := hσ ▸ hi
    rw [← MeshFamily.cut_le_iff_height (F := F) hi, ← MeshFamily.cut_le_iff_height (F := F) hi',
      ← MeshFamily.le_cut_iff_height (F := F) hi, ← MeshFamily.le_cut_iff_height (F := F) hi']
    exact h i hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := key (F.height b t / 2) (by omega)
    omega
  · have := key (F.height b' t' / 2) (by omega)
    omega

/-- The least point of a fibre is its closed lower end. -/
lemma loClosed_of_isLeast {b : B} {a : ℝ} (ha : a ∈ F.supp b) (hle : ∀ s ∈ F.supp b, a ≤ s) :
    F.loClosed (σ b) ∧ a = F.lo b := by
  rcases ha.1 with h | h
  · have hmid : (F.lo b + a) / 2 ∈ F.supp b :=
      ⟨Or.inl (by linarith), Or.inl (by linarith [F.le_hi_of_mem ha])⟩
    linarith [hle _ hmid]
  · exact h

/-- The greatest point of a fibre is its closed upper end. -/
lemma hiClosed_of_isGreatest {b : B} {a : ℝ} (ha : a ∈ F.supp b)
    (hle : ∀ s ∈ F.supp b, s ≤ a) : F.hiClosed (σ b) ∧ a = F.hi b := by
  rcases ha.2 with h | h
  · have hmid : (a + F.hi b) / 2 ∈ F.supp b :=
      ⟨Or.inl (by linarith [F.lo_le_of_mem ha]), Or.inl (by linarith)⟩
    linarith [hle _ hmid]
  · exact h

/-- **The ends of fibres are kept by the strata**: a point of the same stratum as the least point
of a fibre is the least point of its fibre. -/
lemma isLeast_of_height_eq {b b' : B} (hσ : σ b = σ b') {a a' : ℝ} (ha : a ∈ F.supp b)
    (hle : ∀ s ∈ F.supp b, a ≤ s) (h : F.height b a = F.height b' a') :
    ∀ s ∈ F.supp b', a' ≤ s := by
  obtain ⟨hcl, rfl⟩ := F.loClosed_of_isLeast ha hle
  obtain ⟨hpos, h0⟩ := F.lo_cut b hcl
  have hcl' : F.loClosed (σ b') := hσ ▸ hcl
  have h1 : F.height b (F.lo b) = 2 * 0 + 1 := (F.height_eq_odd_iff (i := 0)).2 ⟨hpos, h0.symm⟩
  have e := ((F.height_eq_odd_iff (i := 0)).1 (h.symm.trans h1)).2
  rw [e, (F.lo_cut b' hcl').2]
  exact fun s hs ↦ F.lo_le_of_mem hs

/-- A point of the same stratum as the greatest point of a fibre is the greatest point of its
fibre. -/
lemma isGreatest_of_height_eq {b b' : B} (hσ : σ b = σ b') {a a' : ℝ} (ha : a ∈ F.supp b)
    (hle : ∀ s ∈ F.supp b, s ≤ a) (h : F.height b a = F.height b' a') :
    ∀ s ∈ F.supp b', s ≤ a' := by
  obtain ⟨hcl, rfl⟩ := F.hiClosed_of_isGreatest ha hle
  obtain ⟨hpos, h0⟩ := F.hi_cut b hcl
  have hcl' : F.hiClosed (σ b') := hσ ▸ hcl
  have h1 : F.height b (F.hi b) = 2 * (F.ncut (σ b) - 1) + 1 :=
    (F.height_eq_odd_iff (i := F.ncut (σ b) - 1)).2 ⟨by omega, h0.symm⟩
  have e := ((F.height_eq_odd_iff (i := F.ncut (σ b) - 1)).1 (h.symm.trans h1)).2
  rw [e, hσ, (F.hi_cut b' hcl').2]
  exact fun s hs ↦ F.le_hi_of_mem hs

end MeshFamily

namespace PLSecMesh

open MeshTower

/-! ### Strata within a fibre -/

/-- **Strata keep the order relative to an isolated point**: in a mesh tower, if `(x, t)` is
isolated in its fibre within its stratum and `(x, t) ~ (z, t')`, `(x, s) ~ (z, s')`, then `t` and
`s` compare as `t'` and `s'` do. -/
theorem le_iff_of_rel : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) →
    (t t' s s' : ℝ) → IsoPt M k x t →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 t) (z.1, Fin.snoc z.2 t') →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 s) (z.1, Fin.snoc z.2 s') →
    (t ≤ s ↔ t' ≤ s') ∧ (s ≤ t ↔ s' ≤ t')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, x, z, t, t', s, s', hiso, h1, h2 => by
    obtain ⟨b, e⟩ := x
    obtain ⟨b', e'⟩ := z
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : e' = Fin.elim0 := Subsingleton.elim _ _
    simp only [snoc_elim0] at h1 h2
    obtain ⟨hx, _, h1⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 h1
    obtain ⟨_, _, h2⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 h2
    have h1' := (rel_zero (n := _) (σ := F.tot) T _ _).1 h1
    have h2' := (rel_zero (n := _) (σ := F.tot) T _ _).1 h2
    have ht : t ∈ F.cutSet b := (isoPt_zero F T b Fin.elim0 t hx).1 hiso
    exact F.le_iff_of_height_eq (congrArg Prod.fst h1') ht (congrArg Prod.snd h1')
      (congrArg Prod.snd h2')
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, x, z, t, t', s, s', hiso, h1, h2 => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    simp only at h1 h2 hiso
    rw [← Fin.cons_snoc_eq_snoc_cons y w t, ← Fin.cons_snoc_eq_snoc_cons y' w' t'] at h1
    rw [← Fin.cons_snoc_eq_snoc_cons y w s, ← Fin.cons_snoc_eq_snoc_cons y' w' s'] at h2
    obtain ⟨hx, hz, h1⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 h1
    obtain ⟨_, _, h2⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 h2
    have hiso' : IsoPt T k (⟨(b, y), hx⟩, w) t := (isoPt_cons F T k b y w t hx).1 hiso
    exact le_iff_of_rel T k (⟨(b, y), hx⟩, w) (⟨(b', y'), hz⟩, w') t t' s s' hiso' h1 h2

/-- **A stratum is determined by the base stratum and the position relative to the isolated
points**: in a mesh tower, over points `x ~ z` of one stratum of the `k`-th stage, points `(x, t)`
and `(z, t')` of the next stage lie in one stratum if every isolated point `(x, s)` of the fibre
over `x` has a partner `(z, s') ~ (x, s)` with `s, t` comparing as `s', t'` do. -/
theorem rel_snoc_of_forall : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) → (t t' : ℝ) →
    M.Rel k x z → M.Mem (k + 1) (x.1, Fin.snoc x.2 t) → M.Mem (k + 1) (z.1, Fin.snoc z.2 t') →
    (∀ s, M.Mem (k + 1) (x.1, Fin.snoc x.2 s) → IsoPt M k x s →
      ∃ s', M.Rel (k + 1) (x.1, Fin.snoc x.2 s) (z.1, Fin.snoc z.2 s') ∧
        (s ≤ t ↔ s' ≤ t') ∧ (t ≤ s ↔ t' ≤ s')) →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 t) (z.1, Fin.snoc z.2 t')
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, x, z, t, t', hxz, hmx, hmz, H => by
    obtain ⟨b, e⟩ := x
    obtain ⟨b', e'⟩ := z
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : e' = Fin.elim0 := Subsingleton.elim _ _
    simp only [snoc_elim0] at hmx hmz H ⊢
    have hσ : σ b = σ b' := (rel_zero (n := _ + 1) (σ := σ) ⟨F, T⟩ _ _).1 hxz
    obtain ⟨hx, -⟩ := (mem_cons F T 0 b t _).1 hmx
    obtain ⟨hz, -⟩ := (mem_cons F T 0 b' t' _).1 hmz
    refine (rel_cons F T 0 _ _ _ _ _ _).2 ⟨hx, hz, (rel_zero (σ := F.tot) T _ _).2 ?_⟩
    refine Prod.ext hσ (F.height_eq_of_forall hσ fun i hi ↦ ?_)
    have hmem : (b, F.cut (σ b) i b) ∈ F.total := F.cut_mem b hi
    have hiso : IsoPt (n := _ + 1) (σ := σ) ⟨F, T⟩ 0 (b, Fin.elim0) (F.cut (σ b) i b) :=
      (isoPt_zero F T b Fin.elim0 _ hmem).2 (F.mem_cutSet.2 ⟨i, hi, rfl⟩)
    obtain ⟨s', hr, h1, h2⟩ := H _ ((mem_cons F T 0 b _ _).2 ⟨hmem, T.mem_zero _⟩) hiso
    obtain ⟨_, hs', hr⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 hr
    have hr' := (rel_zero (σ := F.tot) T _ _).1 hr
    have hi' : i < F.ncut (σ b') := hσ ▸ hi
    have e : s' = F.cut (σ b') i b' := by
      have := (congrArg Prod.snd hr').symm.trans ((F.height_eq_odd_iff (i := i)).2 ⟨hi, rfl⟩)
      exact ((F.height_eq_odd_iff (i := i)).1 this).2
    subst e
    exact ⟨h1, h2⟩
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, x, z, t, t', hxz, hmx, hmz, H => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    simp only at hxz hmx hmz H ⊢
    obtain ⟨hx, hz, hxz⟩ := (rel_cons F T k _ _ _ _ _ _).1 hxz
    rw [← Fin.cons_snoc_eq_snoc_cons y w t] at hmx
    rw [← Fin.cons_snoc_eq_snoc_cons y' w' t'] at hmz
    obtain ⟨_, hmx⟩ := (mem_cons F T (k + 1) _ _ _).1 hmx
    obtain ⟨_, hmz⟩ := (mem_cons F T (k + 1) _ _ _).1 hmz
    rw [← Fin.cons_snoc_eq_snoc_cons y w t, ← Fin.cons_snoc_eq_snoc_cons y' w' t']
    refine (rel_cons F T (k + 1) _ _ _ _ _ _).2 ⟨hx, hz, ?_⟩
    refine rel_snoc_of_forall T k (⟨(b, y), hx⟩, w) (⟨(b', y'), hz⟩, w') t t' hxz hmx hmz
      fun s hms hiso ↦ ?_
    have hms' : Mem (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) (b, Fin.snoc (Fin.cons y w) s) := by
      rw [← Fin.cons_snoc_eq_snoc_cons y w s]
      exact (mem_cons F T (k + 1) _ _ _).2 ⟨hx, hms⟩
    obtain ⟨s', hr, h1, h2⟩ := H s hms' ((isoPt_cons F T k b y w s hx).2 hiso)
    rw [← Fin.cons_snoc_eq_snoc_cons y w s, ← Fin.cons_snoc_eq_snoc_cons y' w' s'] at hr
    obtain ⟨_, _, hr⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 hr
    exact ⟨s', hr, h1, h2⟩

/-! ### Partners of isolated points vary continuously -/

/-- **Partners of isolated points vary continuously**: in an `n`-mesh bundle tower with a compact
`(k+1)`-st stage, let `u x` be isolated over `c x` and `p x` lie over `Φ x` in the stratum of
`(c x, u x)`, with `Φ x` and `c x` in one stratum, for `x` in a set `D`.  If `Φ`, `c`, `u` are
continuous on `D`, so is `p`.  The graph of `p` is closed: a limit of points over one stratum of
isolated points lies in the closure of that stratum, where points over one base stratum lie in one
stratum (`rel_of_mem_closure`), and isolated points have unique partners. -/
theorem continuousOn_of_rel {n : ℕ} {W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {M : NMesh n}
    (hM : M.IsBundleTower) (hMW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ W k)
    {k : ℕ} (hk : k < n) (hW : IsCompact (W ⟨k + 1, by omega⟩)) {D : Set (Fin k → ℝ)}
    {Φ c : (Fin k → ℝ) → Fin k → ℝ} {u p : (Fin k → ℝ) → ℝ} (hΦ : ContinuousOn Φ D)
    (hc : ContinuousOn c D) (hu : ContinuousOn u D) (hiso : ∀ x ∈ D, IsoPt M k ((), c x) (u x))
    (hrel : ∀ x ∈ D, M.Rel k ((), Φ x) ((), c x))
    (hp : ∀ x ∈ D, M.Rel (k + 1) ((), Fin.snoc (Φ x) (p x)) ((), Fin.snoc (c x) (u x))) :
    ContinuousOn p D := by
  classical
  have hmem : ∀ v : Fin (k + 1) → ℝ, M.Mem (k + 1) ((), v) ↔ v ∈ W ⟨k + 1, by omega⟩ :=
    hMW ⟨k + 1, by omega⟩
  set Kc := (fun v : Fin (k + 1) → ℝ ↦ v (Fin.last k)) '' W ⟨k + 1, by omega⟩
  have hKc : IsCompact Kc := hW.image (continuous_apply _)
  have : CompactSpace Kc := isCompact_iff_compactSpace.1 hKc
  have hpK : ∀ x ∈ D, p x ∈ Kc := fun x hx ↦
    ⟨_, (hmem _).1 (hp x hx).mem.1, by simp only [Fin.snoc_last]⟩
  let F : D → Kc := fun x ↦ ⟨p x.1, hpK x.1 x.2⟩
  suffices hF : Continuous F by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp hF
  refine continuous_of_isClosed_graph ?_
  -- the two points over a point of the graph
  let α : D × Kc → PUnit.{1} × (Fin (k + 1) → ℝ) := fun q ↦ ((), Fin.snoc (c q.1.1) (u q.1.1))
  let β : D × Kc → PUnit.{1} × (Fin (k + 1) → ℝ) := fun q ↦ ((), Fin.snoc (Φ q.1.1) q.2.1)
  have hα : Continuous α := continuous_const.prodMk
    (Continuous.finSnoc (hc.domRestrict.comp continuous_fst) (hu.domRestrict.comp continuous_fst))
  have hβ : Continuous β := continuous_const.prodMk
    (Continuous.finSnoc (hΦ.domRestrict.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd))
  have hgr : ∀ q ∈ F.graph, β q = ((), Fin.snoc (Φ q.1.1) (p q.1.1)) := by
    intro q hq
    have hq : F q.1 = q.2 := hq
    simp only [β, ← hq, F]
  -- finitely many strata
  have hfin : (range pointStrat.{0, 0}).Finite :=
    (Set.finite_singleton PUnit.unit).subset (by rintro _ ⟨b, rfl⟩; rfl)
  obtain ⟨t, ht⟩ := M.exists_finset_rel hfin (k + 1)
  let A : PUnit.{1} × (Fin (k + 1) → ℝ) → Set (D × Kc) := fun r ↦
    {q | q ∈ F.graph ∧ M.Rel (k + 1) r (α q)}
  have hcov : F.graph ⊆ ⋃ r ∈ (t : Set _), A r := by
    intro q hq
    obtain ⟨y, hy, hr⟩ := ht _ (hp q.1.1 q.1.2).mem.2
    exact mem_iUnion₂.2 ⟨y, hy, hq, hr.symm⟩
  have hWc : IsClosed {z : PUnit.{1} × (Fin (k + 1) → ℝ) | z.2 ∈ W ⟨k + 1, by omega⟩} :=
    hW.isClosed.preimage continuous_snd
  rw [← closure_subset_iff_isClosed]
  refine (closure_mono hcov).trans ?_
  rw [t.finite_toSet.closure_biUnion]
  refine iUnion₂_subset fun r _ q hq ↦ ?_
  obtain ⟨q₀, hq₀, hr₀⟩ := closure_nonempty_iff.1 ⟨q, hq⟩
  set R := {z | M.Rel (k + 1) r z}
  have hAR : ∀ q' ∈ A r, α q' ∈ R ∧ β q' ∈ R := by
    rintro q' ⟨hq', hr'⟩
    refine ⟨hr', ?_⟩
    show M.Rel (k + 1) r (β q')
    rw [hgr q' hq']
    exact hr'.trans (hp q'.1.1 q'.1.2).symm
  have hRW : closure R ⊆ {z | z.2 ∈ W ⟨k + 1, by omega⟩} := closure_minimal
    (fun z (hz : M.Rel (k + 1) r z) ↦ (hmem z.2).1 hz.mem.2) hWc
  have hαq : α q ∈ closure R := map_mem_closure hα hq fun q' hq' ↦ (hAR q' hq').1
  have hβq : β q ∈ closure R := map_mem_closure hβ hq fun q' hq' ↦ (hAR q' hq').2
  -- the stratum `R` is that of an isolated point
  have hrm : M.Mem (k + 1) r := hr₀.mem.1
  have hisoR : IsoPt M k (r.1, Fin.init r.2) (r.2 (Fin.last k)) := by
    have e : (r.1, Fin.snoc (Fin.init r.2) (r.2 (Fin.last k))) = r :=
      Prod.ext rfl (Fin.snoc_init_self r.2)
    refine (isoPt_congr M k (r.1, Fin.init r.2) ((), c q₀.1.1) _ _ ?_).2 (hiso _ q₀.1.2)
    rw [e]
    exact hr₀
  have hab := rel_of_mem_closure M hM k ⟨r, hrm⟩ ⟨β q, (hmem _).2 (hRW hβq)⟩
    ⟨α q, (hmem _).2 (hRW hαq)⟩ hisoR hβq hαq (by
      simp only [β, α, Fin.init_snoc]
      exact hrel q.1.1 q.1.2)
  -- partners are unique
  have hpq := hp q.1.1 q.1.2
  have hisoΦ : IsoPt M k ((), Φ q.1.1) (p q.1.1) :=
    (isoPt_congr M k _ _ _ _ hpq).2 (hiso _ q.1.2)
  have e := hisoΦ q.2.1 (hab.trans hpq.symm)
  show F q.1 = q.2
  exact Subtype.ext e.symm

/-- **Lifts of isolated points are unique**: over every point of the base stratum of an isolated
fibre point there is exactly one point of its stratum (`exists_rel_snoc`, `isoPt_congr`). -/
theorem existsUnique_rel_snoc {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v}
    {σ : B → S} (M : MeshTower n σ) (k : ℕ) (b : B) (v : Fin (k + 1) → ℝ)
    (hv : M.Mem (k + 1) (b, v)) (hiso : IsoPt M k (b, Fin.init v) (v (Fin.last k)))
    (y : B × (Fin k → ℝ)) (hy : M.Rel k (b, Fin.init v) y) :
    ∃! t, M.Rel (k + 1) (b, v) (y.1, Fin.snoc y.2 t) := by
  obtain ⟨t, ht⟩ := exists_rel_snoc M k b v hv hiso y hy
  refine ⟨t, ht, fun t' ht' ↦ ?_⟩
  have e : (b, Fin.snoc (Fin.init v) (v (Fin.last k))) = (b, v) :=
    Prod.ext rfl (Fin.snoc_init_self v)
  have hiso' : IsoPt M k y t := (isoPt_congr M k (b, Fin.init v) y _ _ (e ▸ ht)).1 hiso
  exact hiso' t' (ht'.symm.trans ht)

/-- **The ends of fibres are kept by the strata, flattened**: in a mesh tower, if `(x, a)` is the
least (greatest) point of its fibre and `(x, a) ~ (z, a')`, then `(z, a')` is the least
(greatest) point of its fibre. -/
theorem isLeast_congr : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x z : B × (Fin k → ℝ)) → (a a' : ℝ) →
    M.Rel (k + 1) (x.1, Fin.snoc x.2 a) (z.1, Fin.snoc z.2 a') →
    ((∀ s, M.Mem (k + 1) (x.1, Fin.snoc x.2 s) → a ≤ s) →
      ∀ s, M.Mem (k + 1) (z.1, Fin.snoc z.2 s) → a' ≤ s) ∧
    ((∀ s, M.Mem (k + 1) (x.1, Fin.snoc x.2 s) → s ≤ a) →
      ∀ s, M.Mem (k + 1) (z.1, Fin.snoc z.2 s) → s ≤ a')
  | 0, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, x, z, a, a', h => by
    obtain ⟨b, e⟩ := x
    obtain ⟨b', e'⟩ := z
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : e' = Fin.elim0 := Subsingleton.elim _ _
    simp only [snoc_elim0] at h ⊢
    obtain ⟨hx, _, h⟩ := (rel_cons F T 0 _ _ _ _ _ _).1 h
    have h' := (rel_zero (σ := F.tot) T _ _).1 h
    have hσ : σ b = σ b' := congrArg Prod.fst h'
    have hh : F.height b a = F.height b' a' := congrArg Prod.snd h'
    have hm : ∀ (c : B) (s : ℝ), Mem (n := _ + 1) (σ := σ) ⟨F, T⟩ 1 (c, Fin.cons s Fin.elim0) ↔
        s ∈ F.supp c := fun c s ↦
      ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ (mem_cons F T 0 c s _).2 ⟨h, T.mem_zero _⟩⟩
    refine ⟨fun H s hs ↦ ?_, fun H s hs ↦ ?_⟩
    · exact F.isLeast_of_height_eq hσ hx (fun s hs ↦ H s ((hm b s).2 hs)) hh s ((hm b' s).1 hs)
    · exact F.isGreatest_of_height_eq hσ hx (fun s hs ↦ H s ((hm b s).2 hs)) hh s
        ((hm b' s).1 hs)
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, x, z, a, a', h => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    obtain ⟨b', y', w', rfl⟩ := exists_cons z
    simp only at h ⊢
    rw [← Fin.cons_snoc_eq_snoc_cons y w a, ← Fin.cons_snoc_eq_snoc_cons y' w' a'] at h
    obtain ⟨hx, hz, h⟩ := (rel_cons F T (k + 1) _ _ _ _ _ _).1 h
    have hm : ∀ (c : B) (r : ℝ) (u : Fin k → ℝ) (hc : (c, r) ∈ F.total) (s : ℝ),
        Mem (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) (c, Fin.snoc (Fin.cons r u) s) ↔
          T.Mem (k + 1) (⟨(c, r), hc⟩, Fin.snoc u s) := by
      intro c r u hc s
      rw [← Fin.cons_snoc_eq_snoc_cons r u s]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ (mem_cons F T (k + 1) _ _ _).2 ⟨hc, h⟩⟩
    have IH := isLeast_congr T k (⟨(b, y), hx⟩, w) (⟨(b', y'), hz⟩, w') a a' h
    refine ⟨fun H s hs ↦ ?_, fun H s hs ↦ ?_⟩
    · exact IH.1 (fun s hs ↦ H s ((hm b y w hx s).2 hs)) s ((hm b' y' w' hz s).1 hs)
    · exact IH.2 (fun s hs ↦ H s ((hm b y w hx s).2 hs)) s ((hm b' y' w' hz s).1 hs)

/-- **The ends of fibres are isolated**: in a mesh tower, the least and the greatest point of a
fibre are isolated in their stratum (closed ends of 1-meshes are cuts). -/
theorem isoPt_of_isLeast : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → (M : MeshTower n σ) → (k : ℕ) → (x : B × (Fin k → ℝ)) → (a : ℝ) →
    M.Mem (k + 1) (x.1, Fin.snoc x.2 a) →
    ((∀ s, M.Mem (k + 1) (x.1, Fin.snoc x.2 s) → a ≤ s) ∨
      (∀ s, M.Mem (k + 1) (x.1, Fin.snoc x.2 s) → s ≤ a)) → IsoPt M k x a
  | 0, _, _, _, _, _, _, _, _, h, _ => h.elim
  | _ + 1, B, _, _, σ, ⟨F, T⟩, 0, x, a, ha, H => by
    obtain ⟨b, e⟩ := x
    obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
    simp only [snoc_elim0] at ha H
    obtain ⟨hx, -⟩ := (mem_cons F T 0 b a _).1 ha
    have hm : ∀ s ∈ F.supp b, Mem (n := _ + 1) (σ := σ) ⟨F, T⟩ 1 (b, Fin.cons s Fin.elim0) :=
      fun s hs ↦ (mem_cons F T 0 b s _).2 ⟨hs, T.mem_zero _⟩
    refine (isoPt_zero F T b Fin.elim0 a hx).2 ?_
    rcases H with H | H
    · exact (F.fib b).isLeast_mem a ⟨hx, fun s hs ↦ H s (hm s hs)⟩
    · exact (F.fib b).isGreatest_mem a ⟨hx, fun s hs ↦ H s (hm s hs)⟩
  | _ + 1, B, _, _, σ, ⟨F, T⟩, k + 1, x, a, ha, H => by
    obtain ⟨b, y, w, rfl⟩ := exists_cons x
    simp only at ha H ⊢
    have hm : ∀ s, Mem (n := _ + 1) (σ := σ) ⟨F, T⟩ (k + 2) (b, Fin.snoc (Fin.cons y w) s) ↔
        ∃ hc : (b, y) ∈ F.total, T.Mem (k + 1) (⟨(b, y), hc⟩, Fin.snoc w s) := by
      intro s
      rw [← Fin.cons_snoc_eq_snoc_cons y w s]
      rfl
    obtain ⟨hx, ha'⟩ := (hm a).1 ha
    refine (isoPt_cons F T k b y w a hx).2 (isoPt_of_isLeast T k _ a ha' ?_)
    rcases H with H | H
    · exact Or.inl fun s hs ↦ H s ((hm s).2 ⟨hx, hs⟩)
    · exact Or.inr fun s hs ↦ H s ((hm s).2 ⟨hx, hs⟩)

end PLSecMesh

namespace PLMatch

open PLTower MeshTower PLSecMesh NMesh

variable {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)}

/-! ### Fibre points along a framed homeomorphism -/

/-- The image of a point over `x` under a framed homeomorphism lies over the image of `x`. -/
lemma snoc_map (E : FramedHomeo Z W) {k : ℕ} (hk : k < n) {x : Fin k → ℝ}
    (hx : x ∈ Z ⟨k, by omega⟩) {t : ℝ}
    (hv : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) :
    (Fin.snoc (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 ((E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩).1 (Fin.last k)) :
      Fin (k + 1) → ℝ) = (E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩).1 := by
  have := E.framed k hk ⟨_, hv⟩ (by simpa only [Fin.init_snoc] using hx)
  simp only [Fin.init_snoc] at this
  rw [← this, Fin.snoc_init_self]

/-- **Points over the image of `x` come from points over `x`.** -/
lemma exists_map_eq_snoc (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z) {k : ℕ}
    (hk : k < n) {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {r : ℝ}
    (hr : (Fin.snoc (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 r : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩) :
    ∃ a, ∃ h : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩,
      E.e ⟨k + 1, by omega⟩ ⟨_, h⟩ = ⟨_, hr⟩ := by
  set z := (E.e ⟨k + 1, by omega⟩).symm ⟨_, hr⟩
  have hz : Fin.init z.1 ∈ Z ⟨k, by omega⟩ := hZ k hk z.1 z.2
  have hzx : Fin.init z.1 = x := by
    have h1 := E.framed k hk z hz
    simp only [z, Homeomorph.apply_symm_apply, Fin.init_snoc] at h1
    have := (E.e ⟨k, by omega⟩).injective (Subtype.ext h1.symm :
      E.e ⟨k, by omega⟩ ⟨Fin.init z.1, hz⟩ = E.e ⟨k, by omega⟩ ⟨x, hx⟩)
    exact congrArg Subtype.val this
  have hzs : (Fin.snoc x (z.1 (Fin.last k)) : Fin (k + 1) → ℝ) = z.1 := by
    rw [← hzx, Fin.snoc_init_self]
  have hzm : (Fin.snoc x (z.1 (Fin.last k)) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := by
    rw [hzs]; exact z.2
  refine ⟨_, hzm, ?_⟩
  rw [show (⟨_, hzm⟩ : Z ⟨k + 1, by omega⟩) = z from Subtype.ext hzs]
  exact Homeomorph.apply_symm_apply _ _

/-- **Framed homeomorphisms carry fibre points to fibre points**: if the partitions `m'` of the
target correspond to the partitions `m` of the source under a framed homeomorphism `E` of
projection closed supports, the image of a fibre point of `m` is a fibre point of `m'`. -/
theorem isFibPt_map (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} {m' : ∀ k : Fin (n + 1), Setoid (W k)}
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {t : ℝ}
    (hv : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) (ht : IsFibPt m k hk x t) :
    IsFibPt m' k hk (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1
      ((E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩).1 (Fin.last k)) := by
  set w := E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩
  have hwe : (Fin.snoc (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 (w.1 (Fin.last k)) : Fin (k + 1) → ℝ) =
      w.1 := snoc_map E hk hx hv
  have hwm : (Fin.snoc (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 (w.1 (Fin.last k)) : Fin (k + 1) → ℝ) ∈
      W ⟨k + 1, by omega⟩ := by
    rw [hwe]; exact w.2
  refine ⟨hwm, fun t' h' hr ↦ ?_⟩
  have hr' : m' ⟨k + 1, by omega⟩ ⟨_, h'⟩ w := by
    have e : (⟨_, hwm⟩ : W ⟨k + 1, by omega⟩) = w := Subtype.ext hwe
    rw [e] at hr
    exact hr
  obtain ⟨u, hu, hEu⟩ := exists_map_eq_snoc E hZ hk hx h'
  have hrel : m ⟨k + 1, by omega⟩ ⟨_, hu⟩ ⟨_, hv⟩ := by
    rw [← hE, hEu]
    exact hr'
  have hut := ht.2 _ hu hrel
  have := congrArg (fun q ↦ q.1 (Fin.last k)) hEu
  simp only [Fin.snoc_last] at this
  rw [← this]
  simp only [w, hut]

/-- The stage partitions of a mesh relate points of one stratum. -/
lemma rel_of_stageSetoid {M : NMesh n}
    (hMW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ W k) {k : Fin (n + 1)}
    {a b : W k} (h : M.stageSetoid k (W k) a b) : M.Rel k ((), a.1) ((), b.1) := by
  rcases h with rfl | h
  · exact Rel.refl ((hMW k a.1).2 a.2)
  · exact h

/-- `s` over `y` is a **partner** of the point `v` of the `(k+1)`-st source stage: the point
`(y, s)` of the target stage lies in the part of the image of `v` under `E`. -/
def Partner (E : FramedHomeo Z W) (m' : ∀ k : Fin (n + 1), Setoid (W k)) (k : ℕ) (hk : k < n)
    (y : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (s : ℝ) : Prop :=
  ∃ (hv : v ∈ Z ⟨k + 1, by omega⟩) (hs : (Fin.snoc y s : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩),
    m' ⟨k + 1, by omega⟩ ⟨_, hs⟩ (E.e ⟨k + 1, by omega⟩ ⟨v, hv⟩)

variable {I : Type*} {g : W (Fin.last n) → I}

/-- A partner, in terms of the strata of a mesh. -/
lemma rel_of_partner {M : NMesh n}
    (hMW : ∀ (k : Fin (n + 1)) (v : Fin k → ℝ), M.Mem k ((), v) ↔ v ∈ W k)
    {E : FramedHomeo Z W} {k : ℕ} {hk : k < n} {y : Fin k → ℝ} {v : Fin (k + 1) → ℝ} {s : ℝ}
    (h : Partner E (fun k ↦ M.stageSetoid k (W k)) k hk y v s) :
    ∃ hv : v ∈ Z ⟨k + 1, by omega⟩,
      M.Rel (k + 1) ((), Fin.snoc y s) ((), (E.e ⟨k + 1, by omega⟩ ⟨v, hv⟩).1) := by
  obtain ⟨hv, _, h⟩ := h
  exact ⟨hv, rel_of_stageSetoid hMW h⟩

/-- **Fibre points have unique partners**: over a point `y` in the part of the image of `x`, a
fibre point `t` over `x` of the source partitions `m` has exactly one partner, when the target
partitions `m'` (those of a mesh) correspond to `m` under the framed homeomorphism. -/
theorem existsUnique_partner {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {t : ℝ}
    (hv : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) (ht : IsFibPt m k hk x t)
    {y : Fin k → ℝ} (hy : y ∈ W ⟨k, by omega⟩)
    (hyx : m' ⟨k, by omega⟩ ⟨y, hy⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩)) :
    ∃! s, Partner E m' k hk y (Fin.snoc x t) s := by
  have hf := isFibPt_map E hZ hE hk hx hv ht
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  set w := E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩
  set c := (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1
  have hwe : (Fin.snoc c (w.1 (Fin.last k)) : Fin (k + 1) → ℝ) = w.1 := snoc_map E hk hx hv
  obtain ⟨-, hiso⟩ := (isFibPt_iff_isoPt hMW hk).1 hf
  have hcy : M.Rel k ((), Fin.init w.1) ((), y) := by
    rw [← hwe, Fin.init_snoc]
    exact (rel_of_stageSetoid hMW hyx).symm
  have hiso' : IsoPt M k ((), Fin.init w.1) (w.1 (Fin.last k)) := by
    rw [← hwe, Fin.init_snoc, Fin.snoc_last]
    exact hiso
  obtain ⟨s, hs, huniq⟩ := existsUnique_rel_snoc M k () w.1
    ((hMW ⟨k + 1, by omega⟩ _).2 w.2) hiso' ((), y) hcy
  refine ⟨s, ⟨hv, (hMW ⟨k + 1, by omega⟩ _).1 hs.mem.2, Or.inr hs.symm⟩, fun s' hs' ↦ ?_⟩
  obtain ⟨_, hr⟩ := rel_of_partner hMW hs'
  exact huniq s' hr.symm

/-- A framed homeomorphism keeps the order within a fibre. -/
lemma le_iff_map (E : FramedHomeo Z W) {k : ℕ} (hk : k < n) {x : Fin k → ℝ} {a b : ℝ}
    (ha : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩)
    (hb : (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) :
    (E.e ⟨k + 1, by omega⟩ ⟨_, ha⟩).1 (Fin.last k) ≤ (E.e ⟨k + 1, by omega⟩ ⟨_, hb⟩).1 (Fin.last k)
      ↔ a ≤ b := by
  have hmono : ∀ {a b : ℝ} (ha : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩)
      (hb : (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩), a < b →
      (E.e ⟨k + 1, by omega⟩ ⟨_, ha⟩).1 (Fin.last k) <
        (E.e ⟨k + 1, by omega⟩ ⟨_, hb⟩).1 (Fin.last k) := fun ha hb hab ↦
    E.mono k hk ⟨_, ha⟩ ⟨_, hb⟩ (by simp only [Fin.init_snoc]) (by simpa only [Fin.snoc_last])
  constructor
  · intro h
    by_contra hab
    exact (hmono hb ha (not_le.1 hab)).not_ge h
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (hmono ha hb h).le
    · exact le_rfl

/-- **Partners keep the order** (the order compatibility of `PLPattern.exists_transfer`): over a
point `y` in the part of the image of `x`, the partners of a fibre point `a` and of any point `b`
over `x` compare as `a` and `b` do. -/
theorem le_iff_of_partner {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {a b : ℝ}
    (ha : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) (hta : IsFibPt m k hk x a)
    (hb : (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩)
    {y : Fin k → ℝ} {s s' : ℝ} (hs : Partner E m' k hk y (Fin.snoc x a) s)
    (hs' : Partner E m' k hk y (Fin.snoc x b) s') :
    (s ≤ s' ↔ a ≤ b) ∧ (s' ≤ s ↔ b ≤ a) := by
  have hf := isFibPt_map E hZ hE hk hx ha hta
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  obtain ⟨-, hiso⟩ := (isFibPt_iff_isoPt hMW hk).1 hf
  obtain ⟨_, h1⟩ := rel_of_partner hMW hs
  obtain ⟨_, h2⟩ := rel_of_partner hMW hs'
  rw [← snoc_map E hk hx ha] at h1
  rw [← snoc_map E hk hx hb] at h2
  have hiso' := (isoPt_congr M k ((), y) _ _ _ h1).2 hiso
  have := le_iff_of_rel M k ((), y) ((), (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1) s _ s' _ hiso' h1 h2
  rw [le_iff_map E hk ha hb, le_iff_map E hk hb ha] at this
  exact this

/-- **Partners vary continuously**: if `Φ` is continuous on `D ⊆ Z k` with `Φ x` in the part of
the image of `x`, and `σ` is continuous on `D` with `σ x` a fibre point over `x`, then partners
`p x` of `(x, σ x)` over `Φ x` vary continuously on `D`, when the target stage is compact
(`PLSecMesh.continuousOn_of_rel`). -/
theorem continuousOn_partner {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    (hW : IsCompact (W ⟨k + 1, by omega⟩)) {D : Set (Fin k → ℝ)} (hDZ : D ⊆ Z ⟨k, by omega⟩)
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : ContinuousOn Φ D)
    (hΦW : ∀ x ∈ D, Φ x ∈ W ⟨k, by omega⟩)
    (hinv : ∀ x (hx : x ∈ D), m' ⟨k, by omega⟩ ⟨Φ x, hΦW x hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hDZ hx⟩))
    {σ : (Fin k → ℝ) → ℝ} (hσ : ContinuousOn σ D) (hfib : ∀ x ∈ D, IsFibPt m k hk x (σ x))
    {p : (Fin k → ℝ) → ℝ} (hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (σ x)) (p x)) :
    ContinuousOn p D := by
  classical
  obtain ⟨M, hMB, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  let c : (Fin k → ℝ) → Fin k → ℝ := fun x ↦
    if hx : x ∈ Z ⟨k, by omega⟩ then (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 else x
  let u : (Fin k → ℝ) → ℝ := fun x ↦
    if hv : (Fin.snoc x (σ x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ then
      (E.e ⟨k + 1, by omega⟩ ⟨_, hv⟩).1 (Fin.last k) else 0
  have hc : ∀ x (hx : x ∈ D), c x = (E.e ⟨k, by omega⟩ ⟨x, hDZ hx⟩).1 := fun x hx ↦ by
    simp only [c, hDZ hx, ↓reduceDIte]
  have hu : ∀ x (hx : x ∈ D), u x =
      (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x hx).1⟩).1 (Fin.last k) := fun x hx ↦ by
    simp only [u, (hfib x hx).1, ↓reduceDIte]
  have hcu : ∀ x (hx : x ∈ D), (Fin.snoc (c x) (u x) : Fin (k + 1) → ℝ) =
      (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x hx).1⟩).1 := fun x hx ↦ by
    rw [hc x hx, hu x hx]
    exact snoc_map E hk (hDZ hx) (hfib x hx).1
  refine continuousOn_of_rel (c := c) (u := u) hMB hMW hk hW hΦ ?_ ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict c = fun x : D ↦ (E.e ⟨k, by omega⟩ ⟨x.1, hDZ x.2⟩).1 :=
      funext fun x ↦ hc x.1 x.2
    rw [this]
    exact continuous_subtypeVal.comp ((E.e _).continuous.comp
      (continuous_subtypeVal.subtype_mk _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict u = fun x : D ↦
        (E.e ⟨k + 1, by omega⟩ ⟨_, (hfib x.1 x.2).1⟩).1 (Fin.last k) :=
      funext fun x ↦ hu x.1 x.2
    rw [this]
    refine (continuous_apply _).comp (continuous_subtypeVal.comp ((E.e _).continuous.comp
      (Continuous.subtype_mk ?_ _)))
    exact Continuous.finSnoc (A := fun _ ↦ ℝ) continuous_subtypeVal hσ.domRestrict
  · have hf := isFibPt_map E hZ hE hk (hDZ hx) (hfib x hx).1 (hfib x hx)
    rw [← hc x hx, ← hu x hx] at hf
    exact ((isFibPt_iff_isoPt hMW hk).1 hf).2
  · rw [hc x hx]
    exact rel_of_stageSetoid hMW (hinv x hx)
  · obtain ⟨_, h⟩ := rel_of_partner hMW (hp x hx)
    rw [hcu x hx]
    exact h

/-- **Partners of fibre points are fibre points.** -/
theorem isFibPt_of_partner {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {t : ℝ}
    (hv : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩) (ht : IsFibPt m k hk x t)
    {y : Fin k → ℝ} {s : ℝ} (hs : Partner E m' k hk y (Fin.snoc x t) s) :
    IsFibPt m' k hk y s := by
  have hf := isFibPt_map E hZ hE hk hx hv ht
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  obtain ⟨-, hiso⟩ := (isFibPt_iff_isoPt hMW hk).1 hf
  obtain ⟨_, h⟩ := rel_of_partner hMW hs
  rw [← snoc_map E hk hx hv] at h
  exact (isFibPt_iff_isoPt hMW hk).2 ⟨(hMW ⟨k + 1, by omega⟩ _).1 h.mem.1,
    (isoPt_congr M k ((), y) _ _ _ h).2 hiso⟩

/-- **The partner functions** (a building block for DD arXiv:2112.14700, Cor 5.6, every `n`):
let `T` and `T''` be section towers on the source and the target whose sections are in the same
order over points of the same position and whose positions determine the labels, `m` and `m'` the
coarsest refining meshes, corresponding under the framed homeomorphism `E`, and `Φ` piecewise
linear on `Z k`, with `Φ x` in the part of the image of `x`.  Then over the set `D` of points `x`
over which the `j`-th source section is a fibre point of `m`, the partners over `Φ x` form a
piecewise linear function on `D`: it is continuous (`continuousOn_partner`) and its values are
target section values over `Φ x` (`PLSecMesh.exists_eq_of_isFibPt`), so `PLFibPt.isPLOn_of_select`
applies on the polyhedron `D` (`PLFibPt.exists_fibSet_eq`). -/
theorem exists_partner {N N'' : ℕ → ℕ} {T : SecTower n Z N} (hT : SameOrder T) {I' : Type*}
    {f : Z (Fin.last n) → I'}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (refiningNMeshes Z f) m)
    {T'' : SecTower n W N''} (hT'' : SameOrder T'')
    (hlab'' : ∀ z w : W (Fin.last n), pc T''.σ N'' n z.1 = pc T''.σ N'' n w.1 → g z = g w)
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : IsCoarsest (refiningNMeshes W g) m')
    (E : FramedHomeo Z W) (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b)
    (hZc : ∀ k, IsClosed (Z k)) (hW : ∀ k, IsCompact (W k)) {k : ℕ} (hk : k < n)
    {Φ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : TauCeti.IsPLOn Φ (Z ⟨k, by omega⟩))
    (hΦW : MapsTo Φ (Z ⟨k, by omega⟩) (W ⟨k, by omega⟩))
    (hinv : ∀ (x : Fin k → ℝ) (hx : x ∈ Z ⟨k, by omega⟩),
      m' ⟨k, by omega⟩ ⟨Φ x, hΦW hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩))
    {j : ℕ} (hj : j ≤ N k) :
    ∃ p : (Fin k → ℝ) → ℝ,
      TauCeti.IsPLOn p {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} ∧
      ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → IsFibPt m k hk x (T.σ k j x) →
        Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (p x) := by
  classical
  obtain ⟨M₀, -, -, hMZ, -, -⟩ := hm.mem
  have hZ := projClosed_of_mem hMZ
  set D := {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} with hD
  have hex : ∀ x ∈ D, ∃! s, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) s :=
    fun x hx ↦ existsUnique_partner hm'.mem E hZ hE hk hx.1 hx.2.1 hx.2 (hΦW hx.1)
      (hinv x hx.1)
  let p : (Fin k → ℝ) → ℝ := fun x ↦
    if h : ∃ s, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) s then h.choose else 0
  have hp : ∀ x ∈ D, Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (p x) := by
    intro x hx
    have h := (hex x hx).exists
    simp only [p, h, ↓reduceDIte]
    exact h.choose_spec
  have hDZ : D ⊆ Z ⟨k, by omega⟩ := fun x hx ↦ hx.1
  have hcont : ContinuousOn p D :=
    continuousOn_partner hm'.mem E hZ hE hk (hW _) hDZ (hΦ.continuousOn.mono hDZ)
      (fun x hx ↦ hΦW hx.1) (fun x hx ↦ hinv x hx.1)
      ((T.pl k hk j hj).continuousOn.mono hDZ) (fun x hx ↦ hx.2) hp
  obtain ⟨L, hL, hLs⟩ := (PLFibPt.exists_fibSet_eq hT hlab hm hZc hk hj).2
  rw [← hD] at hLs
  refine ⟨p, ?_, fun x hx hfx ↦ hp x ⟨hx, hfx⟩⟩
  rw [← hLs] at hcont ⊢
  refine PLFibPt.isPLOn_of_select hL (m := N'' k + 1) (v := fun i x ↦ T''.σ k i (Φ x))
    (fun i hi ↦ ?_) hcont fun x hx ↦ ?_
  · rw [hLs]
    exact (T''.pl k hk i (by omega)).comp' (hΦ.mono hDZ) fun x hx ↦ hΦW hx.1
  · rw [hLs] at hx
    have hf := isFibPt_of_partner hm'.mem E hZ hE hk hx.1 hx.2.1 hx.2 (hp x hx)
    obtain ⟨i, hi, e⟩ := exists_eq_of_isFibPt hT'' hlab'' hm' hk hf
    exact ⟨i, by omega, e.symm⟩

/-- **Every target fibre point is a partner**: over a point `y` in the part of the image of `x`,
every fibre point of the target partitions `m'` is the partner of a fibre point over `x` of the
source partitions `m` (carry its lift over the image of `x` back along `E`). -/
theorem exists_partner_of_isFibPt {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {y : Fin k → ℝ} (hy : y ∈ W ⟨k, by omega⟩)
    (hyx : m' ⟨k, by omega⟩ ⟨y, hy⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩)) {s : ℝ}
    (hs : IsFibPt m' k hk y s) :
    ∃ a, ∃ _ : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩, IsFibPt m k hk x a ∧
      Partner E m' k hk y (Fin.snoc x a) s := by
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  set c := (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1
  obtain ⟨hsm, hiso⟩ := (isFibPt_iff_isoPt hMW hk).1 hs
  have hyc : M.Rel k ((), y) ((), c) := rel_of_stageSetoid hMW hyx
  have hiso' : IsoPt M k ((), Fin.init (Fin.snoc y s : Fin (k + 1) → ℝ))
      ((Fin.snoc y s : Fin (k + 1) → ℝ) (Fin.last k)) := by
    simpa only [Fin.init_snoc, Fin.snoc_last] using hiso
  obtain ⟨s', hs'⟩ := exists_rel_snoc M k () _ ((hMW ⟨k + 1, by omega⟩ _).2 hsm) hiso' ((), c)
    (by simpa only [Fin.init_snoc] using hyc)
  have hcm : (Fin.snoc c s' : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ :=
    (hMW ⟨k + 1, by omega⟩ _).1 hs'.mem.2
  -- the point back in the source
  obtain ⟨a, hzm, hEz⟩ := exists_map_eq_snoc E hZ hk hx hcm
  refine ⟨a, hzm, ⟨hzm, fun t' ht' hr ↦ ?_⟩, hzm, hsm, ?_⟩
  · -- a fibre point: transport the isolation of `(c, s')` back along `E`
    have hisoc : IsoPt M k ((), c) s' := (isoPt_congr M k ((), y) ((), c) s s' hs').1 hiso
    set w := E.e ⟨k + 1, by omega⟩ ⟨_, ht'⟩
    have hwe : (Fin.snoc c (w.1 (Fin.last k)) : Fin (k + 1) → ℝ) = w.1 := snoc_map E hk hx ht'
    have hr' := (hE ⟨k + 1, by omega⟩ ⟨_, ht'⟩ ⟨_, hzm⟩).2 hr
    rw [hEz] at hr'
    have hrel := rel_of_stageSetoid hMW hr'
    simp only at hrel
    rw [← hwe] at hrel
    have e₁ := hisoc _ hrel
    have : w = ⟨_, hcm⟩ := Subtype.ext (by rw [← hwe, e₁])
    rw [← hEz] at this
    have := congrArg (fun q ↦ q.1 (Fin.last k)) ((E.e ⟨k + 1, by omega⟩).injective this)
    simpa only [Fin.snoc_last] using this
  · -- the partner
    rw [hEz]
    exact Or.inr hs'

/-- **The stage map step keeps the parts** (the invariant of the level-by-level construction):
over a point `y` in the part of the image of `x`, a fibre map `ℓ`, strictly increasing on the fibre
over `x`, that takes every fibre point over `x` to its partner, takes every point `t` over `x` to a
partner of `t` (`PLSecMesh.rel_snoc_of_forall`: the stratum of `(y, ℓ t)` is that of the image of
`(x, t)`, as both compare in the same way with the matching fibre points). -/
theorem partner_step {m : ∀ k : Fin (n + 1), Setoid (Z k)}
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z)
    (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {y : Fin k → ℝ} (hy : y ∈ W ⟨k, by omega⟩)
    (hyx : m' ⟨k, by omega⟩ ⟨y, hy⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩)) {ℓ : ℝ → ℝ}
    (hℓ : StrictMonoOn ℓ {a | (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩})
    (hfib : ∀ a, (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → IsFibPt m k hk x a →
      Partner E m' k hk y (Fin.snoc x a) (ℓ a))
    {t : ℝ} (ht : (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩)
    (hW : (Fin.snoc y (ℓ t) : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩) :
    Partner E m' k hk y (Fin.snoc x t) (ℓ t) := by
  have hm'₀ := hm'
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  set c := (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1
  have hyc : M.Rel k ((), y) ((), c) := rel_of_stageSetoid hMW hyx
  refine ⟨ht, hW, Or.inr ?_⟩
  change M.Rel (k + 1) ((), Fin.snoc y (ℓ t)) ((), (E.e ⟨k + 1, by omega⟩ ⟨_, ht⟩).1)
  rw [← snoc_map E hk hx ht]
  refine rel_snoc_of_forall M k ((), y) ((), c) _ _ hyc ((hMW ⟨k + 1, by omega⟩ _).2 hW)
    (by rw [snoc_map E hk hx ht]; exact (hMW ⟨k + 1, by omega⟩ _).2 (Subtype.prop _))
    fun s hms hiso ↦ ?_
  have hs : IsFibPt (fun k : Fin (n + 1) ↦ M.stageSetoid k (W k)) k hk y s :=
    (isFibPt_iff_isoPt hMW hk).2 ⟨(hMW ⟨k + 1, by omega⟩ _).1 hms, hiso⟩
  obtain ⟨a, ha, hfa, hpa⟩ := exists_partner_of_isFibPt hm'₀ E hZ hE hk hx hy hyx hs
  have e : s = ℓ a :=
    (existsUnique_partner hm'₀ E hZ hE hk hx ha hfa hy hyx).unique hpa (hfib a ha hfa)
  subst e
  obtain ⟨_, hr⟩ := rel_of_partner hMW hpa
  rw [← snoc_map E hk hx ha] at hr
  refine ⟨_, hr, ?_, ?_⟩
  · rw [hℓ.le_iff_le ha ht, le_iff_map E hk ha ht]
  · rw [hℓ.le_iff_le ht ha, le_iff_map E hk ht ha]

/-- **Partners of the ends are the ends**: over a point `y` in the part of the image of `x`, a
partner of the least (greatest) point over `x` is the least (greatest) point over `y`. -/
theorem partner_isLeast {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : m' ∈ refiningNMeshes W g)
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} (hx : x ∈ Z ⟨k, by omega⟩) {y : Fin k → ℝ} {a s : ℝ}
    (hs : Partner E m' k hk y (Fin.snoc x a) s) :
    ((∀ b, (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → a ≤ b) →
      ∀ r, (Fin.snoc y r : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ → s ≤ r) ∧
    ((∀ b, (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → b ≤ a) →
      ∀ r, (Fin.snoc y r : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ → r ≤ s) := by
  obtain ⟨M, -, -, hMW, hmM, -⟩ := hm'
  obtain rfl : m' = fun k : Fin (n + 1) ↦ M.stageSetoid k (W k) := funext hmM
  obtain ⟨ha, hr⟩ := rel_of_partner hMW hs
  rw [← snoc_map E hk hx ha] at hr
  have hc := isLeast_congr M k ((), (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1) ((), y) _ s hr.symm
  have hpre : ∀ r', M.Mem (k + 1) ((), Fin.snoc (E.e ⟨k, by omega⟩ ⟨x, hx⟩).1 r') →
      ∃ b, ∃ hb : (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩,
        (E.e ⟨k + 1, by omega⟩ ⟨_, hb⟩).1 (Fin.last k) = r' := by
    intro r' hr'
    obtain ⟨b, hb, e⟩ := exists_map_eq_snoc E hZ hk hx ((hMW ⟨k + 1, by omega⟩ _).1 hr')
    exact ⟨b, hb, by rw [e]; exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _⟩
  refine ⟨fun H r hr' ↦ hc.1 (fun r' hr' ↦ ?_) r ((hMW ⟨k + 1, by omega⟩ _).2 hr'),
    fun H r hr' ↦ hc.2 (fun r' hr' ↦ ?_) r ((hMW ⟨k + 1, by omega⟩ _).2 hr')⟩
  · obtain ⟨b, hb, rfl⟩ := hpre r' hr'
    exact (le_iff_map E hk ha hb).2 (H b hb)
  · obtain ⟨b, hb, rfl⟩ := hpre r' hr'
    exact (le_iff_map E hk hb ha).2 (H b hb)

/-- **The ends of the fibres are fibre points** of the stage partitions of a mesh. -/
theorem isFibPt_of_isLeast {I' : Type*} {f : Z (Fin.last n) → I'}
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : m ∈ refiningNMeshes Z f) {k : ℕ} (hk : k < n)
    {x : Fin k → ℝ} {a : ℝ} (ha : (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩)
    (H : (∀ b, (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → a ≤ b) ∨
      (∀ b, (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → b ≤ a)) :
    IsFibPt m k hk x a := by
  obtain ⟨M, -, -, hMZ, hmM, -⟩ := hm
  obtain rfl : m = fun k : Fin (n + 1) ↦ M.stageSetoid k (Z k) := funext hmM
  have hm' : ∀ b, M.Mem (k + 1) ((), Fin.snoc x b) ↔
      (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := fun b ↦ hMZ ⟨k + 1, by omega⟩ _
  refine (isFibPt_iff_isoPt hMZ hk).2 ⟨ha, isoPt_of_isLeast M k ((), x) a ((hm' a).2 ha) ?_⟩
  rcases H with H | H
  · exact Or.inl fun b hb ↦ H b ((hm' b).1 hb)
  · exact Or.inr fun b hb ↦ H b ((hm' b).1 hb)

/-- **The target sections at one level** (a building block for DD arXiv:2112.14700, Cor 5.6,
every `n`): under the hypotheses of `exists_partner`, with `Φ` a piecewise linear bijection
`Z k ≅ W k` with piecewise linear inverse `Γ`, there are target sections over `W k`, piecewise
linear and increasing, bounding the `(k+1)`-st target stage, over `Φ x` in the order of the source
sections over `x`, and taking the partners of the source sections where these are fibre points.
They are `τ j ∘ Γ` for the functions `τ j` of `PLPattern.exists_transfer`, prescribed as the
partner functions (`exists_partner`, in the right order by `le_iff_of_partner`); the lowest and
the highest sections are fibre points everywhere, with partners the ends of the target fibres
(`partner_isLeast`). -/
theorem exists_level {N N'' : ℕ → ℕ} {T : SecTower n Z N} (hT : SameOrder T) {I' : Type*}
    {f : Z (Fin.last n) → I'}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (refiningNMeshes Z f) m)
    {T'' : SecTower n W N''} (hT'' : SameOrder T'')
    (hlab'' : ∀ z w : W (Fin.last n), pc T''.σ N'' n z.1 = pc T''.σ N'' n w.1 → g z = g w)
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : IsCoarsest (refiningNMeshes W g) m')
    (E : FramedHomeo Z W) (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b)
    (hZc : ∀ k, IsClosed (Z k)) (hW : ∀ k, IsCompact (W k)) {k : ℕ} (hk : k < n)
    {Φ Γ : (Fin k → ℝ) → Fin k → ℝ} (hΦ : TauCeti.IsPLOn Φ (Z ⟨k, by omega⟩))
    (hΓ : TauCeti.IsPLOn Γ (W ⟨k, by omega⟩))
    (hΦW : MapsTo Φ (Z ⟨k, by omega⟩) (W ⟨k, by omega⟩))
    (hΓZ : MapsTo Γ (W ⟨k, by omega⟩) (Z ⟨k, by omega⟩))
    (hΓΦ : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → Γ (Φ x) = x) (hΦΓ : ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ → Φ (Γ w) = w)
    (hinv : ∀ (x : Fin k → ℝ) (hx : x ∈ Z ⟨k, by omega⟩),
      m' ⟨k, by omega⟩ ⟨Φ x, hΦW hx⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩)) :
    ∃ σ' : ℕ → (Fin k → ℝ) → ℝ, (∀ j ≤ N k, TauCeti.IsPLOn (σ' j) (W ⟨k, by omega⟩)) ∧
      (∀ j < N k, ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ → σ' j w ≤ σ' (j + 1) w) ∧
      (∀ v : Fin (k + 1) → ℝ, v ∈ W ⟨k + 1, by omega⟩ ↔ Fin.init v ∈ W ⟨k, by omega⟩ ∧
        σ' 0 (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ σ' (N k) (Fin.init v)) ∧
      (∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ i ≤ N k, ∀ j ≤ N k,
        (σ' i (Φ x) ≤ σ' j (Φ x) ↔ T.σ k i x ≤ T.σ k j x)) ∧
      ∀ j ≤ N k, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → IsFibPt m k hk x (T.σ k j x) →
        Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (σ' j (Φ x)) := by
  classical
  obtain ⟨M₀, -, -, hMZ, -, -⟩ := hm.mem
  have hZ := projClosed_of_mem hMZ
  have hp : ∀ j ≤ N k, ∃ p : (Fin k → ℝ) → ℝ,
      TauCeti.IsPLOn p {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} ∧
      ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → IsFibPt m k hk x (T.σ k j x) →
        Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (p x) := fun j hj ↦
    exists_partner hT hlab hm hT'' hlab'' hm' E hE hZc hW hk hΦ hΦW hinv hj
  choose! p hpPL hpP using hp
  obtain ⟨K, hK, hKs⟩ := T.poly k hk
  have hcomp : ∀ x ∈ K.space, ∀ i ≤ N k, ∀ j ≤ N k,
      x ∈ {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k i x)} →
      x ∈ {x : Fin k → ℝ | x ∈ Z ⟨k, by omega⟩ ∧ IsFibPt m k hk x (T.σ k j x)} →
      (p i x ≤ p j x ↔ T.σ k i x ≤ T.σ k j x) := fun x _ i hi j hj hxi hxj ↦
    (le_iff_of_partner hm'.mem E hZ hE hk hxi.1 hxi.2.1 hxi.2 hxj.2.1 (hpP i hi x hxi.1 hxi.2)
      (hpP j hj x hxj.1 hxj.2)).1
  obtain ⟨τ, hτPL, hτp, hτo⟩ := PLPattern.exists_transfer hK (σ := T.σ k) (M := N k)
    (fun j hj ↦ by rw [hKs]; exact T.pl k hk j hj)
    (fun j hj ↦ by rw [hKs]; exact (PLFibPt.exists_fibSet_eq hT hlab hm hZc hk hj).1)
    hpPL hcomp
  rw [hKs] at hτPL hτo
  have hsec : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ j ≤ N k,
      (Fin.snoc x (T.σ k j x) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := fun x hx j hj ↦ by
    rw [T.supp k hk, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hx, sec_le (T := T) hk hx (Nat.zero_le j) hj, sec_le (T := T) hk hx hj le_rfl⟩
  have hbd : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ b, (Fin.snoc x b : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ →
      T.σ k 0 x ≤ b ∧ b ≤ T.σ k (N k) x := fun x _ b hb ↦ by
    have := (T.supp k hk _).1 hb
    simp only [Fin.init_snoc, Fin.snoc_last] at this
    exact this.2
  -- the partners of the ends are the ends of the target fibres
  have hend : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ r,
      (Fin.snoc (Φ x) r : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ →
        τ 0 x ≤ r ∧ r ≤ τ (N k) x := by
    intro x hx r hr
    have h0 := isFibPt_of_isLeast hm.mem hk (hsec x hx 0 (Nat.zero_le _))
      (Or.inl fun b hb ↦ (hbd x hx b hb).1)
    have hN := isFibPt_of_isLeast hm.mem hk (hsec x hx (N k) le_rfl)
      (Or.inr fun b hb ↦ (hbd x hx b hb).2)
    rw [hτp 0 (Nat.zero_le _) ⟨hx, h0⟩, hτp (N k) le_rfl ⟨hx, hN⟩]
    exact ⟨(partner_isLeast hm'.mem E hZ hk hx (hpP 0 (Nat.zero_le _) x hx h0)).1
      (fun b hb ↦ (hbd x hx b hb).1) r hr,
      (partner_isLeast hm'.mem E hZ hk hx (hpP (N k) le_rfl x hx hN)).2
      (fun b hb ↦ (hbd x hx b hb).2) r hr⟩
  have hendW : ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ j ≤ N k,
      (Fin.snoc (Φ x) (τ j x) : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ := by
    intro x hx j hj
    have h0 := isFibPt_of_isLeast hm.mem hk (hsec x hx 0 (Nat.zero_le _))
      (Or.inl fun b hb ↦ (hbd x hx b hb).1)
    have hN := isFibPt_of_isLeast hm.mem hk (hsec x hx (N k) le_rfl)
      (Or.inr fun b hb ↦ (hbd x hx b hb).2)
    obtain ⟨_, h0W, -⟩ := hpP 0 (Nat.zero_le _) x hx h0
    obtain ⟨_, hNW, -⟩ := hpP (N k) le_rfl x hx hN
    rw [← hτp 0 (Nat.zero_le _) ⟨hx, h0⟩] at h0W
    rw [← hτp (N k) le_rfl ⟨hx, hN⟩] at hNW
    have hl := (T''.supp k hk _).1 h0W
    have hu := (T''.supp k hk _).1 hNW
    simp only [Fin.init_snoc, Fin.snoc_last] at hl hu
    rw [T''.supp k hk, Fin.init_snoc, Fin.snoc_last]
    have h1 := (hτo x hx 0 (Nat.zero_le _) j hj).2 (sec_le (T := T) hk hx (Nat.zero_le j) hj)
    have h2 := (hτo x hx j hj (N k) le_rfl).2 (sec_le (T := T) hk hx hj le_rfl)
    exact ⟨hl.1, hl.2.1.trans h1, h2.trans hu.2.2⟩
  refine ⟨fun j w ↦ τ j (Γ w), fun j _ ↦ (hτPL j).comp' hΓ hΓZ, fun j hj w hw ↦ ?_,
    fun v ↦ ?_, fun x hx i hi j hj ↦ ?_, fun j hj x hx hf ↦ ?_⟩
  · exact (hτo _ (hΓZ hw) j hj.le (j + 1) hj).2 (T.mono k hk j hj _ (hΓZ hw))
  · constructor
    · intro hv
      have hw := (T''.supp k hk v).1 hv |>.1
      have hx := hΓZ hw
      have hr : (Fin.snoc (Φ (Γ (Fin.init v))) (v (Fin.last k)) : Fin (k + 1) → ℝ) ∈
          W ⟨k + 1, by omega⟩ := by
        rw [hΦΓ _ hw, Fin.snoc_init_self]; exact hv
      exact ⟨hw, (hend _ hx _ hr).1, (hend _ hx _ hr).2⟩
    · rintro ⟨hw, h0, hN⟩
      have hx := hΓZ hw
      have hl := (T''.supp k hk _).1 (hendW _ hx 0 (Nat.zero_le _))
      have hu := (T''.supp k hk _).1 (hendW _ hx (N k) le_rfl)
      simp only [Fin.init_snoc, Fin.snoc_last, hΦΓ _ hw] at hl hu
      rw [T''.supp k hk]
      exact ⟨hw, hl.2.1.trans h0, hN.trans hu.2.2⟩
  · simp only [hΓΦ x hx]
    exact hτo x hx i hi j hj
  · simp only [hΓΦ x hx]
    rw [hτp j hj ⟨hx, hf⟩]
    exact hpP j hj x hx hf

/-! ### The target tower, level by level -/

section Build

variable {N N'' : ℕ → ℕ} (T : SecTower n Z N) (T'' : SecTower n W N'') (E : FramedHomeo Z W)
  (m : ∀ k : Fin (n + 1), Setoid (Z k)) (m' : ∀ k : Fin (n + 1), Setoid (W k))

/-- The properties of the target sections at the level `k` over the stage map `Φ`
(the conclusion of `exists_level`). -/
def Lvl (k : ℕ) (Φ : (Fin k → ℝ) → Fin k → ℝ) (σ' : ℕ → (Fin k → ℝ) → ℝ) : Prop :=
  ∃ hk : k < n, (∀ j ≤ N k, TauCeti.IsPLOn (σ' j) (W ⟨k, by omega⟩)) ∧
    (∀ j < N k, ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ → σ' j w ≤ σ' (j + 1) w) ∧
    (∀ v : Fin (k + 1) → ℝ, v ∈ W ⟨k + 1, by omega⟩ ↔ Fin.init v ∈ W ⟨k, by omega⟩ ∧
      σ' 0 (Fin.init v) ≤ v (Fin.last k) ∧ v (Fin.last k) ≤ σ' (N k) (Fin.init v)) ∧
    (∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ i ≤ N k, ∀ j ≤ N k,
      (σ' i (Φ x) ≤ σ' j (Φ x) ↔ T.σ k i x ≤ T.σ k j x)) ∧
    ∀ j ≤ N k, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → IsFibPt m k hk x (T.σ k j x) →
      Partner E m' k hk (Φ x) (Fin.snoc x (T.σ k j x)) (σ' j (Φ x))

/-- Placeholder sections at a level (the ends of the fibres of `T''`), used only where no
sections with the properties of `Lvl` exist, which does not happen. -/
def aux (k : ℕ) (j : ℕ) (w : Fin k → ℝ) : ℝ :=
  if j < N k then T''.σ k 0 w else T''.σ k (N'' k) w

open Classical in
/-- The chosen target sections at the level `k` over the stage map `Φ`. -/
def choice (k : ℕ) (Φ : (Fin k → ℝ) → Fin k → ℝ) : ℕ → (Fin k → ℝ) → ℝ :=
  if h : ∃ σ', Lvl T E m m' k Φ σ' then h.choose else aux (N := N) T'' k

/-- The stage maps and their inverses, built level by level from the chosen sections. -/
def stp : (k : ℕ) → ((Fin k → ℝ) → Fin k → ℝ) × ((Fin k → ℝ) → Fin k → ℝ)
  | 0 => (id, id)
  | k + 1 =>
    (fun v ↦ Fin.snoc ((stp k).1 (Fin.init v))
      (lift (St Z k) (T.σ k) (fun j x ↦ choice T T'' E m m' k (stp k).1 j ((stp k).1 x)) (N k)
        (Fin.init v) (v (Fin.last k))),
     fun w ↦ Fin.snoc ((stp k).2 (Fin.init w))
      (liftInv (St Z k) (T.σ k) (fun j x ↦ choice T T'' E m m' k (stp k).1 j ((stp k).1 x))
        (N k) ((stp k).2 (Fin.init w)) (w (Fin.last k))))

lemma aux_pl {k : ℕ} (hk : k < n) {j : ℕ} :
    TauCeti.IsPLOn (aux (N := N) T'' k j) (W ⟨k, by omega⟩) := by
  unfold aux
  by_cases h : j < N k
  · simp only [h, ite_true]; exact T''.pl k hk 0 (Nat.zero_le _)
  · simp only [h, ite_false]; exact T''.pl k hk _ le_rfl

/-- **The target tower**: the chosen sections at every level. -/
def tgt (hpt : ∀ k (hk : k < n), N k = 0 → ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ →
    T''.σ k 0 w = T''.σ k (N'' k) w) : SecTower n W N where
  σ k := choice T T'' E m m' k (stp T T'' E m m' k).1
  zero := T''.zero
  pl k hk j hj := by
    unfold choice
    split_ifs with h
    · exact h.choose_spec.2.1 j hj
    · exact aux_pl T'' hk
  mono k hk j hj w hw := by
    unfold choice
    split_ifs with h
    · exact h.choose_spec.2.2.1 j hj w hw
    · unfold aux
      by_cases h1 : j + 1 < N k
      · simp only [show j < N k by omega, h1, ite_true, le_refl]
      · simp only [hj, h1, ite_true, ite_false]
        exact sec_le (T := T'') hk hw (Nat.zero_le _) le_rfl
  supp k hk v := by
    unfold choice
    split_ifs with h
    · exact h.choose_spec.2.2.2.1 v
    · rw [T''.supp k hk v]
      unfold aux
      by_cases h0 : 0 < N k
      · simp only [h0, ite_true, lt_irrefl, ite_false]
      · simp only [h0, lt_irrefl, ite_false]
        refine and_congr_right fun hw ↦ ?_
        rw [hpt k hk (by omega) _ hw]
  poly := T''.poly

variable {T T'' E m m'}

variable (hpt : ∀ k (hk : k < n), N k = 0 → ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ →
    T''.σ k 0 w = T''.σ k (N'' k) w)

lemma tgt_σ (k : ℕ) : (tgt T T'' E m m' hpt).σ k = choice T T'' E m m' k (stp T T'' E m m' k).1 := rfl

/-- The stage maps of the construction are those of the target tower. -/
lemma stp_eq : ∀ k, (stp T T'' E m m' k).1 = SecTower.F T (tgt T T'' E m m' hpt) k ∧
    (stp T T'' E m m' k).2 = SecTower.G T (tgt T T'' E m m' hpt) k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := stp_eq k
    refine ⟨funext fun v ↦ ?_, funext fun w ↦ ?_⟩
    · rw [SecTower.F_succ, ← h1]; rfl
    · rw [SecTower.G_succ, ← h1, ← h2]; rfl

end Build

/-- Tied coincidences at one level from the pattern along the stage map (the step of
`PLTower.SecTower.ties_of_pattern`). -/
lemma tiesAt_of_pattern {N : ℕ → ℕ} {T : SecTower n Z N} {T' : SecTower n W N}
    (hTT : Ties T T) {k : ℕ} (hI : SecTower.Inv T T' k)
    (hpat : ∀ hk : k < n, ∀ x : Fin k → ℝ, x ∈ Z ⟨k, by omega⟩ → ∀ j < N k,
      (T'.σ k j (SecTower.F T T' k x) = T'.σ k (j + 1) (SecTower.F T T' k x) ↔
        T.σ k j x = T.σ k (j + 1) x)) :
    TiesAt T T' k := by
  intro hk x hx y hy hxy j hj
  have hyW : y ∈ St W k := (mem_St (by omega)).2 hy
  have hx' := hI.mapG hyW
  have hFx' : SecTower.F T T' k (SecTower.G T T' k y) = y := hI.right hyW
  have hpc : pc T.σ N k x = pc T.σ N k (SecTower.G T T' k y) := by
    rw [hxy, ← hFx', hI.pcF _ hx', hFx']
  have h1 := hTT k hk x hx _ ((mem_St (by omega)).1 hx') hpc j hj
  have h2 := hpat hk _ ((mem_St (by omega)).1 hx') j hj
  rw [hFx'] at h2
  exact h1.trans h2.symm

/-- **The level-by-level construction** (a building block for DD arXiv:2112.14700, Cor 5.6,
every `n`): under the hypotheses of `exists_level`, with `Ties T T`, at every level `k ≤ n` the
stage maps of the target tower `tgt` have the properties of `PLTower.SecTower.Inv`, they map the
part of every point of `Z k` into the part of its image under `E`, and the coincidences are tied
below `k`.  At each level the chosen sections have the properties of `Lvl` (`exists_level`), and
the invariant passes to the next level by `partner_step`. -/
theorem build {N N'' : ℕ → ℕ} {T : SecTower n Z N} (hT : SameOrder T) (hTT : Ties T T)
    {I' : Type*} {f : Z (Fin.last n) → I'}
    (hlab : ∀ z w : Z (Fin.last n), pc T.σ N n z.1 = pc T.σ N n w.1 → f z = f w)
    {m : ∀ k : Fin (n + 1), Setoid (Z k)} (hm : IsCoarsest (refiningNMeshes Z f) m)
    {T'' : SecTower n W N''} (hT'' : SameOrder T'')
    (hlab'' : ∀ z w : W (Fin.last n), pc T''.σ N'' n z.1 = pc T''.σ N'' n w.1 → g z = g w)
    {m' : ∀ k : Fin (n + 1), Setoid (W k)} (hm' : IsCoarsest (refiningNMeshes W g) m')
    (E : FramedHomeo Z W) (hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b)
    (hZc : ∀ k, IsClosed (Z k)) (hW : ∀ k, IsCompact (W k))
    (hpt : ∀ k (hk : k < n), N k = 0 → ∀ w : Fin k → ℝ, w ∈ W ⟨k, by omega⟩ →
      T''.σ k 0 w = T''.σ k (N'' k) w) :
    ∀ k (hk : k ≤ n), SecTower.Inv T (tgt T T'' E m m' hpt) k ∧
      (∀ (x : Fin k → ℝ) (hx : x ∈ Z ⟨k, by omega⟩)
        (hy : SecTower.F T (tgt T T'' E m m' hpt) k x ∈ W ⟨k, by omega⟩),
        m' ⟨k, by omega⟩ ⟨_, hy⟩ (E.e ⟨k, by omega⟩ ⟨x, hx⟩)) ∧
      ∀ j < k, TiesAt T (tgt T T'' E m m' hpt) j
  | 0, _ => by
    refine ⟨SecTower.inv_zero, fun x hx hy ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    have e : (⟨_, hy⟩ : W ⟨0, by omega⟩) = E.e ⟨0, by omega⟩ ⟨x, hx⟩ :=
      Subtype.ext (funext fun i ↦ i.elim0)
    rw [e]
  | k + 1, hk => by
    obtain ⟨hI, hQ, hTk⟩ := build hT hTT hlab hm hT'' hlab'' hm' E hE hZc hW hpt k (by omega)
    set T' := tgt T T'' E m m' hpt
    have hkn : k < n := by omega
    obtain ⟨M₀, -, -, hMZ, -, -⟩ := hm.mem
    have hZ := projClosed_of_mem hMZ
    have hXZ : St Z k = Z ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
    have hYW : St W k = W ⟨k, by omega⟩ := Set.ext fun _ ↦ mem_St (by omega)
    have hΦW : MapsTo (SecTower.F T T' k) (Z ⟨k, by omega⟩) (W ⟨k, by omega⟩) := by
      rw [← hXZ, ← hYW]; exact hI.mapF
    -- the chosen sections at the level `k`
    have hL : Lvl T E m m' k (SecTower.F T T' k) (T'.σ k) := by
      obtain ⟨σ', h1, h2, h3, h4, h5⟩ := exists_level hT hlab hm hT'' hlab'' hm' E hE hZc hW hkn
        (Φ := SecTower.F T T' k) (Γ := SecTower.G T T' k) (by rw [← hXZ]; exact hI.plF)
        (by rw [← hYW]; exact hI.plG) hΦW (by rw [← hXZ, ← hYW]; exact hI.mapG)
        (fun x hx ↦ hI.left (hXZ ▸ hx)) (fun w hw ↦ hI.right (hYW ▸ hw))
        (fun x hx ↦ hQ x hx (hΦW hx))
      have h : ∃ σ', Lvl T E m m' k (SecTower.F T T' k) σ' := ⟨σ', hkn, h1, h2, h3, h4, h5⟩
      rw [tgt_σ, (stp_eq hpt k).1]
      unfold choice
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.choose_spec
    obtain ⟨_, -, -, -, hord, hpart⟩ := hL
    have hTk' : TiesAt T T' k := tiesAt_of_pattern hTT hI fun hk' x hx j hj ↦ by
      constructor
      · intro e
        exact le_antisymm ((hord x hx j hj.le (j + 1) hj).1 e.le)
          ((hord x hx (j + 1) hj j hj.le).1 e.ge)
      · intro e
        exact le_antisymm ((hord x hx j hj.le (j + 1) hj).2 e.le)
          ((hord x hx (j + 1) hj j hj.le).2 e.ge)
    have hI' := SecTower.inv_succ hTk' hkn hI
    refine ⟨hI', fun v hv hy ↦ ?_, fun j hj ↦ ?_⟩
    · set x := Fin.init v
      have hx : x ∈ Z ⟨k, by omega⟩ := ((T.supp k hkn v).1 hv).1
      have hxSt : x ∈ St Z k := hXZ ▸ hx
      have hg := SecTower.good hTk' hkn hI
      have hℓ := (strictMono_lift hg hxSt).strictMonoOn
        {a | (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩}
      have hfib : ∀ a, (Fin.snoc x a : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ →
          IsFibPt m k hkn x a → Partner E m' k hkn (SecTower.F T T' k x) (Fin.snoc x a)
            (lift (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (SecTower.F T T' k x)) (N k) x a) := by
        intro a _ hfa
        obtain ⟨j, hj, rfl⟩ := exists_eq_of_isFibPt hT hlab hm hkn hfa
        rw [lift_sec hg hxSt hj]
        exact hpart j hj x hx hfa
      have ht : (Fin.snoc x (v (Fin.last k)) : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ := by
        rw [Fin.snoc_init_self]; exact hv
      have hFv : SecTower.F T T' (k + 1) v = Fin.snoc (SecTower.F T T' k x)
          (lift (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (SecTower.F T T' k x)) (N k) x
            (v (Fin.last k))) := rfl
      have hW' : (Fin.snoc (SecTower.F T T' k x)
          (lift (St Z k) (T.σ k) (fun j x ↦ T'.σ k j (SecTower.F T T' k x)) (N k) x
            (v (Fin.last k))) : Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ := hFv ▸ hy
      obtain ⟨_, _, hr⟩ := partner_step hm'.mem E hZ hE hkn hx (hΦW hx) (hQ x hx (hΦW hx)) hℓ
        hfib ht hW'
      have e₁ : (⟨_, hy⟩ : W ⟨k + 1, by omega⟩) = ⟨_, hW'⟩ := Subtype.ext hFv
      have e₂ : (⟨v, hv⟩ : Z ⟨k + 1, by omega⟩) = ⟨_, ht⟩ :=
        Subtype.ext (Fin.snoc_init_self v).symm
      rw [e₁, e₂]
      exact hr
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hTk j hj
      · exact hTk'

/-- **Single-point source fibres have single-point target fibres**: if the `(k+1)`-st source
stage has one section only, the target fibres over `W k` are points. -/
lemma lo_eq_hi {N N'' : ℕ → ℕ} (T : SecTower n Z N) (T'' : SecTower n W N'')
    (E : FramedHomeo Z W) (hZ : FramedHomeo.ProjClosed Z) (k : ℕ) (hk : k < n) (hN : N k = 0)
    (w : Fin k → ℝ) (hw : w ∈ W ⟨k, by omega⟩) : T''.σ k 0 w = T''.σ k (N'' k) w := by
  set x := (E.e ⟨k, by omega⟩).symm ⟨w, hw⟩
  have hEx : (E.e ⟨k, by omega⟩ ⟨x.1, x.2⟩).1 = w := by
    simp only [x, Subtype.coe_eta, Homeomorph.apply_symm_apply]
  have hmem : ∀ j ≤ N'' k, (Fin.snoc (E.e ⟨k, by omega⟩ ⟨x.1, x.2⟩).1 (T''.σ k j w) :
      Fin (k + 1) → ℝ) ∈ W ⟨k + 1, by omega⟩ := fun j hj ↦ by
    rw [hEx, T''.supp k hk, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hw, sec_le (T := T'') hk hw (Nat.zero_le j) hj, sec_le (T := T'') hk hw hj le_rfl⟩
  obtain ⟨a, ha, ea⟩ := exists_map_eq_snoc E hZ hk x.2 (hmem 0 (Nat.zero_le _))
  obtain ⟨b, hb, eb⟩ := exists_map_eq_snoc E hZ hk x.2 (hmem (N'' k) le_rfl)
  have hfib : ∀ c, (Fin.snoc x.1 c : Fin (k + 1) → ℝ) ∈ Z ⟨k + 1, by omega⟩ → c = T.σ k 0 x.1 :=
    fun c hc ↦ by
      have := (T.supp k hk _).1 hc
      simp only [Fin.init_snoc, Fin.snoc_last, hN] at this
      exact le_antisymm this.2.2 this.2.1
  have hab : (⟨_, ha⟩ : Z ⟨k + 1, by omega⟩) = ⟨_, hb⟩ :=
    Subtype.ext (by show (Fin.snoc x.1 a : Fin (k + 1) → ℝ) = Fin.snoc x.1 b
                    rw [hfib a ha, hfib b hb])
  rw [hab, eb] at ea
  have := congrArg (fun q : W ⟨k + 1, by omega⟩ ↦ q.1 (Fin.last k)) ea
  simp only [Fin.snoc_last] at this
  exact this.symm

end PLMatch

namespace PLTower

open PLMatch PLSecMesh NMesh

/-- **The section bridge** (DD arXiv:2112.14700, proof of Cor 5.6, compact supports, every `n`):
the source carries a cylindrical section tower refining the coarsest refining mesh
(`PLSecMesh.exists_secTower_coarsest`), the coarsest refining meshes correspond under the framed
homeomorphism (`NMesh.exists_coarsest_nMesh_transport`), and the target sections are built level
by level (`PLMatch.build`): at each level they take the partners of the source fibre points over
the image under the stage map built so far, and are filled in in the order of the source sections.
The coincidences are then tied, and the stage maps carry each part of the coarsest mesh of `f`
into its transport, so positions determine the labels. -/
theorem sectionBridge (n : ℕ) : SectionBridge n := by
  intro Z W I f g hf hg hM hN hc E hEfg
  obtain ⟨M, hMB, hMR⟩ := hM
  obtain ⟨M', hM'B, hM'R⟩ := hN
  have hWc : ∀ k, IsCompact (W k) := by
    intro k
    have : CompactSpace (Z k) := isCompact_iff_compactSpace.1 (hc k)
    have h := isCompact_range (continuous_subtypeVal.comp (E.e k).continuous)
    rwa [(E.e k).surjective.range_comp, Subtype.range_coe] at h
  obtain ⟨N, T, hTT, hT, hlab, -⟩ := exists_secTower_coarsest hf hMB hMR hc
  obtain ⟨N'', T'', -, hT'', hlab'', -⟩ := exists_secTower_coarsest hg hM'B hM'R hWc
  have hne : (refiningNMeshes Z f).Nonempty := ⟨_, mem_refiningNMeshes hT hlab⟩
  have hWb : FibBdd W := fibBdd_of_mem_refiningMeshesIf (mem_refiningNMeshes hT'' hlab'')
  have hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z') := fun z z' ↦ by
    rw [hEfg, hEfg]
  obtain ⟨m, hm, hm'⟩ := exists_coarsest_nMesh_transport E hWb hfg hne
  set m' := piSetoidCongr (fun k ↦ (E.e k).toEquiv) m
  have hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b := fun k a b ↦ by
    change m k ((E.e k).symm (E.e k a)) ((E.e k).symm (E.e k b)) ↔ m k a b
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have hZc : ∀ k, IsClosed (Z k) := fun k ↦ (hc k).isClosed
  obtain ⟨M₀, -, -, hMZ, -, hmf⟩ := hm.mem
  have hZ := projClosed_of_mem hMZ
  have hpt := lo_eq_hi T T'' E hZ
  have hB := build hT hTT hlab hm hT'' hlab'' hm' E hE hZc hWc hpt n le_rfl
  obtain ⟨hI, hQ, hties⟩ := hB
  refine ⟨N, T, tgt T T'' E m m' hpt, fun k hk ↦ hties k hk hk, fun z w hzw ↦ ?_⟩
  set T' := tgt T T'' E m m' hpt
  have hwS : w.1 ∈ St W n := (mem_St (by omega)).2 w.2
  have hGw := hI.mapG hwS
  have hFG : SecTower.F T T' n (SecTower.G T T' n w.1) = w.1 := hI.right hwS
  have hGZ : SecTower.G T T' n w.1 ∈ Z (Fin.last n) := (mem_St (by omega)).1 hGw
  have hpc : pc T.σ N n z.1 = pc T.σ N n (SecTower.G T T' n w.1) := by
    rw [hzw, ← hI.pcF _ hGw, hFG]
  have h1 : f z = f ⟨_, hGZ⟩ := hmf (rel_of_pc_eq hT hlab hm (Fin.last n) (y := ⟨_, hGZ⟩) hpc)
  have hFW : SecTower.F T T' n (SecTower.G T T' n w.1) ∈ W ⟨n, by omega⟩ := by
    rw [hFG]; exact w.2
  have h2 := hQ _ hGZ hFW
  have e : (⟨_, hFW⟩ : W ⟨n, by omega⟩) = w := Subtype.ext hFG
  rw [e] at h2
  obtain ⟨M₁, -, -, -, -, hmg⟩ := hm'.mem
  have h3 : g w = g (E.e _ ⟨_, hGZ⟩) := hmg h2
  rw [h1, h3, hEfg]

/-- **The section towers of the section bridge carry each cell into its transport**
(DD arXiv:2112.14700, proof of Cor 5.6, compact supports, every `n`): under the hypotheses of
`SectionBridge n`, there are section towers with tied coincidences and a coarsest refining mesh
`m'` of `g` such that, at every level, the stage map of the two towers sends every point to the
cell of `m'` of its image under `E`.  This is `PLMatch.build` at every level. -/
theorem exists_secTowers_sameCells {n : ℕ} {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type}
    {f : Z (Fin.last n) → I} {g : W (Fin.last n) → I} (hf : IsPLStrat f) (hg : IsPLStrat g)
    (hM : ∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f)
    (hN : ∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) (hc : ∀ k, IsCompact (Z k))
    (E : FramedHomeo Z W) (hEfg : ∀ z, g (E.e _ z) = f z) :
    ∃ (N : ℕ → ℕ) (T : SecTower n Z N) (T' : SecTower n W N)
      (m' : ∀ k : Fin (n + 1), Setoid (W k)), IsCoarsest (refiningNMeshes W g) m' ∧
        Ties T T' ∧ ∀ (k : Fin (n + 1)) (z : Z k) (hy : SecTower.F T T' k z.1 ∈ W k),
          m' k ⟨_, hy⟩ (E.e k z) := by
  obtain ⟨M, hMB, hMR⟩ := hM
  obtain ⟨M', hM'B, hM'R⟩ := hN
  have hWc : ∀ k, IsCompact (W k) := by
    intro k
    have : CompactSpace (Z k) := isCompact_iff_compactSpace.1 (hc k)
    have h := isCompact_range (continuous_subtypeVal.comp (E.e k).continuous)
    rwa [(E.e k).surjective.range_comp, Subtype.range_coe] at h
  obtain ⟨N, T, hTT, hT, hlab, -⟩ := exists_secTower_coarsest hf hMB hMR hc
  obtain ⟨N'', T'', -, hT'', hlab'', -⟩ := exists_secTower_coarsest hg hM'B hM'R hWc
  have hne : (refiningNMeshes Z f).Nonempty := ⟨_, mem_refiningNMeshes hT hlab⟩
  have hWb : FibBdd W := fibBdd_of_mem_refiningMeshesIf (mem_refiningNMeshes hT'' hlab'')
  have hfg : ∀ z z', f z = f z' ↔ g (E.e _ z) = g (E.e _ z') := fun z z' ↦ by
    rw [hEfg, hEfg]
  obtain ⟨m, hm, hm'⟩ := exists_coarsest_nMesh_transport E hWb hfg hne
  set m' := piSetoidCongr (fun k ↦ (E.e k).toEquiv) m
  have hE : ∀ k a b, m' k (E.e k a) (E.e k b) ↔ m k a b := fun k a b ↦ by
    change m k ((E.e k).symm (E.e k a)) ((E.e k).symm (E.e k b)) ↔ m k a b
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have hZc : ∀ k, IsClosed (Z k) := fun k ↦ (hc k).isClosed
  obtain ⟨M₀, -, -, hMZ, -, -⟩ := hm.mem
  have hpt := lo_eq_hi T T'' E (projClosed_of_mem hMZ)
  have hB := build hT hTT hlab hm hT'' hlab'' hm' E hE hZc hWc hpt
  exact ⟨N, T, tgt T T'' E m m' hpt, m', hm', fun k hk ↦ (hB n le_rfl).2.2 k hk hk,
    fun k z hy ↦ (hB k.1 (by omega)).2.1 z.1 z.2 hy⟩

end PLTower

namespace NMesh

/-- **The flat framed Hauptvermutung for compact supports** in every dimension
(DD arXiv:2112.14700, Cor 5.6, without the homotopy, compact supports). -/
theorem flatFramedHauptvermutungCompact (n : ℕ) : FlatFramedHauptvermutungCompact n :=
  PLTower.flatFramedHauptvermutungCompact_of_sectionBridge (PLTower.sectionBridge n)

/-- **The flat framed Hauptvermutung for compact supports, cell by cell** (DD arXiv:2112.14700,
Cor 5.6, compact supports, every `n`, the step of its proof before the homotopy): the piecewise
linear framed homeomorphism `E'` replacing `E` can be chosen to send every point, at every stage,
into the same cell of the coarsest refining mesh of `g` as `E` does.  So `E` and `E'` induce the
same map of coarsest refining meshes.  The stage maps of `PLTower.SecTower.exists_framedHomeo` are
those of `PLTower.exists_secTowers_sameCells`; the labels are kept since the coarsest refining mesh
refines `g`, and the coarsest refining mesh is unique. -/
theorem flatFramedHauptvermutungCompact_sameCells {n : ℕ}
    {Z W : ∀ k : Fin (n + 1), Set (Fin k → ℝ)} {I : Type} {f : Z (Fin.last n) → I}
    {g : W (Fin.last n) → I} (hf : IsPLStrat f) (hg : IsPLStrat g)
    (hM : ∃ M : NMesh n, M.IsBundleTower ∧ M.Refines Z f)
    (hN : ∃ N : NMesh n, N.IsBundleTower ∧ N.Refines W g) (hc : ∀ k, IsCompact (Z k))
    (E : FramedHomeo Z W) (hE : ∀ z, g (E.e _ z) = f z) :
    ∃ E' : FramedHomeo Z W, E'.IsPL ∧ (∀ z, g (E'.e _ z) = f z) ∧
      ∀ m' : ∀ k : Fin (n + 1), Setoid (W k), IsCoarsest (refiningNMeshes W g) m' →
        ∀ k (z : Z k), m' k (E'.e k z) (E.e k z) := by
  obtain ⟨N, T, T', m', hm', hT, hQ⟩ := PLTower.exists_secTowers_sameCells hf hg hM hN hc E hE
  obtain ⟨E', hE', -, hF⟩ := T.exists_framedHomeo hT
  have hc' : ∀ k (z : Z k), m' k (E'.e k z) (E.e k z) := fun k z ↦ by
    have hy : PLTower.SecTower.F T T' k z.1 ∈ W k := hF k z ▸ (E'.e k z).2
    have e : E'.e k z = ⟨_, hy⟩ := Subtype.ext (hF k z)
    rw [e]; exact hQ k z hy
  obtain ⟨M₁, -, -, -, -, hmg⟩ := hm'.mem
  refine ⟨E', hE', fun z ↦ (hmg (hc' _ z)).trans (hE z), fun m'' hm'' k z ↦ ?_⟩
  rw [hm''.unique hm']
  exact hc' k z

end NMesh

end FCT.Mesh
