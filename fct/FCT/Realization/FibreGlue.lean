module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluing maps along projections with connected fibres

The topological core of the gluing step in the "only if" direction of DD Cor 4.134 (Dorn–Douglas,
*Framed combinatorial topology*, DD arXiv:2112.14700), for framed subdivisions whose cellwise maps
are levelwise injective (`FCT.Mesh.FramedSubdivInjCoarsening`). A level map of the wanted mesh
coarsening is the map `g` with `g ∘ π = π' ∘ F`, where `π`, `π'` are the projections of the top
total spaces to a level and `F` is the subdivision. These statements say when such a `g` exists
and is a homeomorphism; they use only finitely many closed pieces (the closed cells) on which the
data is known.

* **`eq_of_isPreconnected_fibre`** (well defined): a map constant along `π` on each of finitely
  many closed pieces covering a space is constant along `π`, if the fibres of `π` are
  preconnected.
* **`injective_of_isPreconnected_fibre`** (injective): if `g ∘ π = π' ∘ F` with `F` a
  homeomorphism, `π` continuous and surjective, the fibres of `π'` preconnected and the target
  of `π` a T1 space, then `g` is injective as soon as it is injective on each of finitely many
  pieces covering the target of `π`. The preimage of a point under `g` is preconnected, hence a
  single point or infinite, and an infinite set meets some piece in two points.
* `exists_ne_mem_of_isPreconnected`: a preconnected T1 set with two points, covered by finitely
  many sets, has two points in one of them.
* **`isPreconnected_preimage_of_isClosedMap`**: preimages of preconnected sets under closed
  surjections with preconnected fibres are preconnected.
* **`exists_homeomorph_of_isPreconnected_fibre`**: under the same hypotheses, with `M` compact,
  `N`, `N'` Hausdorff and `π'` surjective, `g` is a homeomorphism; it is continuous because `π`
  is a quotient map.
-/

@[expose] public section

open Set

namespace FCT.Mesh

variable {M M' N N' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
  [TopologicalSpace N']

omit [TopologicalSpace N] in
/-- **Maps constant along `π` on finitely many closed pieces are constant along `π`**, when the
fibres of `π` are preconnected. -/
theorem eq_of_isPreconnected_fibre {π : M → N} {f : M → X}
    (hfib : ∀ z, IsPreconnected (π ⁻¹' {z})) {ι : Type*} [Finite ι] (C : ι → Set M)
    (hC : ∀ i, IsClosed (C i)) (hcov : ∀ p, ∃ i, p ∈ C i)
    (hconst : ∀ i, ∀ p ∈ C i, ∀ p' ∈ C i, π p = π p' → f p = f p') {p p' : M}
    (h : π p = π p') : f p = f p' := by
  by_contra hne
  set Φ := π ⁻¹' {π p}
  let I₁ : Set ι := {i | ∃ q ∈ C i, π q = π p ∧ f q = f p}
  let I₂ : Set ι := {i | ∃ q ∈ C i, π q = π p ∧ f q ≠ f p}
  have hcl₁ : IsClosed (⋃ i ∈ I₁, C i) := I₁.toFinite.isClosed_biUnion fun i _ => hC i
  have hcl₂ : IsClosed (⋃ i ∈ I₂, C i) := I₂.toFinite.isClosed_biUnion fun i _ => hC i
  have hsub : Φ ⊆ (⋃ i ∈ I₁, C i) ∪ ⋃ i ∈ I₂, C i := by
    intro q hq
    obtain ⟨i, hi⟩ := hcov q
    by_cases hfq : f q = f p
    · exact Or.inl (mem_biUnion (x := i) ⟨q, hi, hq, hfq⟩ hi)
    · exact Or.inr (mem_biUnion (x := i) ⟨q, hi, hq, hfq⟩ hi)
  have hp₁ : (Φ ∩ ⋃ i ∈ I₁, C i).Nonempty := by
    obtain ⟨i, hi⟩ := hcov p
    exact ⟨p, rfl, mem_biUnion (x := i) ⟨p, hi, rfl, rfl⟩ hi⟩
  have hp₂ : (Φ ∩ ⋃ i ∈ I₂, C i).Nonempty := by
    obtain ⟨i, hi⟩ := hcov p'
    exact ⟨p', h.symm, mem_biUnion (x := i) ⟨p', hi, h.symm, fun e => hne e.symm⟩ hi⟩
  obtain ⟨q, hq, hq₁, hq₂⟩ :=
    (isPreconnected_closed_iff.1 (hfib (π p))) _ _ hcl₁ hcl₂ hsub hp₁ hp₂
  obtain ⟨i, ⟨q₁, hq₁C, hq₁π, hq₁f⟩, hqi⟩ := mem_iUnion₂.1 hq₁
  obtain ⟨j, ⟨q₂, hq₂C, hq₂π, hq₂f⟩, hqj⟩ := mem_iUnion₂.1 hq₂
  have hqπ : π q = π p := hq
  exact hq₂f ((hconst j q₂ hq₂C q hqj (hq₂π.trans hqπ.symm)).trans
    ((hconst i q hqi q₁ hq₁C (hqπ.trans hq₁π.symm)).trans hq₁f))

/-- A preconnected set with two distinct points in a T1 space is infinite. -/
lemma infinite_of_isPreconnected_of_ne [TopologicalSpace X] [T1Space X] {S : Set X}
    (hS : IsPreconnected S) {z z' : X} (hz : z ∈ S) (hz' : z' ∈ S) (hne : z ≠ z') : S.Infinite := by
  intro hfin
  obtain ⟨w, hwS, hw, hw'⟩ := (isPreconnected_closed_iff.1 hS) {z} (S \ {z}) isClosed_singleton
    (hfin.subset sdiff_subset).isClosed (fun x hx => by
      by_cases h : x = z
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩) ⟨z, hz, rfl⟩ ⟨z', hz', hz', hne.symm⟩
  exact hw'.2 hw

/-- **Two points of one piece**: a preconnected set with two distinct points in a T1 space,
covered by finitely many sets, has two distinct points in one of them. -/
lemma exists_ne_mem_of_isPreconnected [TopologicalSpace X] [T1Space X] {S : Set X}
    (hS : IsPreconnected S) {z z' : X} (hz : z ∈ S) (hz' : z' ∈ S) (hne : z ≠ z') {ι : Type*}
    [Finite ι] (A : ι → Set X) (hcov : ∀ w ∈ S, ∃ i, w ∈ A i) :
    ∃ i, ∃ a ∈ A i ∩ S, ∃ b ∈ A i ∩ S, a ≠ b := by
  have hSinf := infinite_of_isPreconnected_of_ne hS hz hz' hne
  have hU : S = ⋃ i, A i ∩ S := by
    ext w
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hw => (hcov w hw).imp fun _ hi => ⟨hi, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
  obtain ⟨i, hi⟩ : ∃ i, (A i ∩ S).Infinite := by
    by_contra hall
    exact hSinf (hU ▸ finite_iUnion fun i => not_infinite.1 fun h => hall ⟨i, h⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hi.nontrivial
  exact ⟨i, a, ha, b, hb, hab⟩

omit [TopologicalSpace N'] in
/-- **Preimages of preconnected sets under closed surjections with preconnected fibres are
preconnected.** -/
theorem isPreconnected_preimage_of_isClosedMap {π : M → N} (hπ : IsClosedMap π)
    (hπs : Function.Surjective π) (hfib : ∀ z, IsPreconnected (π ⁻¹' {z})) {S : Set N}
    (hS : IsPreconnected S) : IsPreconnected (π ⁻¹' S) := by
  rw [isPreconnected_closed_iff] at hS ⊢
  rintro U V hU hV hsub ⟨p, hpS, hpU⟩ ⟨q, hqS, hqV⟩
  obtain ⟨z, hzS, ⟨u, hu, rfl⟩, ⟨v, hv, hvz⟩⟩ := hS (π '' U) (π '' V) (hπ U hU) (hπ V hV)
    (fun z hz => by
      obtain ⟨r, rfl⟩ := hπs z
      exact (hsub hz).imp (mem_image_of_mem π) (mem_image_of_mem π))
    ⟨π p, hpS, p, hpU, rfl⟩ ⟨π q, hqS, q, hqV, rfl⟩
  have hfS : π ⁻¹' {π u} ⊆ π ⁻¹' S := fun r hr => by
    have : π r = π u := hr
    rw [mem_preimage, this]
    exact hzS
  obtain ⟨w, hw, hwU, hwV⟩ := (isPreconnected_closed_iff.1 (hfib (π u))) U V hU hV
    (hfS.trans hsub) ⟨u, rfl, hu⟩ ⟨v, hvz, hv⟩
  exact ⟨w, hfS hw, hwU, hwV⟩

omit [TopologicalSpace N'] in
/-- **The glued map is injective** if it is injective on each of finitely many pieces covering
its source, the fibres of `π'` are preconnected, `F` is a homeomorphism and `π` is continuous
and surjective. -/
theorem injective_of_isPreconnected_fibre [T1Space N] {π : M → N} {π' : M' → N'} (F : M ≃ₜ M')
    {g : N → N'} (hg : ∀ p, g (π p) = π' (F p)) (hπ : Continuous π)
    (hπs : Function.Surjective π) (hfib : ∀ x, IsPreconnected (π' ⁻¹' {x})) {ι : Type*}
    [Finite ι] (A : ι → Set N) (hcov : ∀ z, ∃ i, z ∈ A i) (hinj : ∀ i, InjOn g (A i)) :
    Function.Injective g := by
  intro z z' hzz
  by_contra hne
  set S := g ⁻¹' {g z}
  have hS : π ⁻¹' S = F.symm '' (π' ⁻¹' {g z}) := by
    rw [F.image_symm]
    ext p
    simp [S, hg]
  have hpre : IsPreconnected (π ⁻¹' S) := by
    rw [hS]
    exact (hfib _).image _ F.symm.continuous.continuousOn
  have hSc : IsPreconnected S := by
    have := hpre.image π hπ.continuousOn
    rwa [image_preimage_eq S hπs] at this
  have hSinf : S.Infinite := infinite_of_isPreconnected_of_ne hSc rfl hzz.symm hne
  have hU : S = ⋃ i, A i ∩ S := by
    ext w
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hw => (hcov w).imp fun _ hi => ⟨hi, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
  obtain ⟨i, hi⟩ : ∃ i, (A i ∩ S).Infinite := by
    by_contra hall
    exact hSinf (hU ▸ finite_iUnion fun i => not_infinite.1 fun h => hall ⟨i, h⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hi.nontrivial
  exact hab (hinj i ha.1 hb.1 (ha.2.trans hb.2.symm))

/-- **The glued map is a homeomorphism**: under the hypotheses of
`injective_of_isPreconnected_fibre`, if moreover `M` is compact, `N` and `N'` are Hausdorff and
`π'` is surjective, then `g` is the underlying map of a homeomorphism. -/
theorem exists_homeomorph_of_isPreconnected_fibre [CompactSpace M] [T2Space N] [T2Space N']
    {π : M → N} {π' : M' → N'} (F : M ≃ₜ M') {g : N → N'} (hg : ∀ p, g (π p) = π' (F p))
    (hπ : Continuous π) (hπ' : Continuous π') (hπs : Function.Surjective π)
    (hπs' : Function.Surjective π') (hfib : ∀ x, IsPreconnected (π' ⁻¹' {x})) {ι : Type*}
    [Finite ι] (A : ι → Set N) (hcov : ∀ z, ∃ i, z ∈ A i) (hinj : ∀ i, InjOn g (A i)) :
    ∃ e : N ≃ₜ N', ∀ z, e z = g z := by
  have hq : Topology.IsQuotientMap π :=
    hπ.isClosedMap.isQuotientMap hπ hπs
  have hgc : Continuous g := hq.continuous_iff.2 (by
    have : g ∘ π = π' ∘ F := funext hg
    rw [this]
    exact hπ'.comp F.continuous)
  have hinj' := injective_of_isPreconnected_fibre F hg hπ hπs hfib A hcov hinj
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨q, rfl⟩ := hπs' x
    exact ⟨π (F.symm q), by rw [hg, F.apply_symm_apply]⟩
  have : CompactSpace N := hπs.compactSpace hπ
  exact ⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj', hsurj⟩), fun _ => rfl⟩

end FCT.Mesh
