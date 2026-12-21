module

public import FCT.Truss.LabelledBundleCoarsening

/-!
# Base change of labelled normal forms along arbitrary base maps

`FCT.Truss.LabelledBundleCoarsening` proves Wei's 2.38 (`Bundle.Hom.IsNormalising.pullback`): the
pullback of a normal form along an *open* base map `G : B' →o B` is a normal form.  This file
treats an arbitrary monotone `G` (`docs/ReferenceResults.md` row `CN5`, "base change").

* `Bundle.mem_closure_of_mem_closure_pullback`: for every `G`, the closure of a pulled-back family
  is contained in the pullback of the closure.  Openness is needed only for the converse.
* `Bundle.Hom.IsNormalising.existsUnique_comparison`: **the comparison map**.  If `q` normalises
  `(p, L)` and `n` normalises `(G^* p, G^* L)`, then `n` factors uniquely through `G^* q` by a
  labelled coarsening.  In other words, the normal form of the pullback is a coarsening of the
  pullback of the normal form.
* `Bundle.Hom.IsNormalising.pullback_iff`: `G^* q` is a normal form iff the converse closure
  inclusion holds, that is, iff closures commute with pullback along `G`.
* `Bundle.not_isNormalising_pullback_normalMap`: **openness cannot be dropped**.  Pulling the
  forced-level example of `FCT.Truss.LabelledBundleCoarsening` back along the non-open inclusion
  of the top point `1 : Fin 2` gives a pullback of a normal form that is not a normal form.  Its
  target fibre keeps the singular element forced by the source fibre, which is no longer there.

Wei's development states only the open case; none of it was consulted for this file.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {E' : Type u}
  [PartialOrder E'] {C : Type u₁} [Category.{v₁} C]
  {p : Bundle B E} {L : E ⥤ C} {B' : Type u} [PartialOrder B'] (G : B' →o B)

/-- **Closures pull back one way along any base map**: the closure of a pulled-back family is
contained in the pullback of the closure. -/
theorem mem_closure_of_mem_closure_pullback (R : ∀ x, Set {e : E // p.proj e = x}) {x' : B'}
    (t : {z : PullTotal p G // z.1.1 = x'})
    (h : t ∈ (p.pullback G).closure (fun y' => pullFibreIso G p y' ⁻¹' R (G y')) x') :
    pullFibreIso G p x' t ∈ p.closure R (G x') := by
  obtain ⟨⟨⟨y, e⟩, hy⟩, rfl⟩ := t
  obtain ⟨_, s, hs, hR, hst⟩ := h
  exact ⟨_, pullFibreIso G p _ s, hs, hR, hst.2⟩

/-- The nontrivially labelled family of the pullback, as a pulled-back family. -/
lemma nonTriv_pullback :
    (p.pullback G).nonTriv (p.pullLabel G L) =
      fun y' => pullFibreIso G p y' ⁻¹' p.nonTriv L (G y') :=
  funext fun _ => Set.ext fun a => mem_nonTriv_pullback G a

variable {p' : Bundle B E'} {q : Hom p p'} {L' : E' ⥤ C}

/-- **The comparison map, for any base map**: if `q` normalises `(p, L)` and `n` normalises the
pullback `(G^* p, G^* L)`, then `n` factors uniquely through the pullback `G^* q` of the normal
form by a labelled coarsening. -/
theorem Hom.IsNormalising.existsUnique_comparison (hq : q.IsNormalising L L') {N : Type u}
    [PartialOrder N] {pN : Bundle B' N} {LN : N ⥤ C} {n : Hom (p.pullback G) pN}
    (hn : n.IsNormalising (p.pullLabel G L) LN) :
    ∃! h : Hom (p'.pullback G) pN, h.IsLabelledCoarsening (p'.pullLabel G L') LN ∧
      ∀ a, h.toFun ((q.pullback G).toFun a) = n.toFun a :=
  hn.2 _ _ _ _ ⟨hq.1.1.pullback G, hq.1.2.pullback G⟩

/-- **When is the pullback of a normal form a normal form?**  Exactly when closures commute with
pullback along `G`: every element of the pulled-back closure of the nontrivially labelled family
lies in the closure of the pulled-back family.  The other inclusion always holds
(`mem_closure_of_mem_closure_pullback`). -/
theorem Hom.IsNormalising.pullback_iff (hq : q.IsNormalising L L') :
    (q.pullback G).IsNormalising (p.pullLabel G L) (p'.pullLabel G L') ↔
      ∀ (x' : B') (t : {z : PullTotal p G // z.1.1 = x'}),
        pullFibreIso G p x' t ∈ p.closure (p.nonTriv L) (G x') →
          t ∈ (p.pullback G).closure ((p.pullback G).nonTriv (p.pullLabel G L)) x' := by
  have hret := (Hom.isNormalising_iff_retFam_eq_closure hq.1).1 hq
  rw [Hom.isNormalising_iff_retFam_eq_closure ⟨hq.1.1.pullback G, hq.1.2.pullback G⟩]
  have key : ∀ x' (t : {z : PullTotal p G // z.1.1 = x'}),
      t ∈ (q.pullback G).retFam x' ↔ pullFibreIso G p x' t ∈ p.closure (p.nonTriv L) (G x') :=
    fun x' t => (Hom.mem_retFam_pullback G q t).trans (by rw [hret])
  have fwd : ∀ x' (t : {z : PullTotal p G // z.1.1 = x'}),
      t ∈ (p.pullback G).closure ((p.pullback G).nonTriv (p.pullLabel G L)) x' →
        pullFibreIso G p x' t ∈ p.closure (p.nonTriv L) (G x') := fun x' t ht => by
    rw [nonTriv_pullback] at ht
    exact mem_closure_of_mem_closure_pullback G _ t ht
  constructor
  · intro h x' t ht
    rw [← h x']
    exact (key x' t).2 ht
  · intro h x'
    ext t
    exact ⟨fun ht => h x' t ((key x' t).1 ht), fun ht => (key x' t).2 (fwd x' t ht)⟩

end Bundle

/-! ### Checks: openness cannot be dropped -/

section Checks

open Coord

/-- The inclusion of the top point `1 : Fin 2`; it is not open, since `0 ≤ 1` is not in its
image. -/
def topPoint : Fin 1 →o Fin 2 := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- No element of the target fibre of `idCollage` is nontrivially labelled by `forcedLabel`. -/
lemma notMem_nonTriv_one (s : {e : Collage (idBordism 3 1) // idCollage.proj e = 1}) :
    s ∉ idCollage.nonTriv forcedLabel 1 := by
  obtain ⟨a | b, hs⟩ := s
  · exact absurd (show (0 : Fin 2) = 1 from hs) (by decide)
  rintro ⟨-, h⟩
  refine h fun r _ => ⟨?_, Subsingleton.elim _ _⟩
  obtain ⟨a | b', hr⟩ := r
  · exact absurd (show (0 : Fin 2) = 1 from hr) (by decide)
  · rfl

/-- **The pullback of a normal form along a non-open map need not be a normal form.**  Over the
top point the pulled-back labelling is trivial, so the normal form of the pullback retains no
singular element, while the pullback of the normal form of `(idCollage, forcedLabel)` retains the
singular element `tgtSing` that the source fibre forced. -/
theorem not_isNormalising_pullback_normalMap :
    ¬ ((idCollage.normalMap forcedLabel).pullback topPoint).IsNormalising
      (idCollage.pullLabel topPoint forcedLabel)
      ((idCollage.quot _ (Bundle.closure_isForwardStable _)).pullLabel topPoint
        (idCollage.normalLabel forcedLabel)) := by
  rw [Bundle.Hom.IsNormalising.pullback_iff topPoint (idCollage.normalMap_isNormalising _)]
  intro h
  obtain ⟨_, s, -, hR, -⟩ :=
    h 0 ((Bundle.pullFibreIso topPoint idCollage 0).symm tgtSing) tgtSing_mem_closure
  rw [Bundle.nonTriv_pullback] at hR
  exact notMem_nonTriv_one _ hR

end Checks

end FCT.Truss
