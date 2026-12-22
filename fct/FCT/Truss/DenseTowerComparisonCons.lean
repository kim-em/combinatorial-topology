module

public import FCT.Tangle.PullMaps

/-!
# Coarsenings of snoc towers in cons form (B4, PR 4 of `wt/briefs/N-fct-tower.md`)

FCT defines tower coarsenings levelwise along the snoc recursion (`STower.IsCoarsening`: a
coarsening of the lower towers and, over it, a coarsening of the top bundles).  Diagram's dense
towers recurse the other way.  `TC (n + 1) E` first coarsens the upper levels over the fixed total
poset of the first bundle (`unfold`), and then coarsens the first bundle.  This file describes
FCT's coarsenings in that cons form, using the coarsenings over a base map, pullbacks and their
universal property from `FCT.Tangle.PullMaps` (`STower.IsCoarseningOver`, `STower.pull`,
`isCoarseningOver_pullMap`, `IsCoarseningOver.lift`).

## Main declarations

* **`STower.isCoarsening_cons_iff`**: a coarsening of `cons p T` to `cons p' T'` is a coarsening
  `c` of the first bundles over the fixed base `B` together with a coarsening of the upper towers
  over the total map of `c`.  The proof is a snoc induction, since `cons p (snoc T q)` is
  `snoc (cons p T) q`.
* `STower.IsCoarseningOver.surjective`: over a surjective base map, total maps are surjective.
* **`STower.isCoarsening_cons_iff_pull`**: the same with the upper part factored through the
  pullback: a fixed-base coarsening of the upper tower into `T'.pull c` followed by the pullback
  projection.  This is the decomposition `TC (n + 1) E = Σ R' : TC n (unfold E), …`.
-/

@[expose] public section

namespace FCT.Truss

namespace STower

universe u

variable {B : PartOrd.{u}}

/-- **Coarsenings of cons towers**: a coarsening of `cons p T` to `cons p' T'` is a fixed-base
coarsening `c` of the first bundles together with a coarsening of the upper towers over the total
map of `c`. -/
theorem isCoarsening_cons_iff {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'} {n : ℕ}
    {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'} :
    (cons p T).IsCoarsening (cons p' T') f ↔
      ∃ c : Bundle.Hom p p', c.IsCoarsening ∧ T.IsCoarseningOver T' c.toFun f := by
  induction T generalizing F' with
  | base =>
    cases T'
    constructor
    · rintro ⟨a, ha, c, rfl, hc⟩
      obtain rfl : a = OrderHom.id := ha
      exact ⟨⟨c.toFun, c.proj_toFun, c.frame_mono⟩, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨OrderHom.id, rfl, c.toHomOver, rfl, hc⟩
  | snoc T q ih =>
    cases T' with | snoc T' q' =>
    change (snoc (cons p T) q).IsCoarsening (snoc (cons p' T') q') f ↔ _
    rw [isCoarsening_snoc_iff]
    simp only [ih]
    constructor
    · rintro ⟨a, ⟨c, hc, ha⟩, d, hd, hd'⟩
      exact ⟨c, hc, a, ha, d, hd, hd'⟩
    · rintro ⟨c, hc, a, ha, d, hd, hd'⟩
      exact ⟨a, ⟨c, hc, ha⟩, d, hd, hd'⟩

/-- Total maps of coarsenings over a surjective base map are surjective. -/
theorem IsCoarseningOver.surjective {E E' : PartOrd.{u}} {g : E →o E'}
    (hg : Function.Surjective g) {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F}
    {T' : STower E' n F'} {f : F →o F'} (hf : T.IsCoarseningOver T' g f) :
    Function.Surjective f := by
  induction T generalizing F' with
  | base =>
    cases T'
    obtain rfl : f = g := hf
    exact hg
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    exact hc.surjective (ih ha)

/-- **Coarsenings of cons towers through the pullback**: a coarsening of `cons p T` to
`cons p' T'` is a fixed-base coarsening `c` of the first bundles, a fixed-base coarsening `f₁` of
the upper tower `T` into the pullback `T'.pull c`, and the pullback projection. -/
theorem isCoarsening_cons_iff_pull {E E' : PartOrd.{u}} {p : Bundle B E} {p' : Bundle B E'}
    {n : ℕ} {F F' : PartOrd.{u}} {T : STower E n F} {T' : STower E' n F'} {f : F →o F'} :
    (cons p T).IsCoarsening (cons p' T') f ↔
      ∃ c : Bundle.Hom p p', c.IsCoarsening ∧ ∃ f₁ : F →o pullTop T' c.toFun,
        T.IsCoarsening (T'.pull c.toFun) f₁ ∧ (pullMap T' c.toFun).comp f₁ = f := by
  rw [isCoarsening_cons_iff]
  refine exists_congr fun c => and_congr Iff.rfl ⟨fun h => ?_, ?_⟩
  · obtain ⟨f₁, h₁, e⟩ := h.lift c.toFun OrderHom.id rfl
    exact ⟨f₁, isCoarseningOver_id_iff.1 h₁, e⟩
  · rintro ⟨f₁, h₁, rfl⟩
    exact (isCoarseningOver_id_iff.2 h₁).comp (isCoarseningOver_pullMap T' c.toFun)

end STower

end FCT.Truss
