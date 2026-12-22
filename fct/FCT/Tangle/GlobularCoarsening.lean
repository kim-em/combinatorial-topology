module

public import FCT.Tangle.Hereditary

/-!
# Globularity is invariant under coarsenings (Wei's thesis Thm 4.31)

Full globularity (Def 4.14) of a fibrewise-open tower is invariant under labelled coarsenings in
both directions (TT `GlobularInvariance.coarsening_iff`, `GlobularCoarsening.globular_of_coarsening`).
A coarsening `A → D` splits at every level into a coarsening of the lower parts and a coarsening
of the upper parts over it (`STower.exists_isCoarsening_split`).  Over an arrow of the lower part
of `A`, the pulled-back upper part of `A` coarsens onto the pulled-back upper part of `D` over the
image arrow (`LSTower.exists_pullArrow`), and refinements have the normal forms of
their coarsenings, so local triviality is read on either side (`locallyTrivial_iff_of_coarseningOver`).
Regular cells go to regular cells, and every arrow between regular cells of `D` lifts to an arrow
between regular cells of `A` (`STower.exists_regular_lift`, TT `regular_arrow_lift`).

## Main declarations

* `OneTrussStr.Hom.exists_regular_preimage` (TT `regular_preimage`).
* `STower.exists_isCoarsening_split`, `STower.exists_regular_lift`.
* `LSTower.exists_pullArrow`, `LSTower.locallyTrivial_iff_of_coarseningOver`.
* **`LSTower.globular_iff_of_coarsening`**, `globularAt_iff_of_coarsening`, `globular_iff_of_isom`,
  `globular_castHeight_iff`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace OneTrussStr

variable {T S : Type*} [PartialOrder T] [PartialOrder S] {X : OneTrussStr T} {Y : OneTrussStr S}

/-- **Regular elements have regular preimages under coarsenings of open 1-trusses** (TT
`regular_preimage`): a singular preimage has a regular frame neighbour below it, which maps
below a regular, hence onto it. -/
theorem Hom.exists_regular_preimage {F : Hom X Y} (hF : F.IsCoarsening) (hX : X.IsOpen) {y : S}
    (hy : Y.dim y = 1) : ∃ x, X.dim x = 1 ∧ F.toFun x = y := by
  obtain ⟨x, rfl⟩ := hF.2 y
  rcases Fin.exists_fin_two.1 ⟨X.dim x, rfl⟩ with h0 | h1
  · obtain ⟨b, hb⟩ := (hX x h0).1
    obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hb
    have hadj : X.FAdj c x := Or.inl hc
    have hcd : X.dim c = 1 := by
      have := X.dim_ne_of_fAdj hadj
      rw [h0] at this
      rcases Fin.exists_fin_two.1 ⟨X.dim c, rfl⟩ with h | h
      · exact absurd h this
      · exact h
    have hlt : c < x := X.lt_iff.2 ⟨hadj, hcd⟩
    refine ⟨c, hcd, ?_⟩
    rcases (F.face_mono hlt.le).eq_or_lt with h | h
    · exact h
    · have := (Y.dim_of_lt h).2
      rw [hy] at this
      exact absurd this (by decide)
  · exact ⟨x, h1, rfl⟩

end OneTrussStr

namespace STower

variable {B : PartOrd.{u}}

/-- **Coarsenings split at every level**: into a coarsening of the lower parts and a coarsening
of the upper parts over it. -/
theorem exists_isCoarsening_split {n : ℕ} : ∀ (k : ℕ) {F F' : PartOrd.{u}}
    {T : STower B (n + k) F} {T' : STower B (n + k) F'} {f : F →o F'}, T.IsCoarsening T' f →
    ∃ m : midTop k T →o midTop k T', (lowerPart k T).IsCoarsening (lowerPart k T') m ∧
      (upperPart k T).IsCoarseningOver (upperPart k T') m f
  | 0, _, _, _, _, f, hf => ⟨f, hf, rfl⟩
  | k + 1, _, _, .snoc T p, .snoc T' p', _, hf => by
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    obtain ⟨m, hm, hu⟩ := exists_isCoarsening_split k ha
    exact ⟨m, hm, a, hu, c, rfl, hc⟩

/-- **Arrows between regular cells lift through coarsenings** (TT `regular_arrow_lift`). -/
theorem exists_regular_lift {n : ℕ} {M M' : PartOrd.{u}} {S : STower B (n + 1) M}
    {S' : STower B (n + 1) M'} {m : M →o M'} (hm : S.IsCoarsening S' m)
    (hS : ∀ x, (S.topBundle.fibre x).IsOpen) {a b : M'} (ha : S'.topBundle.dim a = 1)
    (hb : S'.topBundle.dim b = 1) (hab : a ≤ b) :
    ∃ x y : M, S.topBundle.dim x = 1 ∧ S.topBundle.dim y = 1 ∧ x ≤ y ∧ m x = a ∧ m y = b := by
  cases S with | snoc T p =>
  cases S' with | snoc T' p' =>
  obtain ⟨g, hg, c, rfl, hc⟩ := hm
  obtain ⟨c₀, hc₀⟩ := hg.surjective (p'.proj b)
  obtain ⟨d, hdc, hd⟩ := hg.exists_le_of_le_map
    (show p'.proj a ≤ g c₀ by rw [hc₀]; exact p'.proj.monotone hab)
  obtain ⟨s, hs, hsb⟩ := (c.fib c₀).exists_regular_preimage (hc c₀) (hS c₀)
    (y := ⟨b, hc₀.symm⟩) (by rw [← p'.dim_val]; exact hb)
  have hsb' : c.toFun s.1 = b := congrArg Subtype.val hsb
  obtain ⟨r, hr, hrs⟩ := (p.arrow hdc).reg_exists s hs
  have hrd : p.proj r.1 = d := r.2
  have hca : p'.proj (c.toFun r.1) = p'.proj a := by rw [c.proj_toFun, hrd, hd]
  have hcr : p'.dim (c.toFun r.1) = 1 :=
    ((Bundle.HomOver.isCoarsening_iff c).1 hc).1 r.1 ((p.dim_eq_fibre r).symm.trans hr)
  have key := (p'.arrow (p'.proj.monotone hab)).reg_unique ⟨c.toFun r.1, hca⟩ ⟨a, rfl⟩ ⟨b, rfl⟩
    ((p'.dim_eq_fibre ⟨_, hca⟩).trans hcr) ((p'.dim_eq_fibre ⟨a, rfl⟩).trans ha)
    (show c.toFun r.1 ≤ b from hsb' ▸ c.toFun.monotone hrs) hab
    ((p'.dim_eq_fibre ⟨b, rfl⟩).trans hb)
  exact ⟨r.1, s.1, (p.dim_eq_fibre r).symm.trans hr, (p.dim_eq_fibre s).symm.trans hs, hrs,
    congrArg Subtype.val key, hsb'⟩

/-- **Coarsenings preserve regular cells** of the top bundle. -/
theorem IsCoarsening.dim_top {n : ℕ} {M M' : PartOrd.{u}} {S : STower B (n + 1) M}
    {S' : STower B (n + 1) M'} {m : M →o M'} (hm : S.IsCoarsening S' m) {x : M}
    (hx : S.topBundle.dim x = 1) : S'.topBundle.dim (m x) = 1 := by
  cases S with | snoc T p =>
  cases S' with | snoc T' p' =>
  obtain ⟨g, -, c, rfl, hc⟩ := hm
  exact ((Bundle.HomOver.isCoarsening_iff c).1 hc).1 x hx

/-- The fibres of the top bundle of a fibrewise-open tower are open. -/
lemma IsFibOpen.fibre_top {n : ℕ} {M : PartOrd.{u}} {S : STower B (n + 1) M}
    (hS : S.IsFibOpen) (x) : (S.topBundle.fibre x).IsOpen := by
  cases S with | snoc T p => exact hS.2 x

end STower

namespace LSTower

open STower

variable {C : Type*} [Category C]

section Arrow

variable {k : ℕ} {E E' : PartOrd.{u}}

/-- **Local triviality of a family over an arrow**, read from the family itself. -/
def ArrowTrivial (P : LSTower arrowPoset.{u} k C) : Prop :=
  ∃ R : Out P, IsTop R ∧ R.tgt.IsConst

/-- **Local triviality over an arrow is invariant under coarsenings**, since refinements have
the normal forms of their coarsenings. -/
theorem arrowTrivial_iff_of_coarsening {P P' : LSTower arrowPoset.{u} k C} (c : Coarsening P P') :
    ArrowTrivial P ↔ ArrowTrivial P' := by
  refine ⟨fun ⟨R, hR, hc⟩ => ?_, fun ⟨R', hR', hc⟩ => ⟨_, IsTop.of_coarsening c hR', hc⟩⟩
  obtain ⟨R', hR'⟩ := exists_isTop' P'
  obtain ⟨i, ⟨-, hi⟩, -⟩ := existsUnique_iso_of_isTop hR (IsTop.of_coarsening c hR')
  exact ⟨R', hR', hc.of_isIso hi⟩

/-- **Coarsenings over a base map pull back along arrows**: a labelled coarsening over `m` of
families `U → U'` gives, over each arrow `h` of the base of `U`, a labelled coarsening of the
pullback along `h` onto the pullback along the image arrow. -/
theorem exists_pullArrow {U : LSTower E k C} {U' : LSTower E' k C} {m : E →o E'}
    {f : U.top →o U'.top} (hu : U.tower.IsCoarseningOver U'.tower m f)
    (hl : f.monotone.functor ⋙ U'.label = U.label) {x y : E} (h : x ≤ y) :
    Nonempty (Coarsening (U.pull (arrowMap h)) (U'.pull (arrowMap (m.monotone h)))) := by
  obtain ⟨f', hf', he⟩ := ((isCoarseningOver_pullMap U.tower (arrowMap h)).comp hu).lift
    (arrowMap (m.monotone h)) OrderHom.id (by rw [OrderHom.comp_id, arrowMap_comp])
  refine ⟨⟨f', isCoarseningOver_id_iff.1 hf', ?_⟩⟩
  refine (comp_label_eq
    (F₁ := f'.monotone.functor ⋙ (pullMap U'.tower (arrowMap (m.monotone h))).monotone.functor)
    (F₂ := (pullMap U.tower (arrowMap h)).monotone.functor ⋙ f.monotone.functor)
    (fun x => DFunLike.congr_fun he x) U'.label).trans ?_
  change (pullMap U.tower (arrowMap h)).monotone.functor ⋙ f.monotone.functor ⋙ U'.label = _
  rw [hl]
  rfl

/-- **Local triviality transfers along coarsenings over base maps.** -/
theorem locallyTrivial_iff_of_coarseningOver {U : LSTower E k C} {U' : LSTower E' k C}
    {m : E →o E'} {f : U.top →o U'.top} (hu : U.tower.IsCoarseningOver U'.tower m f)
    (hl : f.monotone.functor ⋙ U'.label = U.label) {x y : E} (h : x ≤ y) :
    U.LocallyTrivial h ↔ U'.LocallyTrivial (m.monotone h) :=
  arrowTrivial_iff_of_coarsening (exists_pullArrow hu hl h).some

end Arrow

section Globular

variable {B : PartOrd.{u}}

/-- **Globularity at a level is invariant under coarsenings** of fibrewise-open towers (TT
`GlobularCoarsening.globularAt_of_coarsening` and its converse). -/
theorem globularAt_iff_of_coarsening {n k : ℕ} {A D : LSTower B (n + 1 + k) C}
    (c : Coarsening A D) (hA : A.tower.IsFibOpen) : GlobularAt n k A ↔ GlobularAt n k D := by
  obtain ⟨m, hm, hu⟩ := exists_isCoarsening_split k c.isCoarsening
  have hT := fun {x y : midTop k A.tower} (h : x ≤ y) => locallyTrivial_iff_of_coarseningOver (U := upperPart k A)
    (U' := upperPart k D) hu c.label h
  refine ⟨fun hg a b ha hb h => ?_, fun hg x y hx hy h => ?_⟩
  · obtain ⟨x, y, hx, hy, hxy, rfl, rfl⟩ := exists_regular_lift hm
      (hA.lowerPart (k := k)).fibre_top ha hb h
    exact (hT hxy).1 (hg hx hy hxy)
  · exact (hT h).2 (hg (hm.dim_top hx) (hm.dim_top hy) _)

/-- Labelled coarsenings read at a height written differently. -/
def Coarsening.castHeight {N M : ℕ} (h : N = M) {A D : LSTower B N C} (c : Coarsening A D) :
    Coarsening (A.castHeight h) (D.castHeight h) := by
  subst h; exact c

/-- **Globularity is invariant under coarsenings** of fibrewise-open towers (TT
`GlobularInvariance.coarsening_iff`). -/
theorem globular_iff_of_coarsening {N : ℕ} {A D : LSTower B N C} (c : Coarsening A D)
    (hA : A.tower.IsFibOpen) : A.Globular ↔ D.Globular :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    globularAt_iff_of_coarsening (c.castHeight h) (IsFibOpen.castHeight h hA)

/-- **Globularity is invariant under isomorphisms** of fibrewise-open towers. -/
theorem globular_iff_of_isom {N : ℕ} {A D : LSTower B N C} (h : Isom A D)
    (hA : A.tower.IsFibOpen) : A.Globular ↔ D.Globular :=
  globular_iff_of_coarsening h.choose hA

/-- **Globularity does not depend on how the height is written.** -/
theorem globular_castHeight_iff {N M : ℕ} (h : N = M) {A : LSTower B N C} :
    (A.castHeight h).Globular ↔ A.Globular := by
  subst h; rfl

end Globular

end LSTower

end FCT.Truss
