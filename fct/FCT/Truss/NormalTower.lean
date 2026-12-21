module

public import FCT.Truss.TowerNormalForm

/-!
# Normal towers and idempotence of the normal form (Construction 2.48, follow-ups)

`docs/ReferenceResults.md` row CN6.  A labelled snoc tower is **normal** when the identity is a
terminal outgoing labelled coarsening (Wei `Terminality.lean` `IsNormal`: the identity is
normalising).  This file proves the formal consequences of terminality that make the normal form
of Construction 2.48 (`LSTower.exists_isTop'`) a normal form in the usual sense:

* `LSTower.isNormal_tgt_of_isTop`: **the normal form is normal.**
* `LSTower.IsNormal.isIso`: every labelled coarsening out of a normal tower is an isomorphism.
  In particular **normalising a normal tower gives the identity, up to compatible isomorphism**
  (`LSTower.IsNormal.isIso_of_isTop`), and so does normalising a normal form
  (`LSTower.isIso_of_isTop_of_isTop_tgt`, idempotence).
* `LSTower.existsUnique_iso_of_isTop`: two normal forms of the same tower differ by a unique
  compatible isomorphism.
* `LSTower.isNormal_iff_forall_isIso`: a tower is normal iff every outgoing coarsening is an
  isomorphism.

None of this uses openness of fibres.  The construction (`TowerNormalForm.lean`, and its
ingredients in `TopNormalisation.lean`, `TopReflection.lean`, `LabelledBundleCoarsening.lean`)
is stated for all 1-trusses, open, closed or half-open.  Its only openness hypotheses concern
*base maps* (`IsNormal.pullback`, `IsNormal.of_pullback`), never fibres, so normal forms of
closed towers are covered by `LSTower.exists_isTop'` as it stands, *for native coarsenings*.
Native coarsenings need not preserve endpoint types, while DD's do (Term. `term:1-truss-surj`).
So for closed and half-open towers the native normal form is not DD's: the closed point `s`
coarsens to `r` (`Tests.point_not_isNormal`, `FCT.Truss.StratifiedNormalForm`).  The
endpoint-preserving normal form is in `FCT.Truss.StratifiedClosed` (one level) and
`FCT.Truss.StratifiedEndPres` (every height, `LSTower.exists_isEPTop`).

## Comparison with Wei's `towerNormalise`

Wei, TN `RecursiveNorm.lean:171` `towerNormalise`, `:268` `towerNormalise_isNormalising` and
`:308` `towerNormalise_universal` (statements only; `docs/Provenance.md` P15).  On fibrewise-open
towers over a finite poset the two results say the same thing.  The definitions differ in the
following places, and each difference is bridged either by a native theorem or by one of Wei's.

* **Scope.**  TN fixes a finite base `P : FPoset` and levelwise-open towers in functor form
  (`OpenBundle`: open coordinate fibres `⟨len, eps⟩` and arrow bordisms), with labels in
  `C : Type v`, `[Category.{v} C]`.  Natively the base is any `B : PartOrd`, the towers are snoc
  towers in total-poset form with arbitrary 1-truss fibres, and labels lie in any category.  On
  the common domain the objects correspond through classification (`Bundle.toFunctor`,
  `Bundle.ofFunctor`, `OneTrussStr.classify`, applied level by level), up to isomorphism but not
  equality.
* **Coarsenings.**  TN `Context.lean:129` `IsCoarsening` asks two things of a structural tower
  map: its total map is a poset coarsening (surjective, open, zigzag-connected arrow fibres), and
  its dimension signature does not decrease.  Natively `STower.IsCoarsening` is levelwise: a
  coarsening of the lower towers, and over it a bundle map that is fibrewise regular and
  surjective (DD Term. 2.214).  TN proves the two agree on its towers: `Section55.lean:68`
  `isCoarsening_iff_two`, `Successor.lean:147` `isCoarsening_succ_of`, `Fibrewise.lean:523`
  `OpenBundle.isCoarsening_iff_fibrewise` and `OneTruss.lean:399`
  `isCoarsening_iff_surjective_regular`.  The data differ too.  A TN tower map stores its lower
  maps and fibre maps.  A native `LSTower.Coarsening` stores only its top total map; the lower
  maps are determined by it (`STower.IsCoarsening.lower_unique`).
* **Labels.**  Both are strict: TN `A.label = Tot(q) ⋙ B.label`, native `f ⋙ L' = L`.
* **Terminality.**  TN `Terminality.lean:58` `IsNormalising` asks for a unique coarsening
  mediator from each labelled coarsening out of the source.  Natively this is `IsTop` in
  `Out A`, and `LSTower.isTop_iff_existsUnique` is the same `∃!` form.  The other TN
  consequences have native counterparts:
  - `towerNormalise_universal` is `isTop_iff_existsUnique` together with `exists_isTop'`;
  - `towerNormalise_target_isNormal` is `isNormal_tgt_of_isTop`;
  - `towerNormalise_unique` is `existsUnique_iso_of_isTop`.
* **Construction against existence.**  TN computes the normal form as data (a `PSigma`, by
  recursion on the height).  Natively there is only the existence statement `∃ R, IsTop R`.  In
  the recursive step TN labels the lower tower by strict representatives in `LabOneTruss C`;
  natively it is labelled by the strict skeleton `LTBord.Sk C`.

Without Wei's development as a dependency the comparison cannot be a formal theorem, so it is
recorded as `[⊃]` with the correspondence above.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

namespace Coarsening

variable {A D : LSTower B n C}

/-- A labelled coarsening is an **isomorphism** if it has a two-sided inverse coarsening. -/
def IsIso (c : Coarsening A D) : Prop :=
  ∃ d : Coarsening D A, c.comp d = Coarsening.id A ∧ d.comp c = Coarsening.id D

/-- A coarsening with a retraction is an isomorphism: coarsenings are epimorphisms. -/
theorem isIso_of_comp_eq_id {c : Coarsening A D} {d : Coarsening D A}
    (h : c.comp d = Coarsening.id A) : c.IsIso := by
  refine ⟨d, h, c.cancel fun e => ?_⟩
  have := congrArg (fun k : Coarsening A A => k.toFun e) h
  simp only [comp_toFun, id_toFun] at this ⊢
  rw [this]

end Coarsening

/-- A labelled tower is **normal** if the identity is its terminal outgoing coarsening. -/
def IsNormal (A : LSTower B n C) : Prop := IsTop (Out.refl A)

variable {A : LSTower B n C}

/-- **The normal form is normal**: the target of a terminal outgoing coarsening has the
identity as its terminal outgoing coarsening. -/
theorem isNormal_tgt_of_isTop {R : Out A} (hR : IsTop R) : R.tgt.IsNormal := fun R' => by
  obtain ⟨h, eh⟩ := hR ⟨R'.tgt, R.map.comp R'.map⟩
  refine ⟨h, R.map.cancel fun e => ?_⟩
  have := congrArg (fun k : Coarsening A R.tgt => k.toFun e) eh
  simp only [Coarsening.comp_toFun] at this
  simp only [Out.refl]
  exact this

/-- **Every outgoing coarsening of a normal tower is an isomorphism.** -/
theorem IsNormal.isIso (hA : A.IsNormal) (R : Out A) : R.map.IsIso := by
  obtain ⟨h, eh⟩ := hA R
  exact Coarsening.isIso_of_comp_eq_id eh

/-- **A tower is normal iff every outgoing coarsening is an isomorphism.** -/
theorem isNormal_iff_forall_isIso : A.IsNormal ↔ ∀ R : Out A, R.map.IsIso :=
  ⟨fun hA => hA.isIso, fun h R => by
    obtain ⟨d, hcd, -⟩ := h R
    exact ⟨d, hcd⟩⟩

/-- **Normalising a normal tower gives the identity**, up to compatible isomorphism: the
terminal coarsening of a normal tower is an isomorphism. -/
theorem IsNormal.isIso_of_isTop (hA : A.IsNormal) {R : Out A} (_hR : IsTop R) : R.map.IsIso :=
  hA.isIso R

/-- **Idempotence of the normal form**: normalising the normal form of `A` gives the identity,
up to compatible isomorphism. -/
theorem isIso_of_isTop_of_isTop_tgt {R : Out A} (hR : IsTop R) {R' : Out R.tgt} (_hR' : IsTop R') :
    R'.map.IsIso :=
  (isNormal_tgt_of_isTop hR).isIso R'

/-- **Normal forms are unique up to unique compatible isomorphism.** -/
theorem existsUnique_iso_of_isTop {R R' : Out A} (hR : IsTop R) (hR' : IsTop R') :
    ∃! h : Coarsening R.tgt R'.tgt, R.map.comp h = R'.map ∧ h.IsIso := by
  obtain ⟨h, eh⟩ := hR' R
  obtain ⟨k, ek⟩ := hR R'
  have e1 : R.map.comp (h.comp k) = R.map :=
    calc R.map.comp (h.comp k) = (R.map.comp h).comp k := Coarsening.ext fun _ => rfl
      _ = R.map := by rw [eh, ek]
  have hk : h.comp k = Coarsening.id R.tgt :=
    Out.factor_unique (R := R) (R' := R) e1 (Coarsening.ext fun _ => rfl)
  refine ⟨h, ⟨eh, Coarsening.isIso_of_comp_eq_id hk⟩, fun h' ⟨eh', _⟩ => ?_⟩
  exact Out.factor_unique eh' eh

end LSTower

end FCT.Truss
