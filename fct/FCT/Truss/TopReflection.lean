module

public import FCT.Truss.TopNormalisation
public import Diagram.Theory.Reflection

/-!
# Top normalisation as a reflection (Prop. 2.44, Thm. 2.45)

Fix a labelled snoc tower `A` of height `n + 1` (`docs/ReferenceResults.md` row CN6).  Wei's
Prop. 2.44 (TN `TopReflection.lean` `reflection`, `lam_comp_phi`) compares two categories of
outgoing coarsenings:

* `P = Out A`, all labelled coarsenings out of `A`, preordered by factorisation;
* `Q`, the coarsenings of the lower tower labelled by the classifier `χ*L` of the top normal form.

Here `Q` is taken in its intrinsic form `LowerOut A`: the outgoing coarsenings of the top normal
form `A* = A.topNF` whose target is top-normal.  By the factorisation theorem
(`STower.IsCoarsening.factor`) such a coarsening is a lower coarsening `j` of `T` together with a
normal labelled bundle `(q, M)` over its target and a labelled isomorphism `p* ≅ j^* q`, that is,
a lower coarsening along which the labelled normal form `p*` descends.  This is what a
coarsening of `(T, χ*L)` encodes in Wei's setting; see the note on strict labels in
`FCT.Truss.TopNormalisation`.

## Main declarations

* `LSTower.LowerOut A`, `LSTower.lam : LowerOut A → Out A` (`Λ J = τ_A ≫ J`) and
  `LSTower.phi : Out A → LowerOut A` (`Φ R` is the factor of `R ≫ τ_D` through `τ_A`, Lemma 2.42).
* **Prop. 2.44**, `LSTower.topReflection : GaloisInsertion (phi A) (lam A)`, an instance of
  `Diagram.Theory.Reflection`.
* `LSTower.lam_phi_le_iff`: `Λ (Φ R) ≤ R` iff the target of `R` is top-normal.
* **Thm. 2.45**, `LSTower.isTop_iff`: an outgoing coarsening `R` is terminal iff `Φ R` is
  terminal in `LowerOut A` and the target of `R` is top-normal.
* `LSTower.isTop_lam_iff` (`Λ` preserves and reflects terminal objects, Wei
  `lam_isNormalising_iff`) and `LSTower.exists_isTop_iff` (the recursion step of Construction
  2.48: `A` has a terminal coarsening iff `LowerOut A` has a terminal element).
* `LSTower.isTop_iff_existsUnique`: terminality in the preorder is the universal property
  `∀ R', ∃! h, R' ≫ h = R`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Diagram.Theory

universe u u₁ v₁

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type u₁} [Category.{v₁} C]

/-- Terminality among outgoing coarsenings is the universal property with unique factorisations:
every outgoing coarsening `R'` factors through `R` by a unique `h`. -/
theorem isTop_iff_existsUnique {A : LSTower B n C} {R : Out A} :
    IsTop R ↔ ∀ R' : Out A, ∃! h : Coarsening R'.tgt R.tgt, R'.map.comp h = R.map :=
  ⟨fun hR R' => by
    obtain ⟨h, eh⟩ := hR R'
    exact ⟨h, eh, fun h' eh' => Out.factor_unique eh' eh⟩,
   fun hR R' => (hR R').exists⟩

variable (A : LSTower B (n + 1) C)

/-- **The lower category `Q`**, intrinsically: outgoing coarsenings of the top normal form `A*`
with top-normal target. -/
def LowerOut : Type _ := {J : Out A.topNF // J.tgt.TopNormal}

instance : Preorder (A.LowerOut) := inferInstanceAs (Preorder {J : Out A.topNF // J.tgt.TopNormal})

variable {A}

lemma LowerOut.le_def {J J' : A.LowerOut} : J ≤ J' ↔ J.1 ≤ J'.1 := Iff.rfl

variable (A)

/-- `Λ : Q → P`: precompose with the top normaliser, `Λ J = τ_A ≫ J`. -/
noncomputable def lam (J : A.LowerOut) : Out A := ⟨J.1.tgt, A.topNormalise.comp J.1.map⟩

/-- The factor `Φ R : A* → D*` of `R ≫ τ_D` through `τ_A` (Lemma 2.42). -/
noncomputable def phiMap (R : Out A) : Coarsening A.topNF R.tgt.topNF :=
  (exists_comp_topNormalise_comp R).choose

lemma phiMap_spec (R : Out A) :
    A.topNormalise.comp (A.phiMap R) = R.map.comp R.tgt.topNormalise :=
  (exists_comp_topNormalise_comp R).choose_spec

lemma phiMap_apply (R : Out A) (e : A.top) :
    (A.phiMap R).toFun (A.topNormalise.toFun e) = R.tgt.topNormalise.toFun (R.map.toFun e) :=
  congrArg (fun c : Coarsening A R.tgt.topNF => c.toFun e) (A.phiMap_spec R)

/-- `Φ : P → Q`. -/
noncomputable def phi (R : Out A) : A.LowerOut := ⟨⟨R.tgt.topNF, A.phiMap R⟩, topNF_topNormal _⟩

/-- **Prop. 2.44, the adjunction** `Φ ⊣ Λ`. -/
theorem gc : GaloisConnection A.phi A.lam := by
  intro R J
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨R.tgt.topNormalise.comp g, Coarsening.ext fun e => ?_⟩
    show g.toFun (R.tgt.topNormalise.toFun (R.map.toFun e)) =
      J.1.map.toFun (A.topNormalise.toFun e)
    rw [← A.phiMap_apply]
    exact congrArg (fun c : Coarsening A.topNF J.1.tgt => c.toFun (A.topNormalise.toFun e)) hg
  · rintro ⟨g, hg⟩
    obtain ⟨g', hg'⟩ := exists_comp_topNormalise ⟨J.1.tgt, g⟩ J.2
    refine ⟨g', A.topNormalise.cancel fun e => ?_⟩
    show g'.toFun ((A.phiMap R).toFun (A.topNormalise.toFun e)) =
      J.1.map.toFun (A.topNormalise.toFun e)
    rw [A.phiMap_apply]
    have h1 := congrArg (fun c : Coarsening R.tgt J.1.tgt => c.toFun (R.map.toFun e)) hg'
    have h2 := congrArg (fun c : Coarsening A J.1.tgt => c.toFun e) hg
    exact h1.trans h2

/-- `J ≤ Φ (Λ J)`. -/
theorem le_phi_lam (J : A.LowerOut) : J ≤ A.phi (A.lam J) := by
  refine ⟨J.1.tgt.topNormalise, A.topNormalise.cancel fun e => ?_⟩
  show J.1.tgt.topNormalise.toFun (J.1.map.toFun (A.topNormalise.toFun e)) =
    (A.phiMap (A.lam J)).toFun (A.topNormalise.toFun e)
  rw [A.phiMap_apply]
  rfl

/-- **Prop. 2.44: top normalisation is a reflection**, as a Galois insertion `Φ ⊣ Λ` with
`J ≤ Φ (Λ J)` (Wei `TopReflection.reflection`, `lam_comp_phi`). -/
noncomputable def topReflection : GaloisInsertion A.phi A.lam :=
  A.gc.toGaloisInsertion A.le_phi_lam

/-- A top-normal tower retracts its top normaliser. -/
theorem exists_retraction_of_topNormal {D : LSTower B (n + 1) C} (hD : D.TopNormal) :
    ∃ k : Coarsening D.topNF D, D.topNormalise.comp k = Coarsening.id D :=
  exists_comp_topNormalise (Out.refl D) hD

/-- If the top normaliser of `(V, q, M)` has a retraction, `(V, q, M)` is top-normal. -/
theorem topNormal_of_retraction {F E : PartOrd.{u}} {V : STower B n E} {q : Bundle E F}
    {M : F ⥤ C} (k : Coarsening (LSTower.topNF ⟨F, .snoc V q, M⟩) ⟨F, .snoc V q, M⟩)
    (hk : ∀ x, k.toFun ((q.normalMap M).toFun x) = x) :
    LSTower.TopNormal ⟨F, .snoc V q, M⟩ := by
  obtain ⟨a, -, c, hc, hcc⟩ := k.isCoarsening
  have hck : ∀ z, c.toFun z = k.toFun z := fun z => by rw [hc]
  have ha : a = OrderHom.id := by
    ext y
    obtain ⟨x, rfl⟩ := q.proj_surjective y
    have h1 : q.proj (c.toFun ((q.normalMap M).toFun x)) = q.proj x :=
      congrArg q.proj ((hck _).trans (hk x))
    have h2 := c.proj_toFun ((q.normalMap M).toFun x)
    have h3 : (q.NF M).proj ((q.normalMap M).toFun x) = q.proj x := (q.normalMap M).proj_toFun x
    exact ((congrArg a h3).symm.trans h2.symm).trans h1
  subst ha
  refine Bundle.isNormal_of_comp_eq_id (q.normalMap_isNormalising M) (k := c.toHom)
    ⟨(c.isCoarsening_toHom_iff).2 hcc, ?_⟩ fun x => (hck _).trans (hk x)
  have e : c.toHom.functor = k.toFun.monotone.functor :=
    CategoryTheory.Functor.ext (fun z => hck z) fun _ _ _ => Subsingleton.elim _ _
  show c.toHom.functor ⋙ M = _
  rw [e]
  exact k.label

/-- If the top normaliser of `D` has a retraction, `D` is top-normal. -/
theorem topNormal_of_retraction' {D : LSTower B (n + 1) C} (k : Coarsening D.topNF D)
    (hk : ∀ x, k.toFun (D.topNormalise.toFun x) = x) : D.TopNormal := by
  obtain ⟨F, T₀, M⟩ := D
  cases T₀ with | snoc V q =>
  exact topNormal_of_retraction k hk

/-- `Λ (Φ R) ≤ R` iff the target of `R` is top-normal. -/
theorem lam_phi_le_iff (R : Out A) : A.lam (A.phi R) ≤ R ↔ R.tgt.TopNormal := by
  constructor
  · rintro ⟨h, eh⟩
    refine topNormal_of_retraction' h fun x => ?_
    obtain ⟨e, rfl⟩ := R.map.surjective x
    have := congrArg (fun c : Coarsening A R.tgt => c.toFun e) eh
    exact (congrArg h.toFun (A.phiMap_apply R e).symm).trans this
  · intro hN
    obtain ⟨k, hk⟩ := exists_retraction_of_topNormal hN
    refine ⟨k, Coarsening.ext fun e => ?_⟩
    show k.toFun ((A.phiMap R).toFun (A.topNormalise.toFun e)) = R.map.toFun e
    rw [A.phiMap_apply]
    exact congrArg (fun c : Coarsening R.tgt R.tgt => c.toFun (R.map.toFun e)) hk

/-- **Thm. 2.45 (successor theorem).**  An outgoing coarsening `R` of `A` is terminal iff its lower
part `Φ R` is terminal and its target is top-normal (its top component is the fixed-base normal
form, Construction 2.41). -/
theorem isTop_iff {R : Out A} : IsTop R ↔ IsTop (A.phi R) ∧ R.tgt.TopNormal := by
  rw [Reflection.isTop_iff A.topReflection, lam_phi_le_iff]

/-- `Λ` preserves and reflects terminal objects (Wei `lam_isNormalising_iff`). -/
theorem isTop_lam_iff {J : A.LowerOut} : IsTop (A.lam J) ↔ IsTop J :=
  Reflection.isTop_u_iff A.topReflection

/-- **Recursion step (Construction 2.48).**  `A` has a terminal outgoing coarsening iff
`LowerOut A` has a terminal element; `Λ` of the latter is the former. -/
theorem exists_isTop_iff : (∃ R : Out A, IsTop R) ↔ ∃ J : A.LowerOut, IsTop J :=
  Reflection.exists_isTop_iff A.topReflection

end LSTower

end FCT.Truss
