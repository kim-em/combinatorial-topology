module

public import FCT.Geometry.FramedCells
public import FCT.Geometry.MarkedPair

/-!
# Transport of PL cellularity

PL cellularity (DD Def 1.3.18, `IsPLCellular`) asks for the realisation of the strict upper
closure of every element to be a PL sphere.  This module shows that it passes to closed cells and
along order isomorphisms.

* `StandardSpherePair.of_maps`: standard sphere pairs move along maps of realisations that are PL
  on the sets involved and mutually inverse there.
* `standardSpherePair_spanned_of_retract`: the special case of the realisations of monotone maps
  `f`, `g` that are mutually inverse between `B` and `B'`, for the full subcomplexes on `B`, `B'`.
* **`IsPLCellular.of_orderIso`**: PL cellularity is invariant under order isomorphisms.
* **`IsPLCellular.Ici`**: a closed cell `Ici a` of a PL cellular finite poset is PL cellular.  The
  retraction `x ↦ if a ≤ x then x else a` is monotone and is the identity on `Ici a`.
* `IsPLCellular.of_Ici`: conversely, a poset whose closed cells are PL cellular is PL cellular.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- **Standard sphere pairs move along PL maps that are mutually inverse on the pairs.** -/
theorem StandardSpherePair.of_maps {X A : Set (OrdReal P)} {X' A' : Set (OrdReal Q)}
    (F : OrdReal P → OrdReal Q) (G : OrdReal Q → OrdReal P) (hF : Continuous F)
    (hG : Continuous G) (hFX : MapsTo F X X') (hGX : MapsTo G X' X) (hGF : ∀ x ∈ X, G (F x) = x)
    (hFG : ∀ y ∈ X', F (G y) = y) (hA : ∀ x ∈ X, x ∈ A ↔ F x ∈ A') (hFpl : IsPLOnCells F X)
    (hGpl : IsPLOnCells G X') {r s : ℕ} (h : StandardSpherePair X A r s) :
    StandardSpherePair X' A' r s := by
  obtain ⟨φ, ⟨⟨f, hf, hfφ⟩, ⟨k, hk, hkφ⟩⟩, hm⟩ := h
  obtain ⟨fF, hfF, hfFF⟩ := hFpl
  obtain ⟨fG, hfG, hfGG⟩ := hGpl
  let e : X ≃ₜ X' :=
    { toFun := fun x => ⟨F x, hFX x.2⟩
      invFun := fun y => ⟨G y, hGX y.2⟩
      left_inv := fun x => Subtype.ext (hGF x x.2)
      right_inv := fun y => Subtype.ext (hFG y y.2)
      continuous_toFun := (hF.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hG.comp continuous_subtypeVal).subtype_mk _ }
  refine ⟨e.symm.trans φ, ⟨⟨f ∘ fG, hf.comp hfG ?_, fun y => ?_⟩, ⟨fF ∘ k, hfF.comp hk ?_,
    fun z => ?_⟩⟩, fun y => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨G y, hGX hy, (hfGG y hy).symm⟩
  · simp only [Function.comp_apply, hfGG y y.2, Homeomorph.trans_apply]
    exact hfφ ⟨G y, hGX y.2⟩
  · intro z hz
    exact ⟨_, (φ.symm ⟨z, hz⟩).2, (hkφ ⟨z, hz⟩).symm⟩
  · simp only [Function.comp_apply, hkφ z, Homeomorph.symm_trans_apply]
    exact hfFF _ (φ.symm z).2
  · rw [Homeomorph.trans_apply, ← hm]
    change (y : OrdReal Q) ∈ A' ↔ G y ∈ A
    rw [hA _ (hGX y.2), hFG _ y.2]

lemma OrdReal.map_map_of_eqOn {R : Type*} [PartialOrder R] [DecidableEq P] [DecidableEq Q]
    [DecidableEq R] (f : P →o Q) (g : Q →o R)
    (h : P →o R) {x : OrdReal P} (hx : ∀ p ∈ x.val.support, g (f p) = h p) :
    OrdReal.map g (OrdReal.map f x) = OrdReal.map h x := by
  classical
  apply Subtype.ext
  rw [OrdReal.map_val, OrdReal.map_val, OrdReal.map_val, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr rfl hx

lemma OrdReal.mapsTo_spanned_map [DecidableEq Q] (f : P →o Q) {B : Set P} {B' : Set Q} (hf : MapsTo f B B') :
    MapsTo (OrdReal.map f) (spanned B) (spanned B') := by
  classical
  intro x hx
  change ((OrdReal.map f x).val.support : Set Q) ⊆ B'
  rw [OrdReal.support_map, Finset.coe_image]
  exact image_subset_iff.2 fun p hp => hf (hx hp)

lemma OrdReal.map_map_of_leftInvOn [DecidableEq P] [DecidableEq Q] (f : P →o Q) (g : Q →o P) {B : Set P}
    (hgf : ∀ p ∈ B, g (f p) = p) : ∀ x ∈ spanned B, OrdReal.map g (OrdReal.map f x) = x := by
  classical
  intro x hx
  rw [OrdReal.map_map_of_eqOn f g OrderHom.id fun p hp => hgf p (hx hp), OrdReal.map_id]
  rfl

/-- Monotone maps `f`, `g`, mutually inverse between `B` and `B'`, carry the PL sphere
structure of the full subcomplex on `B` to the one on `B'`. -/
theorem standardSpherePair_spanned_of_retract [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (f : P →o Q) (g : Q →o P)
    {B : Set P} {B' : Set Q} (hf : MapsTo f B B') (hg : MapsTo g B' B)
    (hgf : ∀ p ∈ B, g (f p) = p) (hfg : ∀ q ∈ B', f (g q) = q) {r s : ℕ}
    (h : StandardSpherePair (spanned B) ∅ r s) : StandardSpherePair (spanned B') ∅ r s := by
  exact h.of_maps (OrdReal.map f) (OrdReal.map g) (OrdReal.map f).continuous
    (OrdReal.map g).continuous (OrdReal.mapsTo_spanned_map f hf) (OrdReal.mapsTo_spanned_map g hg)
    (OrdReal.map_map_of_leftInvOn f g hgf) (OrdReal.map_map_of_leftInvOn g f hfg)
    (fun _ _ => Iff.rfl) (OrdReal.isPLOnCells_map f _) (OrdReal.isPLOnCells_map g _)

/-- **PL cellularity is invariant under order isomorphisms.** -/
theorem IsPLCellular.of_orderIso [Finite P] (e : P ≃o Q) (h : IsPLCellular P) :
    IsPLCellular Q := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofEquiv P e.toEquiv
  intro q
  obtain ⟨r, hr⟩ := h (e.symm q)
  refine ⟨r, standardSpherePair_spanned_of_retract e.toOrderEmbedding.toOrderHom
    e.symm.toOrderEmbedding.toOrderHom (B := Ioi (e.symm q)) (fun p hp => ?_) (fun q' hq' => ?_)
    (fun p _ => e.symm_apply_apply p) (fun q' _ => e.apply_symm_apply q') hr⟩
  · have : e (e.symm q) < e p := e.lt_iff_lt.2 hp
    simpa using this
  · exact e.symm.lt_iff_lt.2 hq'

/-- **Closed cells of PL cellular posets are PL cellular.** -/
theorem IsPLCellular.Ici [Finite P] (h : IsPLCellular P) (a : P) : IsPLCellular (Set.Ici a) := by
  classical
  have := Fintype.ofFinite P
  let ρ : P →o Set.Ici a :=
    ⟨fun x => if hx : a ≤ x then ⟨x, hx⟩ else ⟨a, le_rfl⟩, fun x y hxy => by
      by_cases hx : a ≤ x
      · have hy : a ≤ y := hx.trans hxy
        simp only [hx, hy, dite_true]; exact hxy
      · by_cases hy : a ≤ y
        · simp only [hx, hy, dite_true, dite_false]; exact hy
        · simp only [hx, hy, dite_false]; exact le_rfl⟩
  have hρ : ∀ x (hx : a ≤ x), ρ x = ⟨x, hx⟩ := fun x hx => by
    change (if hx : a ≤ x then _ else _) = _
    simp only [hx, dite_true]
  intro y
  obtain ⟨r, hr⟩ := h y.1
  refine ⟨r, standardSpherePair_spanned_of_retract ρ (OrderHom.Subtype.val _) (B := Ioi y.1)
    (fun x hx => ?_) (fun z hz => hz) (fun x hx => ?_) (fun z _ => ?_) hr⟩
  · rw [mem_Ioi, hρ x (y.2.trans hx.le)]
    exact hx
  · rw [hρ x (y.2.trans (le_of_lt hx))]; rfl
  · rw [show (OrderHom.Subtype.val _) z = z.1 from rfl, hρ z.1 z.2]

/-- **PL cellularity is local**: a finite poset is PL cellular when all its closed cells are. -/
theorem IsPLCellular.of_Ici [Finite P] (h : ∀ a : P, IsPLCellular (Set.Ici a)) :
    IsPLCellular P := by
  classical
  have := Fintype.ofFinite P
  intro a
  let ρ : P →o Set.Ici a :=
    ⟨fun x => if hx : a ≤ x then ⟨x, hx⟩ else ⟨a, le_rfl⟩, fun x y hxy => by
      by_cases hx : a ≤ x
      · have hy : a ≤ y := hx.trans hxy
        simp only [hx, hy, dite_true]; exact hxy
      · by_cases hy : a ≤ y
        · simp only [hx, hy, dite_true, dite_false]; exact hy
        · simp only [hx, hy, dite_false]; exact le_rfl⟩
  have hρ : ∀ x (hx : a ≤ x), ρ x = ⟨x, hx⟩ := fun x hx => by
    change (if hx : a ≤ x then _ else _) = _
    simp only [hx, dite_true]
  obtain ⟨r, hr⟩ := h a ⟨a, le_rfl⟩
  refine ⟨r, standardSpherePair_spanned_of_retract (OrderHom.Subtype.val _) ρ
    (B := Ioi (⟨a, le_rfl⟩ : Set.Ici a)) (fun z hz => hz) (fun x hx => ?_) (fun z _ => ?_)
    (fun x hx => ?_) hr⟩
  · rw [mem_Ioi, hρ x (le_of_lt hx)]
    exact hx
  · rw [show (OrderHom.Subtype.val _) z = z.1 from rfl, hρ z.1 z.2]
  · rw [hρ x (le_of_lt hx)]; rfl

end FCT.Geometry
