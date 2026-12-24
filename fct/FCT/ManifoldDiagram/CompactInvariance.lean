module

public import FCT.ManifoldDiagram.CornerRebase
public import FCT.ManifoldDiagram.TameConical
public import FCT.Coarsening.ClassifyRealize

/-!
# Invariance of compact combinatorial conicality

The combinatorial half of the framed ⇒ combinatorial direction of MD arXiv:2208.13758,
Thm. 2.3.8 (the compact case of Thm. 2.3.3).  MD passes from framed charts to the normalized
stratified truss along stratified subtrusses and normalizing coarsenings.  Here compact
combinatorial conicality (`LSTower.IsCompactCombConicalAt`, MD Defn. 2.2.15: the
endpoint-preserving normal form of the stratified neighbourhood is a corner cone) is shown to be
invariant under each kind of map, as the cone criterion is in the open case (`ConeInvariance`).

* `Comp.isoOf`, `LSTower.Coarsening.compIso`, `LSTower.compIsoRelabel`: the connected component
  splittings of the labels of a coarsening's source and target, and of a tower and a
  component-refining relabelling of it, are isomorphic posets.
* `LSTower.IsCornerCone.relabel`, **`LSTower.isCornerCone_relabel_iff`**: corner cones are
  invariant under relabelling along order isomorphisms (`cornerShift_relabel`,
  `cornerUnit_relabel`).
* **`LSTower.isCornerCone_epnf_ccs_iff`**: an endpoint-preserving coarsening of towers matching
  the component splittings leaves the corner cone property of the endpoint-preserving normal
  form of the component splitting unchanged.
* **`LSTower.Coarsening.IsEP.isCompactCombConicalAt_iff`**: endpoint-preserving labelled
  coarsenings preserve and reflect compact combinatorial conicality.
* **`LSTower.LowerEmb.isCompactCombConicalAt_iff`**: so do labelled lower embeddings; their
  restrictions to local braces keep dimension signatures, hence endpoints
  (`STower.IsCoarsening.isEPCoarsening_of_dimSig`).
* **`LSTower.isCompactCombConicalAt_relabel_iff`**: so do component-refining relabellings.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace FCT.Truss

universe u v w u₁ u₂

/-! ### Isomorphisms of component splittings -/

namespace Comp

variable {α α' : Type u} [PartialOrder α] [PartialOrder α'] {β : Type v} {β' : Type w}
  [PartialOrder β] [PartialOrder β'] {g : α →o β} {g' : α' →o β'}

/-- Components are carried along a map that sends comparable pairs with equal labels into one
component. -/
lemma sameComp_of_step {r : α → α'} (h : ∀ a b, a ≤ b → g a = g b → SameComp g' (r a) (r b))
    {a b : α} (hab : SameComp g a b) : SameComp g' (r a) (r b) := by
  induction hab with
  | refl => exact SameComp.refl _
  | tail _ hst ih =>
    rename_i c d _
    obtain ⟨hc, hd, hcd⟩ := hst
    have hc' : g c = g a := hc
    have hd' : g d = g a := hd
    have hl : g c = g d := hc'.trans hd'.symm
    refine ih.trans ?_
    rcases hcd with hcd | hcd
    · exact h c d hcd hl
    · exact (h d c hcd hl.symm).symm

/-- The map of components along `r`. -/
def mapHom (r : α →o α') (hmap : ∀ a b, a ≤ b → g a = g b → SameComp g' (r a) (r b)) :
    Comp g →o Comp g' where
  toFun := Quotient.lift (fun a => mk'' g' (r a)) fun _ _ h =>
    mk''_eq_iff.2 (sameComp_of_step hmap h)
  monotone' := by
    intro q q' h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih =>
      obtain ⟨a, a', rfl, rfl, haa⟩ := hs
      exact le_trans ih (Relation.ReflTransGen.single ⟨r a, r a', rfl, rfl, r.monotone haa⟩)

/-- The map of components along a section `r'`. -/
def invHom (r' : α' → α) (hback : ∀ y y', y ≤ y' → g' y = g' y' → SameComp g (r' y) (r' y'))
    (hmono : ∀ y y', y ≤ y' → mk g (r' y) ≤ mk g (r' y')) : Comp g' →o Comp g where
  toFun := Quotient.lift (fun y => mk'' g (r' y)) fun _ _ h =>
    mk''_eq_iff.2 (sameComp_of_step hback h)
  monotone' := by
    intro q q' h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih =>
      obtain ⟨y, y', rfl, rfl, hyy⟩ := hs
      exact le_trans ih (hmono y y' hyy)

variable (g g') in
/-- **An isomorphism of component splittings**: a monotone `r : α → α'` with a section `r'`,
sending comparable pairs with equal labels into one component in both directions, whose
section is monotone on components and whose fibres lie in one component. -/
def isoOf (r : α →o α') (r' : α' → α) (hrr' : ∀ y, r (r' y) = y)
    (hmap : ∀ a b, a ≤ b → g a = g b → SameComp g' (r a) (r b))
    (hback : ∀ y y', y ≤ y' → g' y = g' y' → SameComp g (r' y) (r' y'))
    (hfib : ∀ a, SameComp g (r' (r a)) a)
    (hmono : ∀ y y', y ≤ y' → mk g (r' y) ≤ mk g (r' y')) : Comp g ≃o Comp g' :=
  OrderIso.ofHomInv (mapHom r hmap) (invHom r' hback hmono)
    (OrderHom.ext _ _ (funext fun q => Quotient.inductionOn q fun y => by
      change mk'' g' (r (r' y)) = mk'' g' y
      rw [hrr']))
    (OrderHom.ext _ _ (funext fun q => Quotient.inductionOn q fun a =>
      mk''_eq_iff.2 (hfib a)))

lemma isoOf_mk (r : α →o α') (r' : α' → α) (hrr' : ∀ y, r (r' y) = y)
    (hmap : ∀ a b, a ≤ b → g a = g b → SameComp g' (r a) (r b))
    (hback : ∀ y y', y ≤ y' → g' y = g' y' → SameComp g (r' y) (r' y'))
    (hfib : ∀ a, SameComp g (r' (r a)) a)
    (hmono : ∀ y y', y ≤ y' → mk g (r' y) ≤ mk g (r' y')) (a : α) :
    isoOf g g' r r' hrr' hmap hback hfib hmono (mk g a) = mk g' (r a) := rfl

end Comp

/-! ### Corner cones under relabelling -/

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- **The components of the labels of the source and the target of a coarsening correspond.** -/
def Coarsening.compIso {A D : LSTower B n P} (c : Coarsening A D) :
    Comp A.labelHom ≃o Comp D.labelHom := by
  have hl : ∀ a, D.labelHom (c.toFun a) = A.labelHom a := label_obj_eq c
  have hinv := Function.surjInv_eq c.surjective
  -- a comparable pair below a preimage lifts
  have hlift : ∀ y y', y ≤ y' → ∃ a, a ≤ Function.surjInv c.surjective y' ∧
      SameComp A.labelHom (Function.surjInv c.surjective y) a ∧ c.toFun a = y := by
    intro y y' hyy
    obtain ⟨a, ha, hra⟩ := c.isCoarsening.exists_le_of_le_map
      (b := Function.surjInv c.surjective y') (e := y) (by rw [hinv]; exact hyy)
    exact ⟨a, ha, c.sameComp_of_map_eq ((hinv y).trans hra.symm), hra⟩
  refine Comp.isoOf A.labelHom D.labelHom c.toFun (Function.surjInv c.surjective) hinv
    (fun a b hab hlab => SameComp.of_le (.inl (c.toFun.monotone hab)) (by rw [hl, hl]; exact hlab))
    (fun y y' hyy hlab => ?_) (fun a => c.sameComp_of_map_eq (hinv _)) (fun y y' hyy => ?_)
  · obtain ⟨a, ha, hsa, hra⟩ := hlift y y' hyy
    refine hsa.trans (SameComp.of_le (.inl ha) ?_)
    rw [← hl, ← hl, hra, hinv]
    exact hlab
  · obtain ⟨a, ha, hsa, -⟩ := hlift y y' hyy
    rw [Comp.mk_eq_mk_iff.2 hsa]
    exact (Comp.mk A.labelHom).monotone ha

lemma Coarsening.compIso_mk {A D : LSTower B n P} (c : Coarsening A D) (a : A.top) :
    c.compIso (Comp.mk A.labelHom a) = Comp.mk D.labelHom (c.toFun a) := rfl

/-- **The components of the labels of a tower and of a component-refining relabelling of it
correspond.** -/
def compIsoRelabel (A : LSTower B n Q) (π : Q →o P) (hA : A.IsCompRefining π) :
    Comp A.labelHom ≃o Comp (A.relabel π).labelHom :=
  Comp.isoOf A.labelHom (A.relabel π).labelHom OrderHom.id id (fun _ => rfl)
    (fun _ _ hab hl => SameComp.of_le (.inl hab) (congrArg π hl))
    (fun y y' h hl => SameComp.of_le (.inl h) (hA y y' (SameComp.of_le (.inl h) hl)))
    (fun a => SameComp.refl a) (fun _ _ h => (Comp.mk _).monotone h)

lemma compIsoRelabel_mk (A : LSTower B n Q) (π : Q →o P) (hA : A.IsCompRefining π) (a : A.top) :
    compIsoRelabel A π hA (Comp.mk A.labelHom a) = Comp.mk (A.relabel π).labelHom a := rfl

/-- One corner level commutes with relabelling. -/
lemma cornerCons_relabel {m : ℕ} (c : Corner) (A : LSTower B m Q) (π : Q →o P) :
    cornerCons c (A.relabel π) = (cornerCons c A).relabel π := by
  cases c <;> rfl

/-- **Corner products commute with relabelling.** -/
lemma cornerShift_relabel {m : ℕ} (U : LSTower B (m + 1) Q) (π : Q →o P) :
    (k : ℕ) → (σ : Fin k → Corner) → (U.relabel π).cornerShift k σ = (U.cornerShift k σ).relabel π
  | 0, _ => rfl
  | k + 1, σ => by
    change cornerCons (σ 0) ((U.relabel π).cornerShift k (Fin.tail σ)) =
      (cornerCons (σ 0) (U.cornerShift k (Fin.tail σ))).relabel π
    rw [cornerShift_relabel U π k, cornerCons_relabel]

/-- **Corner trusses commute with relabelling.** -/
lemma cornerUnit_relabel (K : B ⥤ Q) (π : Q →o P) :
    (k : ℕ) → (σ : Fin k → Corner) →
      cornerUnit (K ⋙ π.monotone.functor) k σ = (cornerUnit K k σ).relabel π
  | 0, _ => rfl
  | k + 1, σ => by
    change cornerCons (σ 0) (cornerUnit (K ⋙ π.monotone.functor) k (Fin.tail σ)) =
      (cornerCons (σ 0) (cornerUnit K k (Fin.tail σ))).relabel π
    rw [cornerUnit_relabel K π k, cornerCons_relabel]

/-- Isomorphisms stay isomorphisms after relabelling. -/
lemma Coarsening.IsIso.relabel {A D : LSTower B n Q} {c : Coarsening A D} (hc : c.IsIso)
    (π : Q →o P) : (c.relabel π).IsIso := by
  obtain ⟨d, h₁, h₂⟩ := hc
  exact ⟨d.relabel π, Coarsening.ext fun e => DFunLike.congr_fun (congrArg Coarsening.toFun h₁) e,
    Coarsening.ext fun e => DFunLike.congr_fun (congrArg Coarsening.toFun h₂) e⟩

/-- **Corner cones are invariant under isomorphism**, in both directions. -/
lemma isCornerCone_iff_of_isIso {C : Type*} [Category C] {N N' : LSTower B n C}
    {c : Coarsening N N'} (hc : c.IsIso) : N.IsCornerCone ↔ N'.IsCornerCone := by
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨fun h => h.of_isIso hd, fun h => h.of_isIso hc⟩

lemma IsStratOpenCone.relabel {U : LSTower B n Q} (h : U.IsStratOpenCone) {π : Q →o P}
    (hπ : Function.Injective π) : (U.relabel π).IsStratOpenCone := by
  obtain ⟨hO, t, ht, hd, ho⟩ := h
  exact ⟨hO, t, ht, hd, fun y hy => ho y (hπ hy)⟩

lemma IsPointCone.relabel {K : B ⥤ Q} (h : IsPointCone K) {π : Q →o P}
    (hπ : Function.Injective π) : IsPointCone (K ⋙ π.monotone.functor) := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, fun b' hb' => h b' (hπ hb')⟩

/-- **Corner cones stay corner cones after an injective relabelling.** -/
theorem IsCornerCone.relabel {N : LSTower B n Q} (h : N.IsCornerCone) (π : Q →o P)
    (hπ : Function.Injective π) : (N.relabel π).IsCornerCone := by
  rcases h with ⟨σ, K, hK, c, hc⟩ | ⟨m, k, rfl, σ, U, hU, c, hc⟩
  · exact .inl ⟨σ, K ⋙ π.monotone.functor, hK.relabel hπ,
      (exists_isIso_congr (cornerUnit_relabel K π n σ).symm).1 ⟨c.relabel π, hc.relabel π⟩⟩
  · exact .inr ⟨m, k, rfl, σ, U.relabel π, hU.relabel hπ,
      (exists_isIso_congr (cornerShift_relabel U π k σ).symm).1 ⟨c.relabel π, hc.relabel π⟩⟩

lemma relabel_relabel_symm (W : LSTower B n Q) (e : Q ≃o P) :
    (W.relabel e.toHom').relabel e.symm.toHom' = W := by
  rcases W with ⟨Wt, WT, WL⟩
  change LSTower.mk Wt WT _ = LSTower.mk Wt WT WL
  congr 1
  exact StratCoarsening.functor_ext fun x => e.symm_apply_apply _

/-- **Corner cones are invariant under relabelling along order isomorphisms.** -/
theorem isCornerCone_relabel_iff (W : LSTower B n Q) (e : Q ≃o P) :
    (W.relabel e.toHom').IsCornerCone ↔ W.IsCornerCone := by
  refine ⟨fun h => ?_, fun h => h.relabel _ e.injective⟩
  have := h.relabel e.symm.toHom' e.symm.injective
  rwa [relabel_relabel_symm] at this

/-! ### The main invariance lemma -/

variable {B : PartOrd.{0}}

/-- **Endpoint-preserving normal forms commute with relabelling along order isomorphisms**, up
to isomorphism. -/
theorem exists_isIso_epnf_relabel (Y : LSTower B n Q) (e : Q ≃o P) :
    ∃ c : Coarsening (Y.relabel e.toHom').epnf.tgt (Y.epnf.tgt.relabel e.toHom'), c.IsIso := by
  obtain ⟨c, -, hc⟩ := exists_isIso_of_isEPNormal (Y.relabel e.toHom').epnf.map
    (Y.epnf.map.relabel e.toHom') (isEPTop_epnf _).1 (isEPTop_epnf Y).1 (isEPNormal_epnf _)
    (isEPNormal_mapLabel e (isEPNormal_epnf Y))
  exact ⟨c, hc⟩

/-- **The corner cone property of the normalized component splitting is invariant under
endpoint-preserving coarsenings matching the components**: if `r` is an endpoint-preserving
coarsening of the towers of `L` and `L'` and `e` an isomorphism of their component splittings
compatible with `r`, then the endpoint-preserving normal forms of `L.ccs` and `L'.ccs` are corner
cones together. -/
theorem isCornerCone_epnf_ccs_iff {L : LSTower B n Q} {L' : LSTower B n P}
    (e : Comp L.labelHom ≃o Comp L'.labelHom) (r : L.top →o L'.top)
    (hr : L.tower.IsEPCoarsening L'.tower r)
    (he : ∀ s, e (Comp.mk L.labelHom s) = Comp.mk L'.labelHom (r s)) :
    L'.ccs.epnf.tgt.IsCornerCone ↔ L.ccs.epnf.tgt.IsCornerCone := by
  set Y := L'.ccs
  let ℓ : Coarsening L.ccs (Y.relabel e.symm.toHom') :=
    ⟨r, hr.isCoarsening, StratCoarsening.functor_ext fun s => by
      change e.symm (Comp.mk L'.labelHom (r s)) = Comp.mk L.labelHom s
      exact (congrArg e.symm (he s).symm).trans (e.symm_apply_apply _)⟩
  have hℓ : ℓ.IsEP := hr
  obtain ⟨i₁, -, hi₁⟩ := exists_isIso_of_isEPNormal L.ccs.epnf.map
    (ℓ.comp (Y.relabel e.symm.toHom').epnf.map) (isEPTop_epnf _).1
    (hℓ.comp (isEPTop_epnf _).1) (isEPNormal_epnf _) (isEPNormal_epnf _)
  obtain ⟨i₂, hi₂⟩ := exists_isIso_epnf_relabel Y e.symm
  rw [isCornerCone_iff_of_isIso hi₁, isCornerCone_iff_of_isIso hi₂, isCornerCone_relabel_iff]

/-- Compact combinatorial conicality read in the local brace over any name of the base point. -/
lemma isCompactCombConicalAt_iff_over (A : LSTower B n P) (x : A.top) (b : B)
    (hb : A.tower.proj x = b) :
    A.IsCompactCombConicalAt x ↔ (A.localBraceOver x b hb).ccs.epnf.tgt.IsCornerCone := by
  subst hb; rfl

/-- **Endpoint-preserving labelled coarsenings preserve and reflect compact combinatorial
conicality** (MD Defn. 2.2.15). -/
theorem Coarsening.IsEP.isCompactCombConicalAt_iff {A D : LSTower B n P} {c : Coarsening A D}
    (hc : c.IsEP) (x : A.top) :
    D.IsCompactCombConicalAt (c.toFun x) ↔ A.IsCompactCombConicalAt x := by
  have hb' : D.tower.proj (c.toFun x) = A.tower.proj x := c.isCoarsening.proj_eq x
  rw [isCompactCombConicalAt_iff_over D (c.toFun x) _ hb']
  exact isCornerCone_epnf_ccs_iff (c.localBraceOver x _ rfl hb').compIso _
    (Coarsening.IsEP.localBraceOver hc x _ rfl hb') fun _ => rfl

end LSTower

namespace STower

variable {B : PartOrd.{u}}

/-- **Coarsenings keeping every dimension signature are endpoint-preserving.** -/
theorem IsCoarsening.isEPCoarsening_of_dimSig {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (h : T.IsCoarsening T' f)
    (hd : ∀ e, T'.dimSig (f e) = T.dimSig e) : T.IsEPCoarsening T' f := by
  induction T generalizing F' with
  | base => cases T'; exact h
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := h
    have hd' : ∀ e, T'.dimSig (a (p.proj e)) = T.dimSig (p.proj e) ∧ p'.dim (c.toFun e) = p.dim e := by
      intro e
      have := hd e
      rw [dimSig_snoc, dimSig_snoc, c.proj_toFun] at this
      exact ⟨by simpa using congrArg Fin.init this,
        by simpa using congrFun this (Fin.last _)⟩
    refine ⟨a, ih ha fun x => ?_, c, rfl, hc, (Bundle.HomOver.isEndPres_iff c).2 fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := p.proj_surjective x
      exact (hd' e).1
    · rw [(hd' e).2]
      exact he.dim_eq_zero

end STower

namespace LSTower

variable {B : PartOrd.{0}} {n : ℕ} {P : Type u₁} [PartialOrder P] {Q : Type u₂} [PartialOrder Q]

/-- **Labelled lower embeddings preserve and reflect compact combinatorial conicality**: their
restrictions to local braces keep dimension signatures, so they are endpoint-preserving. -/
theorem LowerEmb.isCompactCombConicalAt_iff {A A' : LSTower B n P} (q : LowerEmb A A')
    (x : A.top) : A'.IsCompactCombConicalAt (q.toFun x) ↔ A.IsCompactCombConicalAt x := by
  have hb' : A'.tower.proj (q.toFun x) = A.tower.proj x := q.proj_apply x
  rw [isCompactCombConicalAt_iff_over A' (q.toFun x) _ hb']
  let r := q.localBraceOver x _ rfl hb'
  refine isCornerCone_epnf_ccs_iff r.compIso _
    (r.isCoarsening.isEPCoarsening_of_dimSig fun s => ?_) fun _ => rfl
  change (A'.tower.localBraceOver (q.toFun x) _ hb').dimSig (q.toFun.restrictIic x (q.toFun x)
    le_rfl s) = (A.tower.localBraceOver x _ rfl).dimSig s
  simp only [STower.dimSig_localBraceOver]
  exact (q.isLowerEmb.dimSig_eq s.1).trans (STower.dimSig_localBraceOver _ _ _ _ s).symm

/-- **Compact combinatorial conicality is invariant under component-refining relabellings** of
the local brace. -/
theorem isCompactCombConicalAt_relabel_iff {A : LSTower B n Q} {π : Q →o P} (x : A.top)
    (hA : (A.localBraceOver x _ rfl).IsCompRefining π) :
    (A.relabel π).IsCompactCombConicalAt x ↔ A.IsCompactCombConicalAt x :=
  isCornerCone_epnf_ccs_iff (compIsoRelabel _ π hA) OrderHom.id (STower.IsEPCoarsening.id _)
    fun _ => rfl

end LSTower

end FCT.Truss
