module

public import FCT.Tangle.MorseTangle
public import FCT.Tangle.LowDimSingularities
public import FCT.Geometry.BoundaryInterval

/-!
# The compact marked boundary of a curve singularity

Wei's Morse tangles (Def 5.15–5.18, TT `SingularityCuts`) are read on the compact marked boundary
of the completion of a singularity, cut by its two marked end faces.  For curves, Wei's
`one_two_morse` route goes through `CompactChartExtension.compact_singularity` (the compactified
pair is a standard closed disk pair) and `markedBoundary_sphere`, then `FramingEndFaces`
(`marked_boundary_eq_ends_of_curve`, `end_empty_of_unmarked`).  Natively the count is
combinatorial, read off the lower link of the apex (statements only):

* **`LSTower.IsSingularity.markedBoundary_curve`**: for a fibrewise open `1`-singularity of height
  two over a one-point base, the marked boundary is the disjoint union of the two marked end
  faces, it is finite, and the two faces have two points between them.

The proof works on the cells of the completion.  No marked cell is lateral: the retraction of a
lateral cell is frame-extreme in its fibre, so regular at the top level, which a marked cell of a
`1`-CMD is not (`IsCMDmn.dimSig_eq_zero`).  A marked end cell is an old point `f` over a new end of
the first level, and `f ↦` its cell is a bijection onto the marked cells below the apex
(`height2_image_retr`).  Below the apex the first level is the frame-first and frame-last regular
elements (`OneTrussStr.isFirst_or_isLast_of_le_top`), and the marked cells form an antichain, so
the standard `(2, 1)` link pair of the apex (`link_of_isTangle`, `ncard_two_one`) counts them.

Finite marked sets have PL charts (`FCT.Geometry.isPLOn_of_finite`,
`FCT.Geometry.exists_isPLChart_split`).

Row GE20 of `docs/ReferenceResults.md`.
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry
open FCT.Truss.STower.Completion
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace FCT.Geometry

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T1Space E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **Every map is PL on a finite set.** -/
theorem isPLOn_of_finite {s : Set E} (hs : s.Finite) (f : E → F) : TauCeti.IsPLOn f s := by
  refine TauCeti.isPLOn_of_locally fun x hx => ⟨(s \ {x})ᶜ, (hs.sdiff.isClosed).isOpen_compl,
    fun h => h.2 rfl, ?_⟩
  have he : s ∩ (s \ {x})ᶜ = {x} := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun h => ⟨h ▸ hx, fun _ => h⟩⟩
  rw [he]
  refine (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (f x)) {x}).congr
    fun y hy => ?_
  rw [mem_singleton_iff.1 hy]
  rfl


/-- An equivalence of height2 finite sets, each split into height2 disjoint parts of the same sizes,
matching the parts. -/
theorem exists_equiv_split {α β : Type*} {S S₁ S₂ : Set α} {Z Z₁ Z₂ : Set β} (hS : S = S₁ ∪ S₂)
    (hZ : Z = Z₁ ∪ Z₂) (hSd : Disjoint S₁ S₂) (hZd : Disjoint Z₁ Z₂) (hSf : S.Finite)
    (hZf : Z.Finite) (h₁ : S₁.ncard = Z₁.ncard) (h₂ : S₂.ncard = Z₂.ncard) :
    ∃ e : S ≃ Z, ∀ x : S, (x : α) ∈ S₁ ↔ (e x : β) ∈ Z₁ := by
  classical
  subst hS hZ
  have : Finite S₁ := (hSf.subset subset_union_left).to_subtype
  have : Finite S₂ := (hSf.subset subset_union_right).to_subtype
  have : Finite Z₁ := (hZf.subset subset_union_left).to_subtype
  have : Finite Z₂ := (hZf.subset subset_union_right).to_subtype
  obtain ⟨e₁⟩ := Finite.card_eq.1 (by rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] :
    Nat.card S₁ = Nat.card Z₁)
  obtain ⟨e₂⟩ := Finite.card_eq.1 (by rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] :
    Nat.card S₂ = Nat.card Z₂)
  refine ⟨(Equiv.Set.union hSd).trans ((e₁.sumCongr e₂).trans (Equiv.Set.union hZd).symm),
    fun x => ?_⟩
  by_cases hx : (x : α) ∈ S₁
  · simp only [Equiv.trans_apply, Equiv.Set.union_apply_left hSd hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.Set.union_symm_apply_left]
    exact iff_of_true hx (e₁ _).2
  · have hx2 : (x : α) ∈ S₂ := x.2.resolve_left hx
    simp only [Equiv.trans_apply, Equiv.Set.union_apply_right hSd hx2, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.Set.union_symm_apply_right]
    exact iff_of_false hx fun h => disjoint_left.1 hZd h (e₂ _).2

variable {P : Type*} [PartialOrder P] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **A bijection of finite sets is a PL chart.**  A finite subset of a realisation and a finite
subset of a real normed space, split into parts of the same sizes, have a PL chart matching the
parts. -/
theorem exists_isPLChart_split {S S₁ S₂ : Set (OrdReal P)} {Z Z₁ Z₂ : Set V} (hS : S = S₁ ∪ S₂)
    (hZ : Z = Z₁ ∪ Z₂) (hSd : Disjoint S₁ S₂) (hZd : Disjoint Z₁ Z₂) (hSf : S.Finite)
    (hZf : Z.Finite) (h₁ : S₁.ncard = Z₁.ncard) (h₂ : S₂.ncard = Z₂.ncard) :
    ∃ φ : S ≃ₜ Z, IsPLChart S Z φ ∧ ∀ x : S, ((x : OrdReal P) ∈ S₁ ↔ (φ x : V) ∈ Z₁) ∧
      ((x : OrdReal P) ∈ S₂ ↔ (φ x : V) ∈ Z₂) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_split hS hZ hSd hZd hSf hZf h₁ h₂
  have : Finite S := hSf.to_subtype
  have : Finite Z := hZf.to_subtype
  let φ : S ≃ₜ Z := { e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  have hφ : ∀ x, φ x = e x := fun _ => rfl
  refine ⟨φ, ⟨?_, ?_⟩, fun x => ⟨he x, ?_⟩⟩
  · refine ⟨fun y => if h : ∃ x : S, coords (x : OrdReal P) = y then (e h.choose : V) else 0,
      isPLOn_of_finite (hSf.image _) _, fun x => ?_⟩
    have h : ∃ x' : S, coords (x' : OrdReal P) = coords (x : OrdReal P) := ⟨x, rfl⟩
    simp only [h, dite_true]
    rw [hφ, Subtype.ext (coords_injective h.choose_spec)]
  · refine ⟨fun y => if h : ∃ z : Z, (z : V) = y then coords (e.symm h.choose : OrdReal P) else 0,
      isPLOn_of_finite hZf _, fun z => ?_⟩
    have h : ∃ z' : Z, (z' : V) = z := ⟨z, rfl⟩
    simp only [h, dite_true]
    rw [Subtype.ext h.choose_spec]
    rfl
  · have hx : (x : OrdReal P) ∈ S₁ ∪ S₂ := hS ▸ x.2
    have hz : (φ x : V) ∈ Z₁ ∪ Z₂ := hZ ▸ (φ x).2
    constructor
    · intro h2
      exact hz.resolve_left fun h1 => disjoint_left.1 hSd ((he x).2 (hφ x ▸ h1)) h2
    · intro h2
      exact hx.resolve_left fun h1 => disjoint_left.1 hZd ((he x).1 h1) h2

end FCT.Geometry

namespace FCT.Truss

universe u

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- In a 1-truss with a greatest element `s`, a regular element is frame-first or frame-last. -/
theorem isFirst_or_isLast_of_le_top {s : T} (hs : ∀ y, y ≤ s) {e : T} (he : X.dim e = 1) :
    (∀ t, X.FLE e t) ∨ ∀ t, X.FLE t e := by
  by_cases hes : e = s
  · subst hes
    refine Or.inl fun t => ?_
    rw [X.eq_of_le_of_dim_eq_one (hs t) he]
    exact @le_refl T X.frame.toPreorder e
  have hlt : e < s := lt_of_le_of_ne (hs e) hes
  have key : ∀ {a b c : T}, X.FCov a b → X.FCov c b → a = c := fun h1 h2 =>
    @CovBy.unique_left T X.frame _ _ _ h1 h2
  have key' : ∀ {a b c : T}, X.FCov a b → X.FCov a c → b = c := fun h1 h2 =>
    @CovBy.unique_right T X.frame _ _ _ h1 h2
  have cl : ∀ {a b : T}, X.FCov a b → X.FLT a b := fun h => @CovBy.lt T X.frame.toLT _ _ h
  rcases ((X.lt_iff).1 hlt).1 with h | h
  · refine Or.inl fun t => ?_
    by_contra ht
    have ht' : X.FLT t e := @lt_of_not_ge T X.frame _ _ ht
    by_cases hts : t = s
    · subst hts
      exact @lt_asymm T X.frame.toPreorder _ _ (cl h) ht'
    have htl : t < s := lt_of_le_of_ne (hs t) hts
    rcases ((X.lt_iff).1 htl).1 with h' | h'
    · exact @lt_irrefl T X.frame.toPreorder _ ((key h' h) ▸ ht')
    · exact @lt_asymm T X.frame.toPreorder _ _ (cl h) (@lt_trans T X.frame.toPreorder _ _ _
        (cl h') ht')
  · refine Or.inr fun t => ?_
    by_contra ht
    have ht' : X.FLT e t := @lt_of_not_ge T X.frame _ _ ht
    by_cases hts : t = s
    · subst hts
      exact @lt_asymm T X.frame.toPreorder _ _ (cl h) ht'
    have htl : t < s := lt_of_le_of_ne (hs t) hts
    rcases ((X.lt_iff).1 htl).1 with h' | h'
    · exact @lt_asymm T X.frame.toPreorder _ _ (cl h) (@lt_trans T X.frame.toPreorder _ _ _ ht'
        (cl h'))
    · exact @lt_irrefl T X.frame.toPreorder _ ((key' h h') ▸ ht')

end OneTrussStr

namespace Bundle
variable {E F C : Type u} [PartialOrder E] [PartialOrder F] [PartialOrder C] {p : Bundle E F}
  (r : C →o E)

lemma stageRetr_isFirst {z : (p.pullback r).CplTot} (hz : z.1.2 = .lft) :
    p.IsFirst (p.stageRetr r z) := by
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  change pt = .lft at hz
  subst hz
  exact (pullback_isFirst_iff _).1
    ((isFirst_iff_of_eq (((p.pullback r).fibre c).fmin).2).2 (OneTrussStr.fmin_fLE _))

lemma stageRetr_isLast {z : (p.pullback r).CplTot} (hz : z.1.2 = .rgt) :
    p.IsLast (p.stageRetr r z) := by
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  change pt = .rgt at hz
  subst hz
  exact (pullback_isLast_iff _).1
    ((isLast_iff_of_eq (((p.pullback r).fibre c).fmax).2).2 (OneTrussStr.fLE_fmax _))

lemma stageRetr_old {z : (p.pullback r).CplTot} {g : PullTotal p r} (hz : z.1.2 = .old g) :
    p.stageRetr r z = g.1.2 := by
  obtain ⟨⟨c, pt⟩, hv⟩ := z
  change pt = .old g at hz
  subst hz
  rfl

lemma dim_of_isFirst (hO : ∀ x, (p.fibre x).IsOpen) {f : F} (hf : p.IsFirst f) : p.dim f = 1 := by
  change (p.fibre (p.proj f)).dim ⟨f, rfl⟩ = 1
  rw [OneTrussStr.eq_fmin hf]
  exact (OneTrussStr.lOpen_iff_dim_fmin _).1 ((OneTrussStr.isOpen_iff _).1 (hO _)).1

lemma dim_of_isLast (hO : ∀ x, (p.fibre x).IsOpen) {f : F} (hf : p.IsLast f) : p.dim f = 1 := by
  change (p.fibre (p.proj f)).dim ⟨f, rfl⟩ = 1
  rw [OneTrussStr.eq_fmax hf]
  exact (OneTrussStr.rOpen_iff_dim_fmax _).1 ((OneTrussStr.isOpen_iff _).1 (hO _)).2

end Bundle

namespace LSTower

variable {B E F : PartOrd.{0}} (p : Bundle B E) (q : Bundle E F) (L : F ⥤ Bool)

/-- A labelled tower of height height2, from its height2 bundles. -/
abbrev height2 : LSTower B 2 Bool := ⟨F, STower.snoc (STower.snoc STower.base p) q, L⟩


variable {p q L} [Subsingleton B]

/-- The first completed level. -/
abbrev cplLevel1 := (p.pullback (STower.base : STower B 0 B).completion.retr).CplTot

/-- Its retraction. -/
noncomputable abbrev cplRetr1 : cplLevel1 (p := p) →o E :=
  p.stageRetr (STower.base : STower B 0 B).completion.retr

section Core

omit [Subsingleton B] in
lemma height2_marked_dim (hc : (height2 p q L).IsCMDmn 1) {f : F} (hf : L.obj f = true) :
    q.dim f = 0 :=
  hc.dimSig_eq_zero (w := f) hf 1 le_rfl

lemma height2_isFirst_or_isLast (q : Bundle E F) {v : F} (hv : ∀ y, y ≤ v) {e : E}
    (he : p.dim e = 1) : p.IsFirst e ∨ p.IsLast e := by
  set X := p.fibre (p.proj e)
  have hs : ∀ y : {a : E // p.proj a = p.proj e},
      y ≤ (⟨q.proj v, Subsingleton.elim _ _⟩ : {a : E // p.proj a = p.proj e}) := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨f, hf⟩⟩ := (q.fibre y).nonempty
    change y ≤ q.proj v
    rw [← hf]
    exact q.proj.monotone (hv f)
  have he' : X.dim ⟨e, rfl⟩ = 1 := he
  exact X.isFirst_or_isLast_of_le_top hs he'

lemma height2_not_first_last {v : F} (hO : (height2 p q L).tower.IsFibOpen) (hv0 : p.dim
    (q.proj v) = 0) {e : E}
    (h1 : p.IsFirst e) (h2 : p.IsLast e) : False := by
  have hs : (⟨q.proj v, Subsingleton.elim _ _⟩ : {a : E // p.proj a = p.proj e}) = ⟨e, rfl⟩ :=
    @le_antisymm _ (p.fibre (p.proj e)).frame.toPartialOrder _ _ (h2 _) (h1 _)
  have he := Bundle.dim_of_isFirst hO.1.2 h1
  have he' : q.proj v = e := congrArg Subtype.val hs
  rw [← he', hv0] at he
  exact absurd he (by decide)

lemma height2_dim_of_marked {v : F} (hv : ∀ y, y ≤ v) (hc : (height2 p q L).IsCMDmn 1) {f : F}
    (hf : L.obj f = true)
    (hfv : f ≠ v) : p.dim (q.proj f) = 1 := by
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim (q.proj f)) with h | h
  · exfalso
    have hpe : p.proj (q.proj f) = p.proj (q.proj v) := Subsingleton.elim _ _
    have h1 : q.proj f = q.proj v := by
      have := (p.fibre (p.proj (q.proj v))).eq_of_le_of_dim_eq_zero
        (a := ⟨q.proj f, hpe⟩) (b := ⟨q.proj v, rfl⟩) (q.proj.monotone (hv f))
        ((p.dim_eq_fibre _).trans h)
      exact congrArg Subtype.val this
    have := (q.fibre (q.proj v)).eq_of_le_of_dim_eq_zero (a := ⟨f, h1⟩) (b := ⟨v, rfl⟩) (hv f)
      ((q.dim_eq_fibre _).trans (height2_marked_dim hc hf))
    exact hfv (congrArg Subtype.val this)
  · exact h

omit [Subsingleton B] in
lemma eq_lft_of_isEnd {c : cplLevel1 (p := p)} (h : c.1.2.IsEnd .lower) : c.1.2 = .lft := by
  obtain ⟨⟨b, pt⟩, hv⟩ := c
  cases pt <;> first | rfl | exact h.elim

omit [Subsingleton B] in
lemma eq_rgt_of_isEnd {c : cplLevel1 (p := p)} (h : c.1.2.IsEnd .upper) : c.1.2 = .rgt := by
  obtain ⟨⟨b, pt⟩, hv⟩ := c
  cases pt <;> first | rfl | exact h.elim

omit [Subsingleton B] in
lemma cplRetr1_isFirst_or_isLast {c : cplLevel1 (p := p)} {e : FrameEnd} (h : c.1.2.IsEnd e) :
    p.IsFirst (cplRetr1 c) ∨ p.IsLast (cplRetr1 c) := by
  rcases e
  · exact Or.inl (Bundle.stageRetr_isFirst _ (eq_lft_of_isEnd h))
  · exact Or.inr (Bundle.stageRetr_isLast _ (eq_rgt_of_isEnd h))

lemma height2_ends_inj {v : F} (hO : (height2 p q L).tower.IsFibOpen) (hv0 : p.dim (q.proj v) = 0)
    {c c' : cplLevel1 (p := p)} {e e' : FrameEnd} (h : c.1.2.IsEnd e) (h' : c'.1.2.IsEnd e')
    (hr : cplRetr1 c = cplRetr1 c') : c = c' := by
  have key : ∀ {c c' : cplLevel1 (p := p)}, c.1.2 = c'.1.2 → c = c' := fun {c c'} h =>
    Subtype.ext (Prod.ext (Subsingleton.elim (α := B) _ _) h)
  rcases e <;> rcases e'
  · exact key ((eq_lft_of_isEnd h).trans (eq_lft_of_isEnd h').symm)
  · exact (height2_not_first_last hO hv0 (Bundle.stageRetr_isFirst _ (eq_lft_of_isEnd h))
      (hr ▸ Bundle.stageRetr_isLast _ (eq_rgt_of_isEnd h'))).elim
  · exact (height2_not_first_last hO hv0 (hr ▸ Bundle.stageRetr_isFirst _ (eq_lft_of_isEnd h'))
      (Bundle.stageRetr_isLast _ (eq_rgt_of_isEnd h))).elim
  · exact key ((eq_rgt_of_isEnd h).trans (eq_rgt_of_isEnd h').symm)


/-- The completed top of a tower of height height2. -/
abbrev cplLevel2 := (q.pullback (cplRetr1 (p := p))).CplTot

omit [Subsingleton B] in
lemma height2_retr (z : (height2 p q L).tower.completion.top) :
    (height2 p q L).tower.completion.retr z = q.stageRetr (cplRetr1 (p := p)) (z : cplLevel2 (p
        := p) (q := q)) :=
  rfl

omit [Subsingleton B] in
/-- **The marked new cells of a completed curve singularity are old points over new ends**: no
marked cell lies on the lateral wall. -/
lemma height2_mem_markedNewCells (hO : (height2 p q L).tower.IsFibOpen)
    (hc : (height2 p q L).IsCMDmn 1)
    {z : (height2 p q L).tower.completion.top}
    (hz : z ∈ (height2 p q L).tower.completion.retr ⁻¹' marked L ∩
      (range (height2 p q L).tower.completion.incl)ᶜ) :
    ∃ g, (z : cplLevel2 (p := p) (q := q)).1.2 = .old g ∧
      ∃ e, ((z : cplLevel2 (p := p) (q := q)).1.1 : cplLevel1 (p := p)).1.2.IsEnd e := by
  obtain ⟨hm, hn⟩ := hz
  have hm' : L.obj (q.stageRetr (cplRetr1 (p := p)) (z : cplLevel2 (p := p) (q := q))) = true := hm
  have hold : ∃ g, (z : cplLevel2 (p := p) (q := q)).1.2 = .old g := by
    rcases h : (z : cplLevel2 (p := p) (q := q)).1.2 with _ | g | _
    · have h1 : q.dim (q.stageRetr (cplRetr1 (p := p)) (z : cplLevel2 (p := p) (q := q))) = 1 :=
        Bundle.dim_of_isFirst hO.2 (Bundle.stageRetr_isFirst _ h)
      rw [height2_marked_dim hc hm'] at h1
      exact absurd h1 (by decide)
    · exact ⟨g, rfl⟩
    · have h1 : q.dim (q.stageRetr (cplRetr1 (p := p)) (z : cplLevel2 (p := p) (q := q))) = 1 :=
        Bundle.dim_of_isLast hO.2 (Bundle.stageRetr_isLast _ h)
      rw [height2_marked_dim hc hm'] at h1
      exact absurd h1 (by decide)
  obtain ⟨g, hg⟩ := hold
  refine ⟨g, hg, ?_⟩
  rw [(height2 p q L).tower.compl_range_incl (by decide)] at hn
  rcases hn with (h | h) | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · rcases h with h | h | h
    · exact h.elim
    · change (z : cplLevel2 (p := p) (q := q)).1.2.IsEnd .lower at h
      rw [hg] at h
      exact h.elim
    · change (z : cplLevel2 (p := p) (q := q)).1.2.IsEnd .upper at h
      rw [hg] at h
      exact h.elim


variable {v : F} (hO : (height2 p q L).tower.IsFibOpen) (hc : (height2 p q L).IsCMDmn 1)
  (hv : ∀ y, y ≤ v) (hv0 : p.dim (q.proj v) = 0)

/-- The marked new cells of the completion. -/
noncomputable abbrev markedNewCells {N : ℕ} (A : LSTower B N Bool) : Set A.tower.completion.top :=
  A.tower.completion.retr ⁻¹' marked A.label ∩ (range A.tower.completion.incl)ᶜ

omit [Subsingleton B] in
include hO hc in
lemma height2_proj_retr_dim {z : (height2 p q L).tower.completion.top} (hz : z ∈ markedNewCells
    (height2 p q L)) :
    p.dim (q.proj ((height2 p q L).tower.completion.retr z)) = 1 := by
  obtain ⟨g, hg, e, he⟩ := height2_mem_markedNewCells hO hc hz
  have h1 : (height2 p q L).tower.completion.retr z = g.1.2 := Bundle.stageRetr_old _ hg
  have h2 : g.1.1 = (z : cplLevel2 (p := p) (q := q)).1.1 := by
    have := (z : cplLevel2 (p := p) (q := q)).2
    rw [hg] at this
    exact this
  rw [h1, ← g.2, h2]
  rcases cplRetr1_isFirst_or_isLast he with h | h
  · exact Bundle.dim_of_isFirst hO.1.2 h
  · exact Bundle.dim_of_isLast hO.1.2 h

include hO hc hv0 in
/-- Two marked new cells whose retractions are comparable are equal. -/
lemma height2_eq_of_retr_le {z w : (height2 p q L).tower.completion.top} (hz : z ∈ markedNewCells
    (height2 p q L))
    (hw : w ∈ markedNewCells (height2 p q L))
    (h : (height2 p q L).tower.completion.retr z ≤ (height2 p q L).tower.completion.retr w) : z = w
        := by
  obtain ⟨g, hg, e, he⟩ := height2_mem_markedNewCells hO hc hz
  obtain ⟨g', hg', e', he'⟩ := height2_mem_markedNewCells hO hc hw
  have hz1 : (height2 p q L).tower.completion.retr z = g.1.2 := Bundle.stageRetr_old _ hg
  have hw1 : (height2 p q L).tower.completion.retr w = g'.1.2 := Bundle.stageRetr_old _ hg'
  have hz2 : g.1.1 = (z : cplLevel2 (p := p) (q := q)).1.1 := by
    have := (z : cplLevel2 (p := p) (q := q)).2; rw [hg] at this; exact this
  have hw2 : g'.1.1 = (w : cplLevel2 (p := p) (q := q)).1.1 := by
    have := (w : cplLevel2 (p := p) (q := q)).2; rw [hg'] at this; exact this
  have dz := height2_proj_retr_dim hO hc hz
  have dw := height2_proj_retr_dim hO hc hw
  rw [hz1] at dz h
  rw [hw1] at dw h
  have hpe : p.proj (q.proj g.1.2) = p.proj (q.proj g'.1.2) := Subsingleton.elim _ _
  have hproj : q.proj g.1.2 = q.proj g'.1.2 := congrArg Subtype.val
    ((p.fibre (p.proj (q.proj g'.1.2))).eq_of_le_of_dim_eq_one (a := ⟨_, hpe⟩) (b := ⟨_, rfl⟩)
      (q.proj.monotone h) ((p.dim_eq_fibre _).trans dw))
  have hc1 : (z : cplLevel2 (p := p) (q := q)).1.1 = (w : cplLevel2 (p := p) (q := q)).1.1 := by
    refine height2_ends_inj hO hv0 he he' ?_
    rw [← hz2, ← hw2]
    exact g.2.trans (hproj.trans g'.2.symm)
  have hm : L.obj g.1.2 = true := by rw [← hz1]; exact hz.1
  have hf : g.1.2 = g'.1.2 := congrArg Subtype.val
    ((q.fibre (q.proj g'.1.2)).eq_of_le_of_dim_eq_zero (a := ⟨_, hproj⟩) (b := ⟨_, rfl⟩) h
      ((q.dim_eq_fibre _).trans (height2_marked_dim hc hm)))
  have hgg : g = g' := Subtype.ext (Prod.ext (hz2.trans (hc1.trans hw2.symm)) hf)
  exact Subtype.ext (Prod.ext hc1 (hg.trans (hgg ▸ hg'.symm)))

include hO hc hv0 in
lemma height2_isAntichain : IsAntichain (· ≤ ·) (markedNewCells (height2 p q L))
    := fun _ hz _ hw hne hle =>
  hne (height2_eq_of_retr_le hO hc hv0 hz hw ((height2 p q L).tower.completion.retr.monotone hle))

include hO hc hv hv0 in
lemma height2_image_retr : (height2 p q L).tower.completion.retr '' markedNewCells
    (height2 p q L) = marked L ∩ Iio v := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨hz.1, lt_of_le_of_ne (hv _) fun h => ?_⟩
    have := height2_proj_retr_dim hO hc hz
    rw [h, hv0] at this
    exact absurd this (by decide)
  · rintro ⟨hf, hfv⟩
    have hd := height2_dim_of_marked hv hc hf hfv.ne
    have hL : ∀ b, ((p.pullback (STower.base : STower B 0 B).completion.retr).fibre b).IsOpen :=
      fun b => (OneTrussStr.isOpen_ofOrderIso _).2 (hO.1.2 _)
    rcases height2_isFirst_or_isLast q hv hd with h | h
    · let c : cplLevel1 (p := p) := ⟨(p.proj (q.proj f), .lft), ((OneTrussStr.isOpen_iff _).1
        (hL _)).1⟩
      have hc1 : cplRetr1 c = q.proj f := Bundle.isFirst_unique hO.1.2 (Subsingleton.elim _ _)
        (Bundle.stageRetr_isFirst _ rfl) h
      let z : cplLevel2 (p := p) (q := q) := ⟨(c, .old ⟨(c, f), hc1⟩), rfl⟩
      refine ⟨z, ⟨hf, ?_⟩, rfl⟩
      rw [(height2 p q L).tower.compl_range_incl (by decide)]
      exact Or.inl (Or.inl trivial)
    · let c : cplLevel1 (p := p) := ⟨(p.proj (q.proj f), .rgt), ((OneTrussStr.isOpen_iff _).1
        (hL _)).2⟩
      have hc1 : cplRetr1 c = q.proj f := Bundle.isLast_unique hO.1.2 (Subsingleton.elim _ _)
        (Bundle.stageRetr_isLast _ rfl) h
      let z : cplLevel2 (p := p) (q := q) := ⟨(c, .old ⟨(c, f), hc1⟩), rfl⟩
      refine ⟨z, ⟨hf, ?_⟩, rfl⟩
      rw [(height2 p q L).tower.compl_range_incl (by decide)]
      exact Or.inl (Or.inr trivial)

end Core

/-- The marked end cells over one end. -/
noncomputable abbrev markedEndCells {N : ℕ} (A : LSTower B N Bool) (e : FrameEnd) :
    Set A.tower.completion.top :=
  A.tower.completion.retr ⁻¹' marked A.label ∩ A.tower.endCells e

omit [Subsingleton B] in
lemma markedEndCells_subset {N : ℕ} (A : LSTower B N Bool) (hN : 0 < N) (e : FrameEnd) :
    markedEndCells A e ⊆ markedNewCells A := fun z hz => by
  refine ⟨hz.1, ?_⟩
  rw [A.tower.compl_range_incl hN]
  rcases e
  · exact Or.inl (Or.inl hz.2)
  · exact Or.inl (Or.inr hz.2)

omit [Subsingleton B] in
lemma height2_markedNewCells_eq (hO : (height2 p q L).tower.IsFibOpen)
    (hc : (height2 p q L).IsCMDmn 1) :
    markedNewCells (height2 p q L) = markedEndCells (height2 p q L) .lower ∪ markedEndCells
        (height2 p q L) .upper := by
  refine subset_antisymm (fun z hz => ?_)
    (union_subset (markedEndCells_subset _ (by decide) _) (markedEndCells_subset _ (by decide) _))
  obtain ⟨g, -, e, he⟩ := height2_mem_markedNewCells hO hc hz
  rcases e
  · exact Or.inl ⟨hz.1, he⟩
  · exact Or.inr ⟨hz.1, he⟩

omit [Subsingleton B] in
lemma height2_disjoint : Disjoint (markedEndCells (height2 p q L) .lower) (markedEndCells
    (height2 p q L) .upper) := by
  refine disjoint_left.2 fun z h1 h2 => ?_
  have h1' := eq_lft_of_isEnd (p := p) h1.2
  have h2' := eq_rgt_of_isEnd (p := p) h2.2
  rw [h1'] at h2'
  cases h2'

lemma height2_ncard [Finite B] (hO : (height2 p q L).tower.IsFibOpen)
    (hs : (height2 p q L).IsSingularity 1) :
    (markedNewCells (height2 p q L)).ncard = 2 := by
  obtain ⟨v, hv, hz, htd⟩ := hs.2
  have hv0 : p.dim (q.proj v) = 0 := hz 0
  have hc := hs.1.1
  have hvm : v ∈ marked L := by
    change L.obj v = true
    cases h : L.obj v with
    | true => rfl
    | false =>
      have := (height2 p q L).totalDim_tdimSig_of_unmarked h
      omega
  have hinj : InjOn (height2 p q L).tower.completion.retr (markedNewCells (height2 p q L))
      := fun z hz w hw h =>
    height2_eq_of_retr_le hO hc hv0 hz hw h.le
  rw [← hinj.ncard_image, height2_image_retr hO hc hv hv0]
  have hK : IsAntichain (· ≤ ·) (marked L ∩ Iio v) := by
    intro f hf f' hf' hne hle
    have hd := height2_dim_of_marked hv hc hf.1 hf.2.ne
    have hd' := height2_dim_of_marked hv hc hf'.1 hf'.2.ne
    have hpe : p.proj (q.proj f) = p.proj (q.proj f') := Subsingleton.elim _ _
    have hproj : q.proj f = q.proj f' := congrArg Subtype.val
      ((p.fibre (p.proj (q.proj f'))).eq_of_le_of_dim_eq_one (a := ⟨_, hpe⟩) (b := ⟨_, rfl⟩)
        (q.proj.monotone hle) ((p.dim_eq_fibre _).trans hd'))
    exact hne (congrArg Subtype.val
      ((q.fibre (q.proj f')).eq_of_le_of_dim_eq_zero (a := ⟨_, hproj⟩) (b := ⟨_, rfl⟩) hle
        ((q.dim_eq_fibre _).trans (height2_marked_dim hc hf.1))))
  rw [← ncard_spanned hK]
  have hl := (height2 p q L).link_of_isTangle hO hs.1 hvm
  have h0 : totalDim ((height2 p q L).tower.dimSig v) = 0 := by
    simp [totalDim, hz]
  rw [h0] at hl
  exact hl.ncard_two_one (spanned_mono inter_subset_right)



omit [Subsingleton B] in
lemma exists_eq_height2 (A : LSTower B 2 Bool) : ∃ (E F : PartOrd.{0}) (p : Bundle B E) (q :
    Bundle E F)
    (L : F ⥤ Bool), A = height2 p q L := by
  obtain ⟨F, T, L⟩ := A
  cases T with
  | snoc T q =>
    cases T with
    | snoc T p =>
      cases T
      exact ⟨_, _, p, q, L, rfl⟩

/-- **The compact marked boundary of a curve singularity** (W `marked_boundary_eq_ends_of_curve`,
`markedBoundary_sphere` for `m = 1`): for a fibrewise open `1`-singularity of height height2 over a
one-point base, the marked boundary is the disjoint union of the height2 marked end faces, which
together have height2 points. -/
theorem IsSingularity.markedBoundary_curve [Finite B] (A : LSTower B 2 Bool)
    (hO : A.tower.IsFibOpen) (hs : A.IsSingularity 1) :
    A.markedBoundary = A.markedEndFace .lower ∪ A.markedEndFace .upper ∧
      Disjoint (A.markedEndFace .lower) (A.markedEndFace .upper) ∧
      (A.markedEndFace .lower).ncard + (A.markedEndFace .upper).ncard = 2 ∧
      A.markedBoundary.Finite := by
  obtain ⟨E, F, p, q, L, rfl⟩ := exists_eq_height2 A
  obtain ⟨v, hv, hz, -⟩ := hs.2
  have hv0 : p.dim (q.proj v) = 0 := hz 0
  have hM := height2_isAntichain hO hs.1.1 hv0
  have hb : (height2 p q L).markedBoundary = vertex _ '' markedNewCells (height2 p q L)
      := spanned_eq_image_vertex hM
  have he : ∀ e, (height2 p q L).markedEndFace e = vertex _ '' markedEndCells (height2 p q L) e
      := fun e =>
    spanned_eq_image_vertex (hM.subset (markedEndCells_subset _ (by decide) e))
  have hfin : (markedNewCells (height2 p q L)).Finite := by
    apply Set.finite_of_ncard_ne_zero
    rw [height2_ncard hO hs]
    decide
  have hinj := vertex_injective (orderComplex (height2 p q L).tower.completion.top)
  refine ⟨?_, ?_, ?_, hb ▸ hfin.image _⟩
  · rw [hb, he, he, height2_markedNewCells_eq hO hs.1.1, image_union]
  · rw [he, he]
    exact (disjoint_image_iff hinj).2 height2_disjoint
  · rw [he, he, ncard_image_of_injective _ hinj, ncard_image_of_injective _ hinj,
      ← ncard_union_eq height2_disjoint (hfin.subset (markedEndCells_subset _ (by decide) _))
        (hfin.subset (markedEndCells_subset _
            (by decide) _)), ← height2_markedNewCells_eq hO hs.1.1, height2_ncard hO hs]

end LSTower
end FCT.Truss

