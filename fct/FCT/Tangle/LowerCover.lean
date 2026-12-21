module

public import FCT.Truss.LowerEmbedding
public import FCT.Tangle.Sides
public import FCT.Geometry.Singularity

/-!
# Tangles on a cover by lower embeddings

A lower embedding of towers over the identity of the base (`STower.IsLowerEmbOver`) keeps
dimension signatures (`STower.IsLowerEmbOver.dimSig_eq`) and restricts to a coarsening of local
braces (`STower.IsLowerEmbOver.localBraceOver`, through `Bundle.HomOver.restrict`), so a labelled
lower embedding (`LSTower.LowerEmb`) keeps transverse signatures (`LSTower.LowerEmb.tdimSig_map`,
Wei `transverse_invariance_of_local` with `lower_restriction_coarsening`).  The cells below an
image cell are the images of the cells below, so the link test of Prop 3.12 is read on either
side (`LSTower.LowerEmb.link_iff`, Wei `lower_restriction_link_iff`).

Hence the tangle condition is local for covers by lower embeddings
(`LSTower.isTangle_iff_of_cover`, Wei `GluingTangles.tests_lower_cover`): a tower jointly covered
by labelled lower embeddings of fibrewise-open towers over a point is a tangle exactly when every
piece is.  Lower embeddings compose with appending (`STower.IsLowerEmbOver.append`).

## Main declarations

* `STower.IsLowerEmbOver.dimSig_eq`, `STower.IsLowerEmbOver.localBraceOver`,
  `STower.IsLowerEmbOver.append`, `STower.iioIsoOfLowerEmb`.
* `LSTower.LowerEmb`, `LowerEmb.localBraceOver`, **`LowerEmb.tdimSig_map`**, `LowerEmb.link_iff`.
* **`LSTower.isCMDmn_iff_of_cover`**, **`LSTower.isTangle_iff_of_cover`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory Set FCT.Geometry

universe u

namespace STower

variable {B B' : PartOrd.{u}}

/-- **Lower embeddings keep dimension signatures.** -/
theorem IsLowerEmbOver.dimSig_eq {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B' n F'} {β : B →o B'} {f : F →o F'} (hf : T.IsLowerEmbOver T' β f) (x : F) :
    T'.dimSig (f x) = T.dimSig x := by
  induction T generalizing F' with
  | base =>
    cases T'
    exact funext fun i => i.elim0
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    rw [dimSig_snoc, dimSig_snoc, c.proj_toFun, ih ha, hc.dim_eq]

/-- **Lower embeddings over the identity restrict to coarsenings of local braces**: the cells
below `x` and below its image are matched bijectively, level by level, keeping dimensions. -/
theorem IsLowerEmbOver.localBraceOver {n : ℕ} {F F' : PartOrd.{u}} {T : STower B n F}
    {T' : STower B n F'} {f : F →o F'} (hf : T.IsLowerEmbOver T' OrderHom.id f) (x : F) (y : F')
    (hxy : f x = y) (b : B) (hb : T.proj x = b) (hb' : T'.proj y = b) :
    (T.localBraceOver x b hb).IsCoarsening (T'.localBraceOver y b hb')
      (f.restrictIic x y hxy.le) := by
  induction T generalizing F' b with
  | base =>
    cases T'
    obtain ⟨rfl, -, -⟩ := hf
    subst hxy
    cases hb
    exact OrderHom.ext _ _ rfl
  | snoc T p ih =>
    cases T' with | snoc T' p' =>
    obtain ⟨a, ha, c, rfl, hc⟩ := hf
    have hpy : a (p.proj x) = p'.proj y := (c.proj_toFun x).symm.trans (congrArg p'.proj hxy)
    refine ⟨_, ih ha (p.proj x) (p'.proj y) hpy b hb hb', c.restrict x y hxy.le, rfl, fun e => ?_⟩
    refine ⟨fun s hs => ?_, fun t => ?_⟩
    · change (p'.fibre _).dim _ = 1
      rw [← Bundle.dim_val]
      change p'.dim (c.toFun s.1.1) = 1
      rw [hc.dim_eq]
      exact (Bundle.dim_val p ⟨s.1.1, congrArg Subtype.val s.2⟩).trans hs
    · obtain ⟨s, hs⟩ := hc.isLowerSet (hxy ▸ t.1.2 : t.1.1 ≤ c.toFun x) ⟨x, rfl⟩
      have hsx : s ≤ x := hc.le_of_le s x (hs ▸ t.1.2 |>.trans_eq hxy.symm)
      have hse : p.proj s = e.1 := by
        apply (ha.le_iff _ _).1 (le_of_eq _) |>.antisymm ((ha.le_iff _ _).1 (le_of_eq _))
        · rw [← c.proj_toFun, hs]; exact congrArg Subtype.val t.2
        · rw [← c.proj_toFun, hs]; exact (congrArg Subtype.val t.2).symm
      exact ⟨⟨⟨s, hsx⟩, Subtype.ext hse⟩, Subtype.ext (Subtype.ext hs)⟩

/-- **Lower embeddings compose with appending.** -/
theorem IsLowerEmbOver.append {n : ℕ} {E E' : PartOrd.{u}} {S : STower B n E} {S' : STower B' n E'}
    {β : B →o B'} {a : E →o E'} (ha : S.IsLowerEmbOver S' β a) : ∀ {k : ℕ} {F F' : PartOrd.{u}}
    {U : STower E k F} {U' : STower E' k F'} {f : F →o F'}, U.IsLowerEmbOver U' a f →
    (S.append U).IsLowerEmbOver (S'.append U') β f
  | 0, _, _, .base, .base, f, hf => by
    obtain ⟨rfl, -, -⟩ := hf
    exact ha
  | _ + 1, _, _, .snoc U p, .snoc U' p', f, hf => by
    obtain ⟨b, hb, c, rfl, hc⟩ := hf
    exact ⟨b, ha.append hb, c, rfl, hc⟩

/-- The cells below a cell and below its image under an order embedding onto a lower set. -/
noncomputable def iioIsoOfLowerEmb {F F' : Type*} [PartialOrder F] [PartialOrder F'] (f : F →o F')
    (hf : ∀ a b, f a ≤ f b ↔ a ≤ b) (hl : IsLowerSet (range f)) (y : F) :
    Iio y ≃o Iio (f y) :=
  RelIso.ofSurjective
    ⟨⟨fun s => ⟨f s.1, lt_of_le_not_ge (f.monotone s.2.le) fun h => s.2.not_ge ((hf _ _).1 h)⟩,
      fun s t h => Subtype.ext (le_antisymm ((hf _ _).1 (congrArg Subtype.val h).le)
        ((hf _ _).1 (congrArg Subtype.val h).ge))⟩, fun {s t} => hf s.1 t.1⟩
    fun t => by
      obtain ⟨s, hs⟩ := hl t.2.le ⟨y, rfl⟩
      refine ⟨⟨s, lt_of_le_not_ge ((hf _ _).1 (hs ▸ t.2.le)) fun h => ?_⟩, Subtype.ext hs⟩
      exact t.2.not_ge (hs ▸ f.monotone h)

@[simp] lemma iioIsoOfLowerEmb_apply {F F' : Type*} [PartialOrder F] [PartialOrder F']
    (f : F →o F') (hf : ∀ a b, f a ≤ f b ↔ a ≤ b) (hl : IsLowerSet (range f)) (y : F)
    (s : Iio y) : (iioIsoOfLowerEmb f hf hl y s).1 = f s.1 := rfl

end STower

namespace LSTower

variable {B : PartOrd.{u}} {n : ℕ} {C : Type*} [Category C]

/-- A **labelled lower embedding** of labelled towers over the same base. -/
structure LowerEmb (A A' : LSTower B n C) where
  /-- The top total map. -/
  toFun : A.top →o A'.top
  isLowerEmb : A.tower.IsLowerEmbOver A'.tower OrderHom.id toFun
  label : toFun.monotone.functor ⋙ A'.label = A.label

namespace LowerEmb

variable {A A' : LSTower B n C} (q : LowerEmb A A')

lemma label_obj (x : A.top) : A'.label.obj (q.toFun x) = A.label.obj x :=
  Functor.congr_obj q.label x

lemma proj_apply (x : A.top) : A'.tower.proj (q.toFun x) = A.tower.proj x :=
  q.isLowerEmb.proj_apply x

/-- **A labelled lower embedding restricts to a coarsening of labelled local braces.** -/
def localBraceOver (x : A.top) (b : B) (hb : A.tower.proj x = b)
    (hb' : A'.tower.proj (q.toFun x) = b) :
    Coarsening (A.localBraceOver x b hb) (A'.localBraceOver (q.toFun x) b hb') where
  toFun := q.toFun.restrictIic x (q.toFun x) le_rfl
  isCoarsening := q.isLowerEmb.localBraceOver x _ rfl b hb hb'
  label := by
    have := OrderHom.restrictIic_functor_comp q.toFun x (q.toFun x) le_rfl A'.label
    rw [q.label] at this
    exact this

/-- **Labelled lower embeddings keep transverse signatures.** -/
theorem tdimSig_map (x : A.top) : A'.tdimSig (q.toFun x) = A.tdimSig x := by
  have hb' : A'.tower.proj (q.toFun x) = A.tower.proj x := q.proj_apply x
  set LD := A'.localBraceOver (q.toFun x) _ hb'
  let r : Coarsening (A.localBraceOver x _ rfl) LD := q.localBraceOver x _ rfl hb'
  let R : Out (A.localBraceOver x _ rfl) := ⟨LD.nf.tgt, r.comp LD.nf.map⟩
  have hR : IsTop R :=
    (isTop_iff_isNormal_tgt R).2 (isNormal_tgt_of_isTop (A := LD) LD.isTop_nf)
  rw [A.tdimSig_eq_of_isTop x rfl hR, ← A'.tdimSigOver_eq (q.toFun x) _ hb']
  rfl

lemma dimSig_map (x : A.top) : A'.tower.dimSig (q.toFun x) = A.tower.dimSig x :=
  q.isLowerEmb.dimSig_eq x

lemma le_iff (x y : A.top) : q.toFun x ≤ q.toFun y ↔ x ≤ y := q.isLowerEmb.le_iff x y

lemma isLowerSet_range : IsLowerSet (range q.toFun) := q.isLowerEmb.isLowerSet_range

end LowerEmb

open STower.Completion

/-- The link condition of Prop 3.12 at a cell, in the form of `isTangle_iff_links`. -/
def LinkAt (A : LSTower B n Bool) (m : ℕ) (x : A.top) : Prop :=
  totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)) ≤ m ∧
    StandardSpherePair (spanned (Iio (A.tower.completion.incl x)))
      (spanned (A.tower.completion.incl '' marked A.label ∩ Iio (A.tower.completion.incl x)))
      (n - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)))
      (m - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)))

/-- **The link test is read on either side of a labelled lower embedding.** -/
theorem LowerEmb.link_iff [Finite B] {A A' : LSTower B n Bool} (q : LowerEmb A A')
    (hA : A.tower.IsFibOpen) (hA' : A'.tower.IsFibOpen) (m : ℕ) (x : A.top) :
    A.LinkAt m x ↔ A'.LinkAt m (q.toFun x) := by
  unfold LinkAt
  rw [STower.completion_dimSig_incl, STower.completion_dimSig_incl, q.dimSig_map]
  refine and_congr Iff.rfl (STower.link_iff_of_orderIso A.tower hA A'.tower hA'
    (STower.iioIsoOfLowerEmb q.toFun q.le_iff q.isLowerSet_range x) fun s => ?_)
  change A.label.obj s.1 = true ↔ A'.label.obj (q.toFun s.1) = true
  rw [q.label_obj]

variable {ι : Type*}

/-- **The CMD condition is local for covers by labelled lower embeddings.** -/
theorem isCMDmn_iff_of_cover (A : LSTower B n Bool) (P : ι → LSTower B n Bool)
    (q : ∀ i, LowerEmb (P i) A) (hcov : ∀ x, ∃ i y, (q i).toFun y = x) [Nonempty A.top]
    (m : ℕ) : A.IsCMDmn m ↔ ∀ i, (P i).IsCMDmn m := by
  constructor
  · rintro ⟨hm, hc, hb⟩ i
    refine ⟨hm, fun y => ?_, fun y hy => ?_⟩
    · rw [← (q i).tdimSig_map]; exact hc _
    · rw [← (q i).tdimSig_map]; exact hb _ (((q i).label_obj y).trans hy)
  · intro h
    obtain ⟨i, -, -⟩ := hcov (Classical.arbitrary A.top)
    refine ⟨(h i).1, fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨j, y, rfl⟩ := hcov x
      rw [(q j).tdimSig_map]; exact (h j).2.1 y
    · obtain ⟨j, y, rfl⟩ := hcov x
      rw [(q j).tdimSig_map]; exact (h j).2.2 y (((q j).label_obj y).symm.trans hx)

/-- **The tangle condition is local for covers by labelled lower embeddings** (Wei
`GluingTangles.tests_lower_cover`): over a point, a fibrewise-open tower jointly covered by
labelled lower embeddings of fibrewise-open towers is a tangle exactly when every piece is. -/
theorem isTangle_iff_of_cover [Finite B] [Subsingleton B] (A : LSTower B n Bool)
    (hA : A.tower.IsFibOpen) (P : ι → LSTower B n Bool) (hP : ∀ i, (P i).tower.IsFibOpen)
    (q : ∀ i, LowerEmb (P i) A) (hcov : ∀ x, ∃ i y, (q i).toFun y = x) [Nonempty A.top]
    (m : ℕ) : A.IsTangle m ↔ ∀ i, (P i).IsTangle m := by
  constructor
  · intro h i
    have hc := (isCMDmn_iff_of_cover A P q hcov m).1 h.1 i
    refine ((P i).isTangle_iff_links (hP i) hc).2 fun y hy => ?_
    have hy' : (q i).toFun y ∈ marked A.label := ((q i).label_obj y).trans hy
    exact ((q i).link_iff (hP i) hA m y).2 ((A.isTangle_iff_links hA h.1).1 h _ hy')
  · intro h
    have hc := (isCMDmn_iff_of_cover A P q hcov m).2 fun i => (h i).1
    refine (A.isTangle_iff_links hA hc).2 fun x hx => ?_
    obtain ⟨i, y, rfl⟩ := hcov x
    have hy : y ∈ marked (P i).label := ((q i).label_obj y).symm.trans hx
    exact ((q i).link_iff (hP i) hA m y).1 (((P i).isTangle_iff_links (hP i) (h i).1).1 (h i) y hy)

end LSTower

end FCT.Truss
