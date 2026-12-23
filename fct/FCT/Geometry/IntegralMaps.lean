module

public import FCT.Geometry.IntegralFraming

/-!
# Truss translation maps of final-vector maps

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), Ch. 3 and §3.2.  A final-vector map
between the gradient framed regular cell complexes of two closed trusses over a point is the top map of a
singular map of trusses (Constr 3.31, for final-vector maps).  So the proframed complex translation functor is full, and
on blocks it is an equivalence onto framed regular cells (Thm 3.1).

The proof is an induction on the dimension, one bundle at a time.

* **Frame monotonicity.**  Two consecutive elements of a fibre of the top bundle span a final frame
  vector of the regular one, with the top label.  A final-vector map collapses it, or sends it to a
  vector with the top label, which lies in a fibre and is oriented by the fibre frame order.  So
  fibres go to fibres, frame-monotonically (`hfle` in the proof).
* **The base map** `a` is read off on fibres.  It is cellular since `f` is.
* **Singular elements go to singular elements**, by induction from the top of the poset.  The
  final frame vectors of a singular element have a label below the top one.  If `f` keeps them, the image is not
  regular, since the final frame label of a regular element is the top one.  If `f` collapses them, `f x`
  is the image of a final-vector partner above `x`, singular by induction.  A point goes to a point by
  cellularity.
* **The base map is a final-vector map.**  The final frame vectors of a base element `z` lift to those of a
  singular element `x` over `z`, with labels shifted by `castSucc`
  (`STower.Partners.snoc_sing`).  The image `f x` is singular, so the kept final frame vectors of `x`
  project to final frame vectors of `a z` (`STower.isFinalVec_proj`).

Main results:

* **`STower.isSingMap_of_isFinalVecMap`** (DD Constr 3.31 for final-vector maps): a final-vector map of gradient
  framed regular cell complexes of closed trusses over a point is singular.
* **`ClTruss.gradCell`** is full and faithful (`ClTruss.fullyFaithfulGradCell`); so is its lift
  to combinatorially flat complexes.
* **`ClTruss.flEquivalence`** (DD Thm 3.2 for combinatorially flat complexes): the proframed complex translation functor is an equivalence from
  closed trusses over a point with singular maps to combinatorially flat framed regular cell complexes with
  final-vector maps, essential surjectivity being `FrCellComplex.exists_iso_gradCell_of_isCombFlat`.
* **`ClTruss.blockEquivalence`** (DD Thm 3.1): the proframed complex translation functor restricts to an
  equivalence from closed truss blocks with singular maps to framed regular cells with final-vector
  maps.

DD's literal framed cellular maps (Def 1.239, Def 1.257) would not do: the square-onto-bigon map in the
module documentation of `FCT.Geometry.FramedCellMaps` is framed cellular in DD's sense but is not
the gradient of a singular map.
-/

@[expose] public section

noncomputable section

universe u

open Set

namespace FCT.Truss

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- **Induction along frame covers**: a reflexive transitive relation holding on frame covers
holds on the frame order. -/
theorem fLE_rel_induction (R : T → T → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hcov : ∀ a b, X.FCov a b → R a b) {a b : T}
    (h : X.FLE a b) : R a b := by
  have : Finite X.Fr := X.finite
  revert h
  refine WellFoundedGT.induction (α := X.Fr) (motive := fun a => X.FLE a b → R a b) a ?_
  intro a ih hab
  by_cases e : a = b
  · subst e
    exact hrefl a
  obtain ⟨c, hc, hcb⟩ := X.exists_fCov_of_fLT (X.fLT_of_fLE_of_ne hab e)
  exact htrans _ _ _ (hcov _ _ hc) (ih c (X.fLT_of_fCov hc) hcb)

end OneTrussStr

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] {p : Bundle E F}

/-- Every fibre of a bundle with closed fibres has a singular element. -/
lemma exists_dim_eq_zero (hc : ∀ y, (p.fibre y).IsClosed) (y : E) :
    ∃ e, p.proj e = y ∧ p.dim e = 0 := by
  obtain ⟨s⟩ := (p.fibre y).nonempty
  rcases OneTrussStr.fin2_eq_zero_or_one ((p.fibre y).dim s) with h | h
  · exact ⟨s.1, s.2, (dim_mk s).trans h⟩
  · obtain ⟨c, -, -, -, -, -, hd, -⟩ := OneTrussStr.exists_neighbours (hc y) h
    exact ⟨c.1, c.2, (dim_mk c).trans hd⟩

/-- In a bundle with closed fibres, every element lies below an element over any larger base
point. -/
lemma exists_le_proj_eq (hc : ∀ y, (p.fibre y).IsClosed) (e : F) {y : E} (hy : p.proj e ≤ y) :
    ∃ e', p.proj e' = y ∧ e ≤ e' := by
  rcases OneTrussStr.fin2_eq_zero_or_one (p.dim e) with h | h
  · exact ⟨_, up_spec hc h hy⟩
  · obtain ⟨c, -, -, -, hlt, -, hd, -⟩ :=
      OneTrussStr.exists_neighbours (hc (p.proj e)) (a := ⟨e, rfl⟩) h
    have hcd : p.dim c.1 = 0 := (dim_mk c).trans hd
    obtain ⟨h1, h2⟩ := up_spec hc hcd (show p.proj c.1 ≤ y by rw [c.2]; exact hy)
    exact ⟨_, h1, (show e ≤ c.1 from hlt.le).trans h2⟩

/-- Sheets through a singular element are monotone in the base point. -/
lemma up_le_up (hc : ∀ y, (p.fibre y).IsClosed) {x : F} (hx : p.dim x = 0) {c d : E}
    (hxc : p.proj x ≤ c) (hcd : c ≤ d) : p.up x c ≤ p.up x d := by
  obtain ⟨h1, h2⟩ := up_spec hc hx hxc
  have hc0 := dim_eq_zero_of_le hc hx h2
  obtain ⟨h3, h4⟩ := up_spec hc hc0 (show p.proj (p.up x c) ≤ d by rw [h1]; exact hcd)
  have := (existsUnique_up hc hx (hxc.trans hcd)).unique ⟨h3, h2.trans h4⟩
    (up_spec hc hx (hxc.trans hcd))
  rwa [this] at h4

end Bundle

end FCT.Truss

namespace FCT.Geometry.FrCellComplex

variable {m : ℕ} {D : FrCellComplex.{u} m}

/-- Final frame vectors along equalities of their endpoints. -/
lemma exists_isFinalVec_of_eq {x a b x' a' b' : D.X} {h : D.K.IsSimplex ![a, b]}
    (hx : D.IsFinalVec x h) (ex : x = x') (ea : a = a') (eb : b = b') :
    ∃ h' : D.K.IsSimplex ![a', b'], D.IsFinalVec x' h' ∧ D.F.lab h' = D.F.lab h := by
  subst ex ea eb
  exact ⟨h, hx, rfl⟩

end FCT.Geometry.FrCellComplex

namespace FCT.Truss.STower

open FCT.Geometry

variable {B : PartOrd.{u}} [Subsingleton B] [Finite B]

/-- A vector of the ordered nerve of `snoc T p` has the top label exactly when it lies in a
fibre. -/
lemma lab_snoc_eq_last_iff {n : ℕ} {E F : PartOrd.{u}} {T : STower B n E} {p : Bundle E F}
    (hT : (snoc T p).IsFibClosed) {a b : F} (h : (snoc T p).cplx.IsSimplex ![a, b]) :
    (toFrCellComplex _ hT).F.lab h = Fin.last n ↔ p.proj a = p.proj b := by
  rw [lab_toFrCellComplex]
  refine ⟨fun e => by_contra fun hne => ?_, fun e => glab_snoc_eq T p _ e⟩
  rw [glab_snoc_ne T p _ hne] at e
  exact Fin.castSucc_ne_last _ e

omit [Subsingleton B] [Finite B] in
/-- The lexicographic frame order inside a fibre is the fibre frame order. -/
lemma fibLT_of_lexLT {n : ℕ} {E F : PartOrd.{u}} {T : STower B n E} {p : Bundle E F} {a b : F}
    (h : (snoc T p).LexLT a b) (e : p.proj a = p.proj b) : p.FibLT a b :=
  h.resolve_left fun h' => h'.1 e

/-- **Over a singular element, a final frame vector across fibres projects to a final frame vector**, its
label shifted by `castSucc`. -/
lemma isFinalVec_proj {n : ℕ} {E F : PartOrd.{u}} {T : STower B n E} {p : Bundle E F}
    (hT : (snoc T p).IsFibClosed) {x : F} (hx : p.dim x = 0) {a b : F}
    (h : (snoc T p).cplx.IsSimplex ![a, b]) (hax : (toFrCellComplex _ hT).IsFinalVec x h)
    (hab : p.proj a ≠ p.proj b) :
    ∃ h' : (toFrCellComplex T hT.1).K.IsSimplex ![p.proj a, p.proj b],
      (toFrCellComplex T hT.1).IsFinalVec (p.proj x) h' ∧
      (toFrCellComplex _ hT).F.lab h = ((toFrCellComplex T hT.1).F.lab h').castSucc := by
  have hcl := hT.2
  /- The projection of a vector across fibres is a vector, with the shifted label. -/
  have hproj : ∀ ⦃c d : F⦄ (hcd : (snoc T p).cplx.IsSimplex ![c, d]), p.proj c ≠ p.proj d →
      ∃ h' : T.cplx.IsSimplex ![p.proj c, p.proj d],
        (toFrCellComplex _ hT).F.lab hcd = ((toFrCellComplex T hT.1).F.lab h').castSucc := by
    intro c d hcd hne
    obtain ⟨hc, hl⟩ := (isSimplex_pair_iff _).1 hcd
    have h' : T.cplx.IsSimplex ![p.proj c, p.proj d] := (isSimplex_pair_iff _).2
      ⟨hc.imp (fun h => p.proj.monotone h) (fun h => p.proj.monotone h),
        (hl.resolve_right fun h => hne (p.proj_eq_of_fibLT h)).2⟩
    refine ⟨h', ?_⟩
    rw [lab_toFrCellComplex, lab_toFrCellComplex, glab_snoc_ne T p _ hne]
  obtain ⟨h', hl⟩ := hproj h hab
  refine ⟨h', ⟨hax.1.imp (congrArg p.proj) (congrArg p.proj), p.proj.monotone hax.2.1,
    p.proj.monotone hax.2.2.1, fun c d hcd hxc hxd => ?_⟩, hl⟩
  /- Lift a vector of the closed cell of `p x` along the sheets through `x`. -/
  obtain ⟨hc₁, hc₂⟩ := Bundle.up_spec hcl hx hxc
  obtain ⟨hd₁, hd₂⟩ := Bundle.up_spec hcl hx hxd
  have hne : p.proj (p.up x c) ≠ p.proj (p.up x d) := by
    rw [hc₁, hd₁]
    exact (toFrCellComplex T hT.1).K.ne_of_isSimplex_pair hcd
  obtain ⟨hc, hlex⟩ := (isSimplex_pair_iff _).1 hcd
  have hcd' : (snoc T p).cplx.IsSimplex ![p.up x c, p.up x d] := (isSimplex_pair_iff _).2
    ⟨hc.imp (Bundle.up_le_up hcl hx hxc) (Bundle.up_le_up hcl hx hxd),
      Or.inl ⟨hne, by rw [hc₁, hd₁]; exact hlex⟩⟩
  obtain ⟨h'', hl''⟩ := hproj hcd' hne
  have := hax.2.2.2 hcd' hc₂ hd₂
  rw [hl'', hl, Fin.castSucc_le_castSucc_iff] at this
  refine le_of_eq_of_le ?_ this
  exact (toFrCellComplex T hT.1).F.lab_congr hcd hc₁.symm hd₁.symm

/-- **Final-vector maps of proframed complex translations of closed trusses are singular** (DD Constr 3.31,
for final-vector maps): a final-vector map `f` between the gradient framed regular cell complexes of two fibrewise
closed towers over a point is the top map of a singular map of towers. -/
theorem isSingMap_of_isFinalVecMap : {n : ℕ} → {F F' : PartOrd.{u}} → (T : STower B n F) →
    (T' : STower B n F') → (hT : T.IsFibClosed) → (hT' : T'.IsFibClosed) → {f : F → F'} →
    (hf : FrCellComplex.IsFinalVecMap (C := toFrCellComplex T hT) (D := toFrCellComplex T' hT') f) →
    T.IsSingMap T' ⟨f, hf.1.1⟩
  | 0, _, _, base, base, _, _, _, _ => OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)
  | n + 1, F, F', snoc (E := E) T p, snoc (E := E') T' p', hT, hT', f, hf => by
    have hcl := hT.2
    have hcl' := hT'.2
    /- Frame covers in a fibre span final frame vectors with the top label. -/
    have hcov : ∀ ⦃y : E⦄ (s t : {e : F // p.proj e = y}), (p.fibre y).FCov s t →
        p'.proj (f s.1) = p'.proj (f t.1) ∧ (f s.1 = f t.1 ∨ p'.FibLT (f s.1) (f t.1)) := by
      intro y s t hst
      obtain ⟨x, hab, hax, hlab⟩ : ∃ (x : F) (hab : (snoc T p).cplx.IsSimplex ![s.1, t.1]),
          (toFrCellComplex _ hT).IsFinalVec x hab ∧
            (toFrCellComplex _ hT).F.lab hab = Fin.last n := by
        rcases OneTrussStr.fin2_eq_zero_or_one ((p.fibre y).dim t) with ht | ht
        · have hs : (p.fibre y).dim s = 1 := OneTrussStr.dim_eq_one_of_ne_zero fun h0 =>
            (p.fibre y).dim_ne_of_fAdj (Or.inl hst) (h0.trans ht.symm)
          obtain ⟨σ, -, hσ, -, -, -, -, -⟩ := OneTrussStr.exists_neighbours (hcl y) hs
          have H := partners_of_fCov T p hσ hst hs
          exact ⟨s.1, H.isSimplex_w, H.isFinalVec_w hT⟩
        · obtain ⟨-, σ', -, hσ', -, -, -, -⟩ := OneTrussStr.exists_neighbours (hcl y) ht
          have H := partners_of_fCov T p hst hσ' ht
          exact ⟨t.1, H.isSimplex_u, H.isFinalVec_u hT⟩
      rcases hf.2 x with h | h
      · have := h hab hax
        exact ⟨congrArg _ this, Or.inl this⟩
      · obtain ⟨h', -, hl⟩ := h hab hax
        have he : p'.proj (f s.1) = p'.proj (f t.1) :=
          (lab_snoc_eq_last_iff hT' h').1 (hl.trans hlab)
        exact ⟨he, Or.inr (fibLT_of_lexLT ((isSimplex_pair_iff _).1 h').2 he)⟩
    /- Hence fibres go to fibres, frame-monotonically. -/
    have hfle : ∀ ⦃y : E⦄ ⦃s t : {e : F // p.proj e = y}⦄, (p.fibre y).FLE s t →
        p'.proj (f s.1) = p'.proj (f t.1) ∧ (f s.1 = f t.1 ∨ p'.FibLT (f s.1) (f t.1)) := by
      intro y s t hst
      refine (p.fibre y).fLE_rel_induction (fun s t => p'.proj (f s.1) = p'.proj (f t.1) ∧
        (f s.1 = f t.1 ∨ p'.FibLT (f s.1) (f t.1))) (fun _ => ⟨rfl, Or.inl rfl⟩) ?_ (@hcov y) hst
      rintro a b c ⟨h1, h1'⟩ ⟨h2, h2'⟩
      refine ⟨h1.trans h2, ?_⟩
      rcases h1' with e | e <;> rcases h2' with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr (by rw [e]; exact e')
      · exact Or.inr (by rw [← e']; exact e)
      · exact Or.inr (p'.fibLT_trans e e')
    have hdesc : ∀ ⦃s t : F⦄, p.proj s = p.proj t → p'.proj (f s) = p'.proj (f t) := by
      intro s t e
      rcases (p.fibre (p.proj t)).fLT_or_fLE ⟨s, e⟩ ⟨t, rfl⟩ with h | h
      · exact (hfle ((p.fibre _).fLE_of_fLT h)).1
      · exact (hfle h).1.symm
    /- The base map. -/
    let a₀ : E → E' := fun y => p'.proj (f ((p.fibre y).nonempty.some).1)
    have ha : ∀ e, a₀ (p.proj e) = p'.proj (f e) := fun e =>
      hdesc ((p.fibre (p.proj e)).nonempty.some.2)
    have hsurj : ∀ y : E, ∃ e, p.proj e = y := fun y => ⟨_, ((p.fibre y).nonempty.some).2⟩
    have hamono : Monotone a₀ := by
      intro y y' hyy
      obtain ⟨e, rfl⟩ := hsurj y
      obtain ⟨e', rfl, hee⟩ := Bundle.exists_le_proj_eq hcl e hyy
      rw [ha, ha]
      exact p'.proj.monotone (hf.1.1 hee)
    have hacell : IsCellularMap a₀ := by
      refine ⟨hamono, fun y => subset_antisymm (image_subset_iff.2 fun z hz => hamono hz)
        fun z' hz' => ?_⟩
      obtain ⟨e, rfl⟩ := hsurj y
      rw [mem_Ici, ha] at hz'
      obtain ⟨e'', rfl, he''⟩ := Bundle.exists_le_proj_eq hcl' (f e) hz'
      obtain ⟨t, ht, rfl⟩ := (hf.1.2 e).symm.subset (show e'' ∈ Ici (f e) from he'')
      exact ⟨p.proj t, p.proj.monotone ht, ha t⟩
    /- Singular elements go to singular elements. -/
    have hsing : ∀ x, p.dim x = 0 → p'.dim (f x) = 0 := by
      have : Finite F := (snoc T p).finite_top
      intro x
      induction x using WellFoundedGT.induction with
      | _ x ih =>
      intro hx
      rcases exists_partners (snoc T p) hT x with h0 | ⟨u, w, k, H⟩
      · by_contra hne
        obtain ⟨c, -, -, -, hlt, -, -, -⟩ := OneTrussStr.exists_neighbours (hcl' _)
          (a := ⟨f x, rfl⟩) (OneTrussStr.dim_eq_one_of_ne_zero hne)
        obtain ⟨v, hv, hve⟩ := (hf.1.2 x).symm.subset (show c.1 ∈ Ici (f x) from hlt.le)
        rw [h0 v hv] at hve
        exact hlt.ne (Subtype.ext hve)
      have hk : k ≠ Fin.last n := by
        intro hk
        by_cases e : p.proj x = p.proj u
        · exact H.lt_u.ne' (Bundle.eq_of_le_of_proj_eq hcl hx H.lt_u.le e.symm)
        · have := H.glab_u
          rw [glab_snoc_ne T p _ e, hk] at this
          exact Fin.castSucc_ne_last _ this
      obtain ⟨hu, hul⟩ := H.isFinalVec_u hT
      rcases hf.2 x with h | h
      · rw [← h H.isSimplex_u hu]
        exact ih u H.lt_u (Bundle.dim_eq_zero_of_le hcl hx H.lt_u.le)
      · obtain ⟨h', hax', hl'⟩ := h H.isSimplex_u hu
        by_contra hne
        have h1 := OneTrussStr.dim_eq_one_of_ne_zero (X := p'.fibre (p'.proj (f x)))
          (a := ⟨f x, rfl⟩) hne
        obtain ⟨σ, σ', hσ, hσ', -, -, -, -⟩ := OneTrussStr.exists_neighbours (hcl' _) h1
        have H' := partners_of_fCov T' p' hσ hσ' h1
        have := hax'.2.2.2 H'.isSimplex_w le_rfl H'.lt_w.le
        rw [(H'.isFinalVec_w hT').2, hl', hul] at this
        exact hk (le_antisymm (Fin.le_last _) this)
    /- The bundle map. -/
    let c : Bundle.HomOver p p' ⟨a₀, hamono⟩ :=
      { toFun := ⟨f, hf.1.1⟩
        proj_toFun := fun e => (ha e).symm
        frame_mono := fun y s t hst => by
          rcases (hfle hst).2 with e | ⟨z, h1, h2, hlt⟩
          · have key : ∀ u v : {e : F' // p'.proj e = a₀ y}, u.1 = v.1 →
                (p'.fibre (a₀ y)).FLE u v := fun u v huv => by
              rw [Subtype.ext huv]
              exact (p'.fibre _).fLE_refl _
            exact key _ _ e
          · obtain rfl : z = a₀ y := h1.symm.trans ((ha s.1).symm.trans (congrArg a₀ s.2))
            exact (p'.fibre _).fLE_of_fLT hlt }
    have hcs : ∀ y, (c.fib y).IsSingular := fun y s hs =>
      (Bundle.dim_mk ((c.fib y).toFun s)).symm.trans (hsing s.1 ((Bundle.dim_mk s).trans hs))
    /- The base map is a final-vector map. -/
    have hfv : FrCellComplex.IsFinalVecMap (C := toFrCellComplex T hT.1)
        (D := toFrCellComplex T' hT'.1) a₀ := by
      refine ⟨hacell, fun z => ?_⟩
      rcases exists_partners T hT.1 z with h0 | ⟨u₀, w₀, k, H₀⟩
      · exact Or.inl fun b₁ b₂ _ hx => by rw [h0 b₁ hx.2.1, h0 b₂ hx.2.2.1]
      obtain ⟨x, rfl, hx⟩ := Bundle.exists_dim_eq_zero hcl z
      have H := H₀.snoc_sing hcl hx
      obtain ⟨hu, hul⟩ := H.isFinalVec_u hT
      obtain ⟨hw, hwl⟩ := H.isFinalVec_w hT
      have hul₀ := (H₀.isFinalVec_u hT.1).2
      have hwl₀ := (H₀.isFinalVec_w hT.1).2
      obtain ⟨hpu, -⟩ := Bundle.up_spec hcl hx H₀.lt_u.le
      obtain ⟨hpw, -⟩ := Bundle.up_spec hcl hx H₀.lt_w.le
      have hau : p'.proj (f (p.up x u₀)) = a₀ u₀ := (ha _).symm.trans (congrArg a₀ hpu)
      have haw : p'.proj (f (p.up x w₀)) = a₀ w₀ := (ha _).symm.trans (congrArg a₀ hpw)
      rcases hf.2 x with h | h
      · refine Or.inl fun b₁ b₂ hb hbx => ?_
        have eu : a₀ u₀ = a₀ (p.proj x) := by rw [← hau, ha, h H.isSimplex_u hu]
        have ew : a₀ (p.proj x) = a₀ w₀ := by rw [← haw, ha, h H.isSimplex_w hw]
        rcases H₀.eq_of_isFinalVec hT.1 hb hbx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact eu
        · exact ew
      have hfx := hsing x hx
      have U : ∃ h₃ : (toFrCellComplex T' hT'.1).K.IsSimplex ![a₀ u₀, a₀ (p.proj x)],
          (toFrCellComplex T' hT'.1).IsFinalVec (a₀ (p.proj x)) h₃ ∧
            (toFrCellComplex T' hT'.1).F.lab h₃ = k := by
        obtain ⟨h', hax', hl'⟩ := h H.isSimplex_u hu
        have hne : p'.proj (f (p.up x u₀)) ≠ p'.proj (f x) := fun e => by
          have := (lab_snoc_eq_last_iff hT' h').2 e
          rw [hl', hul] at this
          exact Fin.castSucc_ne_last _ this
        obtain ⟨h'', hax'', hl''⟩ := isFinalVec_proj hT' hfx h' hax' hne
        obtain ⟨h₃, hax₃, hl₃⟩ :=
          FrCellComplex.exists_isFinalVec_of_eq hax'' (ha x).symm hau (ha x).symm
        refine ⟨h₃, hax₃, hl₃.trans (Fin.castSucc_injective _ ?_)⟩
        rw [← hl'', hl', hul]
      have W : ∃ h₃ : (toFrCellComplex T' hT'.1).K.IsSimplex ![a₀ (p.proj x), a₀ w₀],
          (toFrCellComplex T' hT'.1).IsFinalVec (a₀ (p.proj x)) h₃ ∧
            (toFrCellComplex T' hT'.1).F.lab h₃ = k := by
        obtain ⟨h', hax', hl'⟩ := h H.isSimplex_w hw
        have hne : p'.proj (f x) ≠ p'.proj (f (p.up x w₀)) := fun e => by
          have := (lab_snoc_eq_last_iff hT' h').2 e
          rw [hl', hwl] at this
          exact Fin.castSucc_ne_last _ this
        obtain ⟨h'', hax'', hl''⟩ := isFinalVec_proj hT' hfx h' hax' hne
        obtain ⟨h₃, hax₃, hl₃⟩ :=
          FrCellComplex.exists_isFinalVec_of_eq hax'' (ha x).symm (ha x).symm haw
        refine ⟨h₃, hax₃, hl₃.trans (Fin.castSucc_injective _ ?_)⟩
        rw [← hl'', hl', hwl]
      obtain ⟨hU, hUa, hUl⟩ := U
      obtain ⟨hW, hWa, hWl⟩ := W
      refine Or.inr fun b₁ b₂ hb hbx => ?_
      rcases H₀.eq_of_isFinalVec hT.1 hb hbx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hU, hUa, hUl.trans hul₀.symm⟩
      · exact ⟨hW, hWa, hWl.trans hwl₀.symm⟩
    exact ⟨⟨a₀, hamono⟩, isSingMap_of_isFinalVecMap T T' hT.1 hT'.1 hfv, c, rfl, hcs⟩

end FCT.Truss.STower

/-! ### Fullness of the proframed complex translation functor and the equivalence on blocks -/

namespace FCT.Geometry

open CategoryTheory FCT.Truss

namespace ClTruss

/-- **The proframed complex translation functor is full** (DD Constr 3.31): every final-vector map of proframed complex translation
complexes is the gradient of a singular map of closed trusses. -/
instance (n : ℕ) : (gradCell.{u} n).Full where
  map_surjective {X Y} φ :=
    ⟨⟨⟨φ.1, φ.2.1.1⟩, STower.isSingMap_of_isFinalVecMap X.T Y.T X.closed Y.closed φ.2⟩, rfl⟩

/-- The proframed complex translation functor is fully faithful. -/
def fullyFaithfulGradCell (n : ℕ) : (gradCell.{u} n).FullyFaithful :=
  .ofFullyFaithful _

/-- The proframed complex translation functor to combinatorially flat complexes is full. -/
instance (n : ℕ) : (flGradCell.{u} n).Full :=
  Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)

/-- The proframed complex translation functor to combinatorially flat complexes is faithful. -/
instance (n : ℕ) : (flGradCell.{u} n).Faithful :=
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)

instance (n : ℕ) : (flGradCell.{u} n).EssSurj where
  mem_essImage C := by
    obtain ⟨X, ⟨e⟩⟩ := FrCellComplex.exists_iso_gradCell_of_isCombFlat C.obj C.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩

instance (n : ℕ) : (flGradCell.{u} n).IsEquivalence where

/-- **Combinatorially flat framed regular cell complexes are closed trusses** (DD Thm 3.2 for combinatorially flat complexes): the proframed
complex translation functor is an equivalence from closed `n`-trusses over a point with singular maps to
combinatorially flat `n`-framed regular cell complexes with final-vector maps. -/
def flEquivalence (n : ℕ) : ClTruss.{u} n ≌ FlFrCellComplex.{u} n :=
  (flGradCell n).asEquivalence

/-- **Closed truss blocks**: closed trusses over a point whose total poset has an initial element
(DD Def 2.225), a full subcategory. -/
abbrev Block (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : ClTruss.{u} n => ∃ x : X.F, ∀ y, x ≤ y

end ClTruss

/-- **Framed regular cells** (DD Notn 1.242), a full subcategory of framed regular cell
complexes with final-vector maps. -/
abbrev FrCell (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun C : FrCellComplex.{u} n => C.IsCell

namespace ClTruss

/-- **The proframed complex translation functor on blocks**, landing in framed regular cells. -/
def blockGradCell (n : ℕ) : Block.{u} n ⥤ FrCell.{u} n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ gradCell n) fun X => X.property

instance (n : ℕ) : (blockGradCell.{u} n).Full :=
  Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)

instance (n : ℕ) : (blockGradCell.{u} n).Faithful :=
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)

instance (n : ℕ) : (blockGradCell.{u} n).EssSurj where
  mem_essImage C := by
    obtain ⟨X, hX, ⟨e⟩⟩ := FrCellComplex.exists_iso_gradCell C.obj C.property
    exact ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

instance (n : ℕ) : (blockGradCell.{u} n).IsEquivalence where

/-- **Framed regular cells are truss blocks** (DD Thm 3.1): the proframed complex translation functor is an
equivalence from closed `n`-truss blocks over a point with singular maps to `n`-framed regular
cells with final-vector maps. -/
def blockEquivalence (n : ℕ) : Block.{u} n ≌ FrCell.{u} n :=
  (blockGradCell n).asEquivalence

end ClTruss

end FCT.Geometry
