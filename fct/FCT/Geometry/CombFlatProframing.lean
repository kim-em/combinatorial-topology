module

public import FCT.Geometry.LinearStep
public import FCT.Geometry.Proframing
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Gradients of combinatorially flat proframings are combinatorially flat

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.3 and §3.1.1.  The gradient
framing of a combinatorially flat proframing (our encoding of DD's flat proframings, Def 1.182: linear
fibre categories, endpoint-preserving transitions) is combinatorially flat in the sense of
`FCT.Geometry.FramedContraction`.  This is used for the gradient–integral equivalence (compare
DD Thm 1.190) and the proframed complex translation functor (Constr 3.33).  This file proves it.

* `EmbFrame.map`, `Framing.map`: relabelling a framing along an order embedding of frame labels.
* **`IsCombFlat.of_equiv`**: combinatorial flatness is invariant under isomorphisms of framed
  complexes.
* `Framing.IsExt F G p k`: `F` labels every vector inside a fibre of `p` by `k` and every other
  vector by the label in `G` of its image.
* **`IsLinearStep.exists_kContraction`**: for a linear step `p : K → L` and such a framing `F`, the
  fibre `1`-simplices can be contracted one at a time, each satisfying the link condition in the complex obtained so
  far (`IsLinearStep.linkCond`, `IsLinearStep.contract`), and the resulting framed `k`-contraction
  ends at a complex isomorphic to `L` with the framing `G`.
* `IsLinearStep.spacerUnique`, `IsLinearStep.liftExists`: spacer uniqueness from the total order of
  sections, the lifting condition from the extension of sections.
* **`IsLinearStep.isCombFlat`**: `F` is combinatorially flat when `G` is.
* `CTower.IsCombFlat`, **`CTower.isCombFlat_gradFraming`**: a tower of linear steps is a
  combinatorially flat proframing, and its gradient framing is combinatorially flat.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

/-! ### Relabelling framings -/

/-- An embedded frame **relabelled** along an order embedding of labels. -/
def EmbFrame.map {n N m : ℕ} (F : EmbFrame n m) (e : Fin n ↪o Fin N) : EmbFrame N m :=
  F.trans e.toEmbedding

lemma EmbFrame.label_map {n N m : ℕ} (F : EmbFrame n m) (e : Fin n ↪o Fin N) {a b : Fin (m + 1)}
    (h : a < b) : (F.map e).label h = e (F.label h) := by
  simp only [EmbFrame.label]
  exact (Finset.apply_inf'_eq_inf'_comp _ e fun x y => e.monotone.map_inf x y).symm

/-- A framing **relabelled** along an order embedding of labels. -/
def Framing.map {V : Type u} {K : OrdComplex V} {n N : ℕ} (F : Framing K n) (e : Fin n ↪o Fin N) :
    Framing K N where
  fr x hx := (F.fr x hx).map e
  restrict x hx f := EmbFrame.ext_label fun _ _ h => by
    rw [EmbFrame.label_restrict, EmbFrame.label_map, EmbFrame.label_map, F.restrict,
      EmbFrame.label_restrict]

lemma Framing.lab_map {V : Type u} {K : OrdComplex V} {n N : ℕ} (F : Framing K n)
    (e : Fin n ↪o Fin N) {a b : V} (h : K.IsSimplex ![a, b]) : (F.map e).lab h = e (F.lab h) :=
  rfl

/-! ### Isomorphism invariance of combinatorial flatness -/

section Equiv

variable {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {n : ℕ} (e : V ≃ W)
  (he : ∀ {m : ℕ} (x : Fin (m + 1) → V), K.IsSimplex x ↔ L.IsSimplex (e ∘ x))
include he

omit he in
lemma comp_pair (a b : V) : e ∘ ![a, b] = ![e a, e b] := by
  funext i
  fin_cases i <;> rfl

lemma isSimplex_pair_equiv {a b : V} : K.IsSimplex ![a, b] ↔ L.IsSimplex ![e a, e b] := by
  rw [he, comp_pair e]

lemma isFace_equiv {σ : Set V} : K.IsFace σ ↔ L.IsFace (e '' σ) := by
  constructor
  · rintro ⟨m, x, hx, rfl⟩
    exact ⟨m, e ∘ x, (he x).1 hx, range_comp e x⟩
  · rintro ⟨m, y, hy, hr⟩
    refine ⟨m, e.symm ∘ y, (he _).2 (by simpa [Function.comp_def] using hy), ?_⟩
    rw [range_comp, hr, Equiv.symm_image_image]

variable {F : Framing K n} {G : Framing L n}
  (hF : ∀ ⦃a b : V⦄ (hab : K.IsSimplex ![a, b]) (hab' : L.IsSimplex ![e a, e b]),
    F.lab hab = G.lab hab')
include hF

lemma fr_equiv {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) :
    F.fr x hx = G.fr (e ∘ x) ((he x).1 hx) :=
  EmbFrame.ext_label fun i j hij => by
    rw [F.label_eq_lab, G.label_eq_lab]
    exact hF _ _

lemma isMap_equiv : F.IsMap G e := by
  refine ⟨fun m x hx => ⟨m, e ∘ x, OrderHom.id, (he x).1 hx, Function.surjective_id, rfl⟩,
    fun m l x hx y hy s hs h => ?_⟩
  have hx' := (he x).1 hx
  obtain rfl := L.factor_dim_eq hx' hy (s := id) Function.surjective_id hs h
  obtain ⟨rfl, e'⟩ := L.factor_unique hx' hy (s := id) Function.surjective_id hs h
  have : s = OrderHom.id := OrderHom.ext _ _ e'.symm
  subst this
  rw [fr_equiv e he hF hx]
  exact IsFramedMap.id _

lemma isBelow_equiv {k : Fin n} (hk : G.IsBelow k) : F.IsBelow k := fun a b hab => by
  rw [hF hab ((isSimplex_pair_equiv e he).1 hab)]
  exact hk _

lemma hasTop_equiv {k : Fin n} (hk : G.HasTop k) : F.HasTop k := by
  refine ⟨isBelow_equiv e he hF hk.1, ?_⟩
  obtain ⟨a, b, hab, hl⟩ := hk.2
  have hab' : K.IsSimplex ![e.symm a, e.symm b] := (isSimplex_pair_equiv e he).2 (by simpa)
  refine ⟨_, _, hab', ?_⟩
  rw [hF hab' ((isSimplex_pair_equiv e he).1 hab'), ← hl]
  exact G.lab_congr _ (by simp) (by simp)

lemma isFramedContraction_equiv {U : Type u} {M : OrdComplex U} {q : W → U} {u w : W} {k : Fin n}
    (hc : IsFramedContraction G k M q u w) :
    IsFramedContraction F k M (q ∘ e) (e.symm u) (e.symm w) where
  edge := (isSimplex_pair_equiv e he).2 (by simpa using hc.edge)
  linkCond := by
    intro σ h₁ h₂ hf₁ hf₂
    have h₁' : u ∉ e '' σ := fun ⟨a, ha, h⟩ => h₁ (by rw [← h]; simpa using ha)
    have h₂' : w ∉ e '' σ := fun ⟨a, ha, h⟩ => h₂ (by rw [← h]; simpa using ha)
    rw [isFace_equiv e he, image_insert_eq, Equiv.apply_symm_apply] at hf₁ hf₂
    rw [isFace_equiv e he, image_insert_eq, image_insert_eq, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hc.linkCond _ h₁' h₂' hf₁ hf₂
  surjective := hc.surjective.comp e.surjective
  eq := by simpa using hc.eq
  rel := by
    intro a b h
    rcases hc.rel h with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (e.injective h')
    · exact Or.inr (Or.inl ⟨by rw [← h₁]; simp, by rw [← h₂]; simp⟩)
    · exact Or.inr (Or.inr ⟨by rw [← h₁]; simp, by rw [← h₂]; simp⟩)
  isSimplex_iff y := by
    rw [hc.isSimplex_iff y]
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, hxe⟩ => ⟨e.symm ∘ x, (he _).2 (by
      simpa [Function.comp_def] using hx), by rw [← hxe]; funext i; simp⟩,
      fun ⟨x, hx, hxe⟩ => ⟨e ∘ x, (he x).1 hx, hxe⟩⟩
  below := isBelow_equiv e he hF hc.below
  top := (hF _ _).trans ((G.lab_congr hc.edge (e.apply_symm_apply u).symm
    (e.apply_symm_apply w).symm).symm.trans hc.top)

lemma posSpacer_equiv {k : Fin n} {m : ℕ} {y : Fin (m + 1) → V} {z : Fin (m + 2) → V}
    (hz : IsPosSpacer F k y z) : IsPosSpacer G k (e ∘ y) (e ∘ z) := by
  obtain ⟨hz, hsub, i, j, hij, hi, hj, hl⟩ := hz
  refine ⟨(he z).1 hz, by rw [range_comp, range_comp]; exact image_mono hsub, i, j, hij, ?_, ?_, ?_⟩
  · rw [range_comp]; exact mem_image_of_mem e hi
  · rw [range_comp]; rintro ⟨a, ha, h⟩; exact hj (e.injective h ▸ ha)
  · rw [← fr_equiv e he hF hz]; exact hl

lemma negSpacer_equiv {k : Fin n} {m : ℕ} {y : Fin (m + 1) → V} {z : Fin (m + 2) → V}
    (hz : IsNegSpacer F k y z) : IsNegSpacer G k (e ∘ y) (e ∘ z) := by
  obtain ⟨hz, hsub, i, j, hij, hi, hj, hl⟩ := hz
  refine ⟨(he z).1 hz, by rw [range_comp, range_comp]; exact image_mono hsub, i, j, hij, ?_, ?_, ?_⟩
  · rw [range_comp]; rintro ⟨a, ha, h⟩; exact hi (e.injective h ▸ ha)
  · rw [range_comp]; exact mem_image_of_mem e hj
  · rw [← fr_equiv e he hF hz]; exact hl

lemma isKContraction_equiv {W₂ : Type u} {L₂ : OrdComplex W₂} {G₂ : Framing L₂ n} {q : W → W₂}
    {k : Fin n} (hk : IsKContraction k G G₂ q) (htop : G.HasTop k)
    (hlab : ∀ ⦃a b : W₂⦄ (h : L₂.IsSimplex ![a, b]), G₂.lab h < k) :
    IsKContraction k F G₂ (q ∘ e) := by
  cases hk with
  | refl =>
    obtain ⟨-, a, b, hab, hl⟩ := htop
    exact absurd hl (hlab hab).ne
  | cons hc hH hrest =>
    have := IsKContraction.cons (isFramedContraction_equiv e he hF hc) ((isMap_equiv e he hF).comp _ hH)
      hrest
    exact this

/-- **Framed combinatorial flatness is invariant under isomorphisms of framed complexes.** -/
theorem IsCombFlat.of_equiv (hG : IsCombFlat G) : IsCombFlat F := by
  cases hG with
  | point _ h h' =>
    have := h
    exact .point F e.subsingleton ⟨e.symm h'.some⟩
  | step _ G₂ q k htop hk hlab hcoll hfe hfu =>
    refine .step F G₂ (q ∘ e) k (hasTop_equiv e he hF htop) (isKContraction_equiv e he hF hk htop hlab)
      hlab hcoll ?_ ?_
    · intro m y hy a ha
      obtain ⟨x, hx, hxe, hax⟩ := hfe hy (e a) ha
      refine ⟨e.symm ∘ x, (he _).2 (by simpa [Function.comp_def] using hx), ?_, ?_⟩
      · rw [← hxe]; funext i; simp
      · obtain ⟨i, hi⟩ := hax
        exact ⟨i, by simp [hi]⟩
    · intro m y hy hno
      have hno' : ∀ ⦃a b : Fin (m + 1)⦄ (h : a < b),
          (G.fr (e ∘ y) ((he y).1 hy)).label h ≠ k := fun a b h => by
        rw [← fr_equiv e he hF hy]; exact hno h
      obtain ⟨hpos, hneg⟩ := hfu ((he y).1 hy) hno'
      refine ⟨fun z z' hz hz' => funext fun i => e.injective ?_,
        fun z z' hz hz' => funext fun i => e.injective ?_⟩
      · exact congrFun (hpos _ _ (posSpacer_equiv e he hF hz) (posSpacer_equiv e he hF hz')) i
      · exact congrFun (hneg _ _ (negSpacer_equiv e he hF hz) (negSpacer_equiv e he hF hz')) i

end Equiv

/-! ### Framed contractions of linear steps -/

/-- `F` **extends** `G` along `p` at the label `k`: vectors inside a fibre of `p` have label `k`,
other vectors the label of their image in `G`. -/
def Framing.IsExt {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {N : ℕ} (F : Framing K N)
    (G : Framing L N) (p : V → W) (k : Fin N) : Prop :=
  ∀ ⦃a b : V⦄ (hab : K.IsSimplex ![a, b]),
    (p a = p b → F.lab hab = k) ∧ ∀ hab' : L.IsSimplex ![p a, p b], F.lab hab = G.lab hab'

lemma IsFramedContraction.lab_framing {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {n : ℕ}
    {F : Framing K n} {k : Fin n} {q : V → W} {u w : V} (hc : IsFramedContraction F k L q u w)
    {a b : V} (hab : K.IsSimplex ![a, b]) (hab' : L.IsSimplex ![q a, q b]) :
    hc.framing.lab hab' = F.lab hab := by
  unfold Framing.lab
  change F.fr (hc.lift hab') _ 0 = F.fr _ hab 0
  rw [hc.fr_eq_of_lift hab' (hc.isSimplex_lift hab') hab (hc.comp_lift hab')
    (by funext i; fin_cases i <;> rfl)]

namespace IsLinearStep

variable {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} {p : V → W} {h : V → ℕ}
  (hL : IsLinearStep K L p h)
include hL

lemma surjective : Function.Surjective p := fun b => by
  obtain ⟨x, -, hx⟩ := hL.lift (L.vertex b)
  exact ⟨x 0, congrFun hx 0⟩

lemma isSimplex_pair_image {a b : V} (hab : K.IsSimplex ![a, b]) (hne : p a ≠ p b) :
    L.IsSimplex ![p a, p b] := by
  have : p ∘ ![a, b] = ![p a, p b] := by funext i; fin_cases i <;> rfl
  rw [← this]
  exact hL.isMap.isSimplex_comp hab (by rw [this]; exact injective_pair hne)

/-- Between two distinct vertices of one fibre there is a fibre `1`-simplex. -/
lemma exists_edge {a b : V} (e : p a = p b) (hne : a ≠ b) :
    ∃ u w, p u = p w ∧ h w = h u + 1 := by
  have key : ∀ {a b : V}, p a = p b → a ≠ b → SecLE p h {a} {b} →
      ∃ u w, p u = p w ∧ h w = h u + 1 := by
    intro a b e hne hle
    obtain ⟨u, hu, w, hw, hwu, -, -⟩ := hL.step ⟨K.isFace_singleton a, injOn_singleton _ _⟩
      ⟨K.isFace_singleton b, injOn_singleton _ _⟩ (by simp [e]) hle (by simpa using hne)
    rw [mem_singleton_iff] at hu
    subst hu
    exact ⟨_, w, hw.symm, hwu⟩
  rcases hL.total ⟨K.isFace_singleton a, injOn_singleton _ _⟩
    ⟨K.isFace_singleton b, injOn_singleton _ _⟩ (by simp [e]) with H | H
  · exact key e hne H
  · exact key e.symm (Ne.symm hne) H

variable {N : ℕ} {F : Framing K N} {G : Framing L N} {k : Fin N} (hF : F.IsExt G p k)
  (hG : ∀ ⦃a b : W⦄ (e : L.IsSimplex ![a, b]), G.lab e < k)
include hF hG

lemma lab_eq_iff {a b : V} (hab : K.IsSimplex ![a, b]) : F.lab hab = k ↔ p a = p b := by
  refine ⟨fun hl => ?_, (hF hab).1⟩
  by_contra hne
  have := hG (hL.isSimplex_pair_image hab hne)
  rw [← (hF hab).2, hl] at this
  exact lt_irrefl _ this

lemma isBelow : F.IsBelow k := fun a b hab => by
  by_cases e : p a = p b
  · exact ((hF hab).1 e).le
  · rw [(hF hab).2 (hL.isSimplex_pair_image hab e)]
    exact (hG _).le

omit hG in
/-- Without fibre `1`-simplices `p` is an isomorphism of framed complexes. -/
lemma iso_of_injective (hinj : Function.Injective p) :
    (∀ {m : ℕ} (x : Fin (m + 1) → V),
      K.IsSimplex x ↔ L.IsSimplex (Equiv.ofBijective p ⟨hinj, hL.surjective⟩ ∘ x)) ∧
    ∀ ⦃a b : V⦄ (hab : K.IsSimplex ![a, b])
      (hab' : L.IsSimplex ![Equiv.ofBijective p ⟨hinj, hL.surjective⟩ a,
        Equiv.ofBijective p ⟨hinj, hL.surjective⟩ b]), F.lab hab = G.lab hab' := by
  refine ⟨fun x => ⟨fun hx => hL.isMap.isSimplex_comp hx (hinj.comp (K.injective hx)),
    fun hy => ?_⟩, fun a b hab hab' => (hF hab).2 hab'⟩
  obtain ⟨x', hx', hxe⟩ := hL.lift hy
  have : x' = x := funext fun i => hinj (congrFun hxe i)
  exact this ▸ hx'

omit hL hF in
/-- **The framed `k`-contraction of a linear step.**  The fibre `1`-simplices are contracted one at a
time; the complex reached is isomorphic to `L`, with the framing `G`. -/
theorem exists_kContraction : ∀ (c : ℕ) {V : Type u} [Finite V] {K : OrdComplex V} {p : V → W}
    {h : V → ℕ}, Nat.card V ≤ c → IsLinearStep K L p h → ∀ {F : Framing K N}, F.IsExt G p k →
    ∃ (V' : Type u) (K' : OrdComplex V') (F' : Framing K' N) (q : V → V') (e : V' ≃ W),
      IsKContraction k F F' q ∧ (∀ a, e (q a) = p a) ∧
      (∀ {m : ℕ} (x : Fin (m + 1) → V'), K'.IsSimplex x ↔ L.IsSimplex (e ∘ x)) ∧
      ∀ ⦃a b : V'⦄ (hab : K'.IsSimplex ![a, b]) (hab' : L.IsSimplex ![e a, e b]),
        F'.lab hab = G.lab hab' := by
  intro c
  induction c with
  | zero =>
    intro V _ K p h hc hL F hF
    have hinj : Function.Injective p := by
      have : IsEmpty V := Finite.card_eq_zero_iff.1 (Nat.le_zero.1 hc)
      exact fun a => isEmptyElim a
    obtain ⟨hiso, hlab⟩ := hL.iso_of_injective hF hinj
    exact ⟨V, K, F, id, _, .refl F, fun _ => rfl, hiso, hlab⟩
  | succ c ih =>
    intro V _ K p h hc hL F hF
    by_cases hinj : Function.Injective p
    · obtain ⟨hiso, hlab⟩ := hL.iso_of_injective hF hinj
      exact ⟨V, K, F, id, _, .refl F, fun _ => rfl, hiso, hlab⟩
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, e, hne⟩ := hinj
    obtain ⟨u, w, hpuw, hw⟩ := hL.exists_edge e hne
    have he : K.IsSimplex ![u, w] := (hL.edge hpuw).2 hw
    obtain ⟨K', q, hc'⟩ := exists_isFramedContraction F (hL.isBelow hF hG) he ((hF he).1 hpuw)
      (hL.linkCond hpuw hw)
    obtain ⟨p', hp'⟩ := hc'.toIsContraction.exists_desc p hpuw
    obtain ⟨h', hh'⟩ := hc'.toIsContraction.exists_desc (lowerHt p h u) (by
      rw [lowerHt_of_eq rfl, lowerHt_of_eq hpuw.symm]
      simp [hw])
    have hL' := IsLinearStep.contract hh' hL hc'.toIsContraction hpuw hw hp'
    have hF' : hc'.framing.IsExt G p' k := by
      intro a' b' hab'
      obtain ⟨-, x, hx, hxe⟩ := (hc'.isSimplex_iff _).1 hab'
      have h0 : a' = q (x 0) := (congrFun hxe 0).symm
      have h1 : b' = q (x 1) := (congrFun hxe 1).symm
      subst h0 h1
      rw [OrdComplex.fin_two_eq x] at hx
      rw [hc'.lab_framing hx hab', hp', hp']
      exact hF hx
    have hcard : Nat.card {v : V // v ≠ w} < Nat.card V := Finite.card_subtype_lt (x := w) (by simp)
    obtain ⟨V'', K'', F'', r, e'', hk'', hpe, hiso, hlab⟩ := ih (by omega) hL' hF'
    exact ⟨V'', K'', F'', r ∘ q, e'', .cons hc' hc'.isMap_framing hk'',
      fun a => (hpe (q a)).trans (hp' a), hiso, hlab⟩

omit hL hF hG in
/-- A simplex with one vertex more than a face of it is that face with the extra vertex. -/
lemma range_eq_insert {m : ℕ} {y : Fin (m + 1) → V} (hy : K.IsSimplex y) {z : Fin (m + 2) → V}
    (hz : K.IsSimplex z) (hsub : range y ⊆ range z) {c : V} (hc : c ∈ range z)
    (hcy : c ∉ range y) : range z = insert c (range y) := by
  refine (eq_of_subset_of_ncard_le (insert_subset hc hsub) ?_ (toFinite _)).symm
  rw [ncard_insert_of_notMem hcy (toFinite _), ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    K.card_range hz, K.card_range hy]

omit hL hF hG in
/-- Exchanging one vertex of a section `Y` for another one in its fibre, inside a face containing
both, gives a section over the same face of `L`. -/
lemma isSec_swap {Y Z : Set V} (hY : InjOn p Y) (hZ : K.IsFace Z) {a b : V} (ha : a ∈ Y)
    (hb : b ∉ Y) (hpb : p b = p a) (hZY : Z = insert b Y) :
    IsSec K p (insert b (Y \ {a})) ∧ p '' insert b (Y \ {a}) = p '' Y := by
  refine ⟨⟨K.isFace_of_subset hZ (hZY ▸ insert_subset_insert sdiff_subset) (insert_nonempty _ _),
    (injOn_insert fun h' : b ∈ Y \ {a} => hb h'.1).2 ⟨hY.mono sdiff_subset, ?_⟩⟩, ?_⟩
  · rintro ⟨x, ⟨hx, hxa⟩, e⟩
    exact hxa (hY hx ha (e.trans hpb))
  · rw [image_insert_eq]
    refine Subset.antisymm (insert_subset ⟨a, ha, hpb.symm⟩ (image_mono sdiff_subset)) ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxa : x = a
    · exact Or.inl (by rw [hxa, hpb])
    · exact Or.inr ⟨x, ⟨hx, hxa⟩, rfl⟩

/-- **Spacer uniqueness** for a linear step: a section has at most one positive and at most one
negative spacer, since two of them would give two incomparable sections. -/
theorem spacerUnique : SpacerUnique F k := by
  intro m y hy hno
  have hinj : InjOn p (range y) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    by_contra hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hno hlt (by rw [F.label_eq_lab]; exact (hF _).1 e)
    · exact hno hlt (by rw [F.label_eq_lab]; exact (hF _).1 e.symm)
  have hsec : IsSec K p (range y) := ⟨K.isFace_range hy, hinj⟩
  have fib : ∀ {z : Fin (m + 2) → V} (hz : K.IsSimplex z) {i j : Fin (m + 2)} (hij : i < j),
      (F.fr z hz).label hij = k → p (z i) = p (z j) ∧ h (z j) = h (z i) + 1 := by
    intro z hz i j hij hl
    rw [F.label_eq_lab, hL.lab_eq_iff hF hG] at hl
    exact ⟨hl, (hL.edge hl).1 (K.isSimplex_pair hz hij)⟩
  -- two spacers in different fibres give incomparable sections
  have cross : ∀ {a b a' b' : V} {z z' : Fin (m + 2) → V}, K.IsSimplex z → K.IsSimplex z' →
      a ∈ range y → a' ∈ range y → b ∉ range y → b' ∉ range y → p b = p a → p b' = p a' →
      range z = insert b (range y) → range z' = insert b' (range y) → p a ≠ p a' →
      (h b ≤ h a ∧ h a' ≤ h b') ∨ (h a ≤ h b ∧ h b' ≤ h a') := by
    intro a b a' b' z z' hz hz' ha ha' hb hb' hpb hpb' hr hr' hpa
    have haa : a ≠ a' := fun e => hpa (e ▸ rfl)
    obtain ⟨s₁, i₁⟩ := isSec_swap hinj (K.isFace_range hz) ha hb hpb hr
    obtain ⟨s₂, i₂⟩ := isSec_swap hinj (K.isFace_range hz') ha' hb' hpb' hr'
    rcases hL.total s₁ s₂ (i₁.trans i₂.symm) with H | H
    · exact Or.inl ⟨H b (mem_insert _ _) a (Or.inr ⟨ha, fun e => haa (mem_singleton_iff.1 e)⟩) hpb,
        H a' (Or.inr ⟨ha', fun e => haa (mem_singleton_iff.1 e).symm⟩) b' (mem_insert _ _)
          hpb'.symm⟩
    · exact Or.inr ⟨H a (Or.inr ⟨ha, fun e => haa (mem_singleton_iff.1 e)⟩) b (mem_insert _ _)
          hpb.symm,
        H b' (mem_insert _ _) a' (Or.inr ⟨ha', fun e => haa (mem_singleton_iff.1 e).symm⟩) hpb'⟩
  refine ⟨?_, ?_⟩
  · rintro z z' ⟨hz, hsub, i, j, hij, hi, hj, hl⟩ ⟨hz', hsub', i', j', hij', hi', hj', hl'⟩
    obtain ⟨e, hh⟩ := fib hz hij hl
    obtain ⟨e', hh'⟩ := fib hz' hij' hl'
    have hr := range_eq_insert hy hz hsub (mem_range_self j) hj
    have hr' := range_eq_insert hy hz' hsub' (mem_range_self j') hj'
    by_cases hpa : p (z i) = p (z' i')
    · have ha := hinj hi hi' hpa
      have hb : z j = z' j' := hL.inj (by rw [← e, ← e', ha]) (by rw [hh, hh', ha])
      exact K.ordered hz hz' (by rw [hr, hr', hb])
    · rcases cross hz hz' hi hi' hj hj' e.symm e'.symm hr hr' hpa with H | H <;> omega
  · rintro z z' ⟨hz, hsub, i, j, hij, hi, hj, hl⟩ ⟨hz', hsub', i', j', hij', hi', hj', hl'⟩
    obtain ⟨e, hh⟩ := fib hz hij hl
    obtain ⟨e', hh'⟩ := fib hz' hij' hl'
    have hr := range_eq_insert hy hz hsub (mem_range_self i) hi
    have hr' := range_eq_insert hy hz' hsub' (mem_range_self i') hi'
    by_cases hpa : p (z j) = p (z' j')
    · have ha := hinj hj hj' hpa
      have hb : z i = z' i' := hL.inj (by rw [e, e', ha]) (by rw [ha] at hh; omega)
      exact K.ordered hz hz' (by rw [hr, hr', hb])
    · rcases cross hz hz' hj hj' hi hi' e e' hr hr' hpa with H | H <;> omega

omit hF hG in
/-- **The lifting condition** for a linear step: every simplex of `L` lifts through every vertex over it,
by extending that vertex to a section. -/
theorem liftExists {V' : Type u} {K' : OrdComplex V'} (q : V → V') (e : V' ≃ W)
    (hpe : ∀ a, e (q a) = p a)
    (hiso : ∀ {m : ℕ} (x : Fin (m + 1) → V'), K'.IsSimplex x ↔ L.IsSimplex (e ∘ x)) :
    LiftExists (K := K) (L := K') q := by
  intro m y hy a ha
  have hz := (hiso y).1 hy
  have hpa : p a ∈ range (e ∘ y) := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, by simp [hi, hpe]⟩
  obtain ⟨σ, hsub, hσ, himg⟩ := hL.ext ⟨K.isFace_singleton a, injOn_singleton _ _⟩
    (L.isFace_range hz) (by rw [image_singleton]; exact singleton_subset_iff.2 hpa)
  obtain ⟨l, x, hx, rfl⟩ := hσ.1
  have hinj : Function.Injective (p ∘ x) := fun i j h' =>
    K.injective hx (hσ.2 (mem_range_self i) (mem_range_self j) h')
  have hpx := hL.isMap.isSimplex_comp hx hinj
  obtain rfl := L.dim_eq hpx hz (by rw [range_comp, himg])
  have hxy := L.ordered hpx hz (by rw [range_comp, himg])
  refine ⟨x, hx, funext fun i => e.injective ?_, hsub (mem_singleton a)⟩
  rw [Function.comp_apply, hpe]
  exact congrFun hxy i

/-- **A linear step extending a combinatorially flat framing is combinatorially flat**: for a linear step `p` and
a framing `F` labelling the fibre vectors by `k` and every other vector by its image in a
combinatorially flat framing `G` with labels below `k`, the framing `F` is combinatorially flat (`FCT.Geometry.FramedContraction`). -/
theorem isCombFlat [Finite V] (hGc : FCT.Geometry.IsCombFlat G) :
    FCT.Geometry.IsCombFlat F := by
  by_cases hinj : Function.Injective p
  · obtain ⟨hiso, hlab⟩ := hL.iso_of_injective hF hinj
    exact IsCombFlat.of_equiv _ hiso hlab hGc
  obtain ⟨V', K', F', q, e, hk, hpe, hiso, hlab⟩ := exists_kContraction hG _ le_rfl hL hF
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨a, b, he, hne⟩ := hinj
  obtain ⟨u, w, hpuw, hw⟩ := hL.exists_edge he hne
  have huw : K.IsSimplex ![u, w] := (hL.edge hpuw).2 hw
  refine .step F F' q k ⟨hL.isBelow hF hG, u, w, huw, (hF huw).1 hpuw⟩ hk
    (fun a b h' => by rw [hlab h' ((isSimplex_pair_equiv e hiso).1 h')]; exact hG _)
    (IsCombFlat.of_equiv e hiso hlab hGc) (hL.liftExists q e hpe hiso) (hL.spacerUnique hF hG)

end IsLinearStep

/-! ### Combinatorially flat proframings -/

namespace CTower

/-- A **combinatorially flat proframing** (our encoding of DD's flat proframings, Def 1.182): every projection of the tower is a linear step
for some fibre heights. -/
def IsCombFlat : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → CTower n V K → Prop
  | _, _, _, nil _ _ => True
  | _, _, K, cons (L := L) p _ _ T => (∃ h, IsLinearStep K L p h) ∧ T.IsCombFlat

/-- A combinatorially flat proframing is a proframing. -/
theorem isProframing_of_isCombFlat : {n : ℕ} → {V : Type u} → {K : OrdComplex V} →
    (T : CTower n V K) → T.IsCombFlat → T.IsProframing
  | _, _, _, nil _ _, _ => trivial
  | _, _, _, cons _ _ _ T, hc => by
    obtain ⟨⟨_, hL⟩, hT⟩ := hc
    exact ⟨fun _ _ hx i j hi hj => hL.spine_unique hx i j hi hj, isProframing_of_isCombFlat T hT⟩

/-- A framing labelling every vector by the step collapsing it, relabelled along an order
embedding, is combinatorially flat for a combinatorially flat proframing. -/
theorem isCombFlat_of_lab : {n : ℕ} → {V : Type u} → {K : OrdComplex V} →
    (T : CTower n V K) → T.IsCombFlat → Finite V → Nonempty V → ∀ {N : ℕ} (e : Fin n ↪o Fin N)
    (F : Framing K N), (∀ ⦃a b : V⦄ (hab : K.IsSimplex ![a, b]),
      F.lab hab = e (T.glab (K.ne_of_isSimplex_pair hab))) → FCT.Geometry.IsCombFlat F
  | _, _, _, nil _ hs, _, _, hne, _, _, F, _ => .point F hs hne
  | n + 1, V, K, cons (W := W) (L := L) p hp hs T, hc, hfin, hne, N, e, F, hF => by
    obtain ⟨⟨h, hL⟩, hT⟩ := hc
    have : Finite W := Finite.of_surjective p hL.surjective
    have hneW : Nonempty W := hne.map p
    let G := (T.gradFraming (isProframing_of_isCombFlat T hT)).map
      (Fin.castSuccOrderEmb.trans e)
    have hGc := isCombFlat_of_lab T hT this hneW (Fin.castSuccOrderEmb.trans e) G
      (fun a b hab => by rw [Framing.lab_map, lab_gradFraming])
    refine hL.isCombFlat (k := e (Fin.last n)) ?_ ?_ hGc
    · intro a b hab
      refine ⟨fun hpe => by rw [hF hab, glab_cons_eq _ _ _ _ _ hpe], fun hab' => ?_⟩
      have hpne : p a ≠ p b := L.ne_of_isSimplex_pair hab'
      rw [hF hab, glab_cons_ne _ _ _ _ _ hpne, Framing.lab_map, lab_gradFraming]
      rfl
    · intro a b hab
      rw [Framing.lab_map]
      exact e.strictMono (Fin.castSucc_lt_last _)

/-- **The gradient framing of a combinatorially flat proframing is combinatorially flat** (compare DD
Def 1.168 and Thm 1.190). -/
theorem isCombFlat_gradFraming {n : ℕ} {V : Type u} {K : OrdComplex V} (T : CTower n V K)
    (hT : T.IsCombFlat) [Finite V] [Nonempty V] :
    FCT.Geometry.IsCombFlat (T.gradFraming (isProframing_of_isCombFlat T hT)) :=
  isCombFlat_of_lab T hT ‹_› ‹_› (RelEmbedding.refl _) _ fun _ _ hab =>
    lab_gradFraming T _ hab

end CTower

end FCT.Geometry
