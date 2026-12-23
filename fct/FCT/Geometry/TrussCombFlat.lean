module

public import FCT.Geometry.CombFlatProframing
public import FCT.Geometry.FramedCells
public import FCT.Geometry.BlockShelling

/-!
# The gradient framing of a closed truss is combinatorially flat

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §3.2.  The proframed complex translation functor
(Constr 3.33) sends a closed truss to its ordered nerve with the gradient framing; DD verifies that
the proframing is flat (Constr 3.33 (3), from Obs 2.124); here the
gradient framing is shown combinatorially flat in the sense of `FCT.Geometry.FramedContraction`.
This file proves it through the combinatorially flat-proframing route of `CombFlatProframing`: every
projection of the tower of ordered nerves of a fibrewise closed truss is a linear step, for the
frame heights in the fibres.

* `OneTrussStr.hght_injective`, `hght_lt_iff`, `hght_le_iff`, `fCov_iff_hght`: frame heights
  determine the frame order and its covering relation.
* `Bundle.ht`: the frame height of an element of the total poset in its fibre.
* Sections over a flag as chains: `Bundle.exists_flag`, `Bundle.exists_section_of_injOn`, and the
  successor of a section (`Bundle.carrier_succ`, `Bundle.isChain_insert_succ`).
* **`STower.isLinearStep_snoc`**: the top projection of a truss with closed fibres is a linear
  step of ordered nerves (fibre paths from the frame orders; the total order and the successor
  step from the scaffold order, DD Lemmas 2.115 and 2.121; extension of sections from the
  filling of chains; one fibre per face from the closedness of the fibres).
* **`STower.isCombFlat_gradFraming`**: the gradient framing of a fibrewise closed truss over
  a point is combinatorially flat.
-/

@[expose] public section

noncomputable section

namespace FCT.Truss

universe u u'

open Finset FCT.Geometry

/-! ### Frame heights -/

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] {X : OneTrussStr T}

lemma hght_injective : Function.Injective X.hght := fun _ _ h =>
  X.toFr.injective (X.pos.injective (Fin.ext h))

lemma hght_lt_iff {a b : T} : X.hght a < X.hght b ↔ X.FLT a b := by
  refine ⟨fun h => ?_, hght_lt_hght⟩
  have : X.pos (X.toFr a) < X.pos (X.toFr b) := Fin.lt_def.2 h
  exact X.pos.lt_iff_lt.1 this

lemma hght_le_iff {a b : T} : X.hght a ≤ X.hght b ↔ X.FLE a b := by
  refine ⟨fun h => ?_, hght_le_hght⟩
  have : X.pos (X.toFr a) ≤ X.pos (X.toFr b) := Fin.le_def.2 h
  exact X.pos.le_iff_le.1 this

lemma fCov_iff_hght {a b : T} : X.FCov a b ↔ X.hght b = X.hght a + 1 := by
  refine ⟨hght_succ, fun h => ⟨hght_lt_iff.1 (by omega), fun c hac hcb => ?_⟩⟩
  have h₁ := hght_lt_hght (X := X) hac
  have h₂ := hght_lt_hght (X := X) hcb
  omega

lemma ofOrderIso_fCov {T' : Type u'} [PartialOrder T'] (X : OneTrussStr T) (e : T' ≃o T)
    {a b : T'} : (X.ofOrderIso e).FCov a b ↔ X.FCov (e a) (e b) := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun c hac hcb => h (c := e.symm c) ?_ ?_⟩
    · show X.FLT (e a) (e (e.symm c))
      rw [e.apply_symm_apply]; exact hac
    · show X.FLT (e (e.symm c)) (e b)
      rw [e.apply_symm_apply]; exact hcb
  · rintro ⟨hab, h⟩
    exact ⟨hab, fun c hac hcb => h hac hcb⟩

end OneTrussStr

/-! ### Heights in the fibres of a bundle -/

namespace Bundle

variable {E F : Type u} [PartialOrder E] [PartialOrder F] (p : Bundle E F)

/-- The **frame height** of an element of the total poset, in its fibre. -/
def ht (a : F) : ℕ := (p.fibre (p.proj a)).hght ⟨a, rfl⟩

variable {p}

lemma ht_eq {a : F} {x : E} (h : p.proj a = x) : p.ht a = (p.fibre x).hght ⟨a, h⟩ := by
  subst h; rfl

lemma ht_lt_iff {a b : F} {x : E} (ha : p.proj a = x) (hb : p.proj b = x) :
    p.ht a < p.ht b ↔ (p.fibre x).FLT ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [ht_eq ha, ht_eq hb]; exact OneTrussStr.hght_lt_iff

lemma ht_le_iff {a b : F} {x : E} (ha : p.proj a = x) (hb : p.proj b = x) :
    p.ht a ≤ p.ht b ↔ (p.fibre x).FLE ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [ht_eq ha, ht_eq hb]; exact OneTrussStr.hght_le_iff

lemma ht_fCov_iff {a b : F} {x : E} (ha : p.proj a = x) (hb : p.proj b = x) :
    (p.fibre x).FCov ⟨a, ha⟩ ⟨b, hb⟩ ↔ p.ht b = p.ht a + 1 := by
  rw [ht_eq ha, ht_eq hb]; exact OneTrussStr.fCov_iff_hght

lemma eq_of_ht_eq {a b : F} (e : p.proj a = p.proj b) (h : p.ht a = p.ht b) : a = b := by
  have h' := (ht_eq e).symm.trans (h.trans (ht_eq rfl))
  exact congrArg Subtype.val (OneTrussStr.hght_injective h')

/-- **Bimonotonicity in heights**: two elements over `x ≤ y`, each below an element over the
other end, cannot cross. -/
lemma not_cross {a a' b b' : F} {x y : E} (hxy : x ≤ y) (ha : p.proj a = x) (ha' : p.proj a' = x)
    (hb : p.proj b = y) (hb' : p.proj b' = y) (h₁ : p.ht a < p.ht a') (h₂ : p.ht b < p.ht b')
    (r₁ : a ≤ b') (r₂ : a' ≤ b) : False :=
  (p.arrow hxy).bimono ((ht_lt_iff ha ha').1 h₁) ((ht_lt_iff hb hb').1 h₂) r₁ r₂

/-! ### Sections over a flag -/

section Flag

variable [DecidableEq F]

/-- A finite nonempty chain is the image of a flag. -/
lemma exists_flag [DecidableEq E] (τ : Finset E) (hne : τ.Nonempty)
    (hτ : IsChain (· ≤ ·) (τ : Set E)) : ∃ (l : ℕ) (G : Fin (l + 1) ↪o E), univ.image G = τ := by
  obtain ⟨l, hl⟩ : ∃ l, τ.card = l + 1 := ⟨τ.card - 1, by have := hne.card_pos; omega⟩
  refine ⟨l, OrderEmbedding.ofStrictMono (fun i => chainEnum τ (Fin.cast hl.symm i))
    ((chainEnum_strictMono hτ).comp (Fin.cast_strictMono _)), ?_⟩
  conv_rhs => rw [← image_chainEnum τ]
  ext z
  simp only [mem_image, mem_univ, true_and, OrderEmbedding.coe_ofStrictMono]
  exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hl a, by simpa using ha⟩⟩

variable {l : ℕ} {G : Fin (l + 1) ↪o E}

/-- A chain on which the projection is injective, over the image of a flag, is a section. -/
lemma exists_section_of_injOn [DecidableEq E] {σ : Finset F} (hσ : IsChain (· ≤ ·) (σ : Set F))
    (hinj : Set.InjOn p.proj σ) (hG : σ.image p.proj = univ.image G) :
    ∃ K : (p.overFlag G).Section, K.carrier = σ := by
  classical
  refine exists_section_carrier_eq (p := p) (G := G) hσ ?_ (fun y hy => ?_) (fun i => ?_)
  · rw [← card_image_of_injOn hinj, hG, card_image_of_injective _ G.injective, card_univ,
      Fintype.card_fin]
  · have := mem_image_of_mem p.proj hy
    rw [hG] at this
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact ⟨i, hi.symm⟩
  · have := mem_image_of_mem G (mem_univ i)
    rw [← hG] at this
    obtain ⟨y, hy, e⟩ := mem_image.1 this
    exact ⟨y, hy, e⟩

lemma secLE_carrier {K K' : (p.overFlag G).Section} (h : K.FLE K') :
    SecLE p.proj p.ht (K.carrier : Set F) K'.carrier := by
  intro a ha b hb e
  obtain ⟨i, rfl⟩ := Section.mem_carrier.1 ha
  obtain ⟨j, rfl⟩ := Section.mem_carrier.1 hb
  obtain rfl : i = j := G.injective (by
    rw [← Section.proj_snd_val K i, ← Section.proj_snd_val K' j, e])
  exact (ht_le_iff (Section.proj_snd_val K i) (Section.proj_snd_val K' i)).2 (h i)

lemma fLE_of_secLE {K K' : (p.overFlag G).Section}
    (h : SecLE p.proj p.ht (K.carrier : Set F) K'.carrier) : K.FLE K' := fun i =>
  (ht_le_iff (Section.proj_snd_val K i) (Section.proj_snd_val K' i)).1
    (h _ (Section.mem_carrier.2 ⟨i, rfl⟩) _ (Section.mem_carrier.2 ⟨i, rfl⟩)
      (by rw [Section.proj_snd_val, Section.proj_snd_val]))

variable {K K' : (p.overFlag G).Section} {i : Fin (l + 1)}

/-- The carrier of a section moved at one point. -/
lemma carrier_succ (hoff : ∀ j, j ≠ i → K'.val j = K.val j) :
    (K'.carrier : Set F) = insert (K'.val i).1.2 ((K.carrier : Set F) \ {(K.val i).1.2}) := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, mem_coe,
    Section.mem_carrier]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl rfl
    · refine Or.inr ⟨⟨j, by rw [hoff j hj]⟩, fun e => hj (K.snd_strictMono.injective ?_)⟩
      show (K.val j).1.2 = (K.val i).1.2
      rw [← hoff j hj]; exact e
  · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩)
    · exact ⟨i, rfl⟩
    · have hj : j ≠ i := fun h => hne (h ▸ rfl)
      exact ⟨j, by rw [hoff j hj]⟩

/-- A section and a successor span a chain. -/
lemma isChain_insert_succ (hoff : ∀ j, j ≠ i → K'.val j = K.val j)
    (hcov : ((p.overFlag G).fibre i).FCov (K.pt i) (K'.pt i)) :
    IsChain (· ≤ ·) (insert (K'.val i).1.2 (K.carrier : Set F)) := by
  refine (Section.isChain_carrier K).insert fun z hz _ => ?_
  obtain ⟨j, rfl⟩ := Section.mem_carrier.1 hz
  rcases lt_trichotomy j i with h | rfl | h
  · right; rw [← hoff j h.ne]; exact K'.snd_strictMono.monotone h.le
  · rcases ((p.overFlag G).fibre j).lt_or_gt_iff (K.pt j) (K'.pt j) |>.2 (Or.inl hcov) with h | h
    · right; exact (flag_lt_iff.1 (show K.val j < K'.val j from h)).le
    · left; exact (flag_lt_iff.1 (show K'.val j < K.val j from h)).le
  · left; rw [← hoff j h.ne']; exact K'.snd_strictMono.monotone h.le

omit [DecidableEq F] in
lemma ht_succ_of_fCov (hcov : ((p.overFlag G).fibre i).FCov (K.pt i) (K'.pt i)) :
    p.ht (K'.val i).1.2 = p.ht (K.val i).1.2 + 1 :=
  (ht_fCov_iff (Section.proj_snd_val K i) (Section.proj_snd_val K' i)).1
    ((OneTrussStr.ofOrderIso_fCov (p.fibre (G i)) (flagFibreIso p G i)).1 hcov)

end Flag

end Bundle

/-! ### The top projection of a closed truss is a linear step -/

namespace STower

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B]

omit [Finite B] [Subsingleton B] in
lemma lexLT_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F) {a b : F} :
    LexLT (snoc T p) a b ↔ (p.proj a ≠ p.proj b ∧ LexLT T (p.proj a) (p.proj b)) ∨ p.FibLT a b :=
  Iff.rfl

omit [Finite B] in
/-- A `1`-simplex inside a fibre goes one step up the frame order. -/
theorem isSimplex_pair_snoc_iff {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    {a b : F} (e : p.proj a = p.proj b) :
    (snoc T p).cplx.IsSimplex ![a, b] ↔ p.ht b = p.ht a + 1 := by
  rw [cplx_isSimplex, OrdComplex.range_pair]
  constructor
  · rintro ⟨hc, hlt⟩
    have hl := hlt (show (0 : Fin 2) < 1 by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl
    obtain ⟨x, ha, hb, hf⟩ := ((lexLT_snoc T p).1 hl).resolve_left fun h => h.1 e
    have hne : a ≠ b := by rintro rfl; exact (p.fibre x).fLT_irrefl _ hf
    have hcmp : a < b ∨ b < a := by
      rcases hc (Set.mem_insert a _) (Set.mem_insert_of_mem _ (Set.mem_singleton b)) hne with h | h
      · exact Or.inl (lt_of_le_of_ne h hne)
      · exact Or.inr (lt_of_le_of_ne h (Ne.symm hne))
    rcases ((p.fibre x).lt_or_gt_iff ⟨a, ha⟩ ⟨b, hb⟩).1 hcmp with h | h
    · exact (Bundle.ht_fCov_iff ha hb).1 h
    · exact ((p.fibre x).not_fLE_of_fLT hf
        ((p.fibre x).fLE_of_fLT ((p.fibre x).fLT_of_fCov h))).elim
  · intro h
    have hcov := (Bundle.ht_fCov_iff e rfl).2 h
    refine ⟨?_, fun i j hij => ?_⟩
    · have hcmp : a < b ∨ b < a := ((p.fibre _).lt_or_gt_iff ⟨a, e⟩ ⟨b, rfl⟩).2 (Or.inl hcov)
      rintro _ (rfl | rfl) _ (rfl | rfl) hne
      · exact absurd rfl hne
      · rcases hcmp with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le
      · rcases hcmp with h | h
        · exact Or.inr h.le
        · exact Or.inl h.le
      · exact absurd rfl hne
    · fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact (lexLT_snoc T p).2 (Or.inr ⟨_, e, rfl, (p.fibre _).fLT_of_fCov hcov⟩)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)

theorem isLinearStep_snoc {n : ℕ} {E F : PartOrd.{u}} (T : STower B n E) (p : Bundle E F)
    (hcl : ∀ x, (p.fibre x).IsClosed) : IsLinearStep (snoc T p).cplx T.cplx p.proj p.ht where
  isMap := isMap_cplx_snoc T p
  lift _ _ hy := exists_lift_cplx T p hy
  inj _ _ e h := Bundle.eq_of_ht_eq e h
  edge _ _ e := isSimplex_pair_snoc_iff T p e
  two := by
    classical
    intro σ hσ a b c d ha hb hc hd hab hcd e₁ e₂
    by_contra hac
    have hch := ((isFace_cplx_iff _ σ).1 hσ).2
    have hpad : p.proj a ≠ p.proj d := fun h => hac (h.trans e₂.symm)
    have hpbc : p.proj b ≠ p.proj c := fun h => hac (e₁.trans h)
    have hpbd : p.proj b ≠ p.proj d := fun h => hac (e₁.trans (h.trans e₂.symm))
    have hne : ∀ {y z : F}, p.proj y ≠ p.proj z → y ≠ z := fun h e => h (congrArg _ e)
    let M : Finset F := {a, b, c, d}
    have hM : IsChain (· ≤ ·) (M : Set F) := hch.mono (by
      intro z hz
      simp only [M, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    have h₁ := p.card_le_of_isChain hcl hM
    have hcard : M.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd]
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne hpbc, hne hpbd⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hne hac, hne hpad⟩
    have himg : M.image p.proj ⊆ {p.proj a, p.proj c} := by
      intro z hz
      simp only [M, image_insert, image_singleton, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl e₁.symm
      · exact Or.inr rfl
      · exact Or.inr e₂.symm
    have h₂ := card_le_card himg
    have h₃ := card_le_two (a := p.proj a) (b := p.proj c)
    omega
  total := by
    intro σ σ' hσ hσ' himg
    by_contra hcon
    simp only [SecLE, not_or, not_forall, not_le, exists_prop] at hcon
    obtain ⟨⟨a, ha, b, hb, eab, hba⟩, ⟨c, hc, d, hd, ecd, hdc⟩⟩ := hcon
    by_cases had : p.proj a = p.proj d
    · obtain rfl := hσ.2 ha hd had
      obtain rfl := hσ'.2 hb hc (eab.symm.trans (had.trans ecd.symm))
      omega
    have hσc := ((isFace_cplx_iff _ σ).1 hσ.1).2
    have hσ'c := ((isFace_cplx_iff _ σ').1 hσ'.1).2
    have hbc : b ≠ c := fun h => had (eab.trans ((congrArg _ h).trans ecd))
    have hadn : a ≠ d := fun h => had (congrArg _ h)
    rcases hσc ha hd hadn with h | h
    · have hpad := p.proj.monotone h
      have hbc' : b ≤ c := (hσ'c hb hc hbc).resolve_right fun h' => had (le_antisymm hpad (by
        have := p.proj.monotone h'; rwa [ecd, ← eab] at this))
      exact Bundle.not_cross hpad eab.symm rfl rfl ecd hba hdc hbc' h
    · have hpda := p.proj.monotone h
      have hcb : c ≤ b := (hσ'c hb hc hbc).resolve_left fun h' => had (le_antisymm (by
        have := p.proj.monotone h'; rwa [ecd, ← eab] at this) hpda)
      exact Bundle.not_cross hpda rfl ecd eab.symm rfl hdc hba h hcb
  step := by
    classical
    intro σ σ' hσ hσ' himg hle hne
    obtain ⟨s, hss⟩ : ∃ s : Finset F, (s : Set F) = σ := ⟨hσ.1.finite.toFinset, by simp⟩
    obtain ⟨s', hss'⟩ : ∃ s : Finset F, (s : Set F) = σ' := ⟨hσ'.1.finite.toFinset, by simp⟩
    have hσc := ((isFace_cplx_iff _ σ).1 hσ.1).2
    have hσ'c := ((isFace_cplx_iff _ σ').1 hσ'.1).2
    have himg' : s'.image p.proj = s.image p.proj := by
      apply coe_injective; rw [coe_image, coe_image, hss, hss', himg]
    have hτc : IsChain (· ≤ ·) ((s.image p.proj : Finset E) : Set E) := by
      rw [coe_image, hss]; exact IsChain.image_of_map_rel _ _ p.proj (fun _ _ h => p.proj.monotone h) hσc
    have hsne : s.Nonempty := coe_nonempty.1 (hss ▸ hσ.1.nonempty)
    obtain ⟨l, G, hG⟩ := Bundle.exists_flag _ (image_nonempty.2 hsne) hτc
    obtain ⟨K, hK⟩ := Bundle.exists_section_of_injOn (p := p) (by rwa [hss])
      (by rw [hss]; exact hσ.2) hG.symm
    obtain ⟨K', hK'⟩ := Bundle.exists_section_of_injOn (p := p) (by rwa [hss'])
      (by rw [hss']; exact hσ'.2) (himg'.trans hG.symm)
    have hKs : (K.carrier : Set F) = σ := by rw [hK, hss]
    have hK's : (K'.carrier : Set F) = σ' := by rw [hK', hss']
    have hKK' : K.FLE K' := Bundle.fLE_of_secLE (by rw [hKs, hK's]; exact hle)
    have hKne : K ≠ K' := fun e => hne (by rw [← hKs, ← hK's, e])
    have hlt := Bundle.Section.norm_lt_norm_of_fLE hKK' hKne
    have htop : K ≠ (p.overFlag G).topSection := fun e => by
      have := Bundle.Section.norm_le_topSection K'
      rw [← e] at this; omega
    obtain ⟨K'', hs⟩ := K.exists_isSucc htop
    have hK''K' : K''.FLE K' := Bundle.Section.norm_le_norm_iff.1 (by rw [hs.norm_eq]; omega)
    obtain ⟨i, hoff, hcov⟩ := hs
    refine ⟨(K.val i).1.2, by rw [← hKs]; exact Bundle.Section.mem_carrier.2 ⟨i, rfl⟩,
      (K''.val i).1.2, ?_, Bundle.ht_succ_of_fCov hcov, ?_, ?_⟩
    · rw [Bundle.Section.proj_snd_val, Bundle.Section.proj_snd_val]
    · rw [isFace_cplx_iff, ← hKs]
      exact ⟨Set.insert_nonempty _ _, Bundle.isChain_insert_succ hoff hcov⟩
    · rw [← hKs, ← Bundle.carrier_succ hoff, ← hK's]
      exact Bundle.secLE_carrier hK''K'
  ext := by
    classical
    intro σ τ hσ hτ hsub
    have hτf := hτ.finite
    have hτc := ((isFace_cplx_iff T τ).1 hτ).2
    suffices H : ∀ k (σ : Set F), IsSec (snoc T p).cplx p.proj σ → p.proj '' σ ⊆ τ →
        (τ \ p.proj '' σ).ncard = k →
        ∃ σ', σ ⊆ σ' ∧ IsSec (snoc T p).cplx p.proj σ' ∧ p.proj '' σ' = τ from
      H _ σ hσ hsub rfl
    intro k
    induction k with
    | zero =>
      intro σ hσ hsub hk
      refine ⟨σ, subset_rfl, hσ, subset_antisymm hsub ?_⟩
      exact Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero (hτf.sdiff)).1 hk)
    | succ k ih =>
      intro σ hσ hsub hk
      obtain ⟨b, hbτ, hbσ⟩ := Set.nonempty_of_ncard_ne_zero (s := τ \ p.proj '' σ) (by omega)
      have hσf := hσ.1.finite
      have hσc := ((isFace_cplx_iff _ σ).1 hσ.1).2
      obtain ⟨y, hy, hch⟩ := p.exists_isChain_insert (N := hσf.toFinset) (by simpa using hσc)
        (b := b) (fun z hz e => hbσ ⟨z, by simpa using hz, e⟩)
        (fun z hz => hτc.total (hsub ⟨z, by simpa using hz, rfl⟩) hbτ)
      have hyσ : y ∉ σ := fun h => hbσ ⟨y, h, hy⟩
      have hch' : IsChain (· ≤ ·) (insert y σ) := by simpa using hch
      have hdiff : τ \ p.proj '' insert y σ = (τ \ p.proj '' σ) \ {b} := by
        rw [Set.image_insert_eq, hy]
        ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        tauto
      obtain ⟨σ', h₁, h₂⟩ := ih (insert y σ)
        ⟨(isFace_cplx_iff _ _).2 ⟨Set.insert_nonempty _ _, hch'⟩,
          (Set.injOn_insert hyσ).2 ⟨hσ.2, fun h => hbσ (hy ▸ h)⟩⟩
        (by rw [Set.image_insert_eq, hy]; exact Set.insert_subset hbτ hsub)
        (by rw [hdiff, Set.ncard_sdiff_singleton_of_mem (show b ∈ τ \ p.proj '' σ from ⟨hbτ, hbσ⟩)]; omega)
      exact ⟨σ', (Set.subset_insert _ _).trans h₁, h₂⟩

/-- **The tower of ordered nerves of a fibrewise closed truss is a combinatorially flat proframing.** -/
theorem isCombFlat_toCTower : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) →
    T.IsFibClosed → (toCTower T).IsCombFlat
  | _, _, .base, _ => trivial
  | _, _, .snoc T p, hT => ⟨⟨_, isLinearStep_snoc T p hT.2⟩, isCombFlat_toCTower T hT.1⟩

/-- **The gradient framing of a fibrewise closed truss over a point is combinatorially flat**
(compare DD Constr 3.33 (3)). -/
theorem isCombFlat_gradFraming {n : ℕ} {F : PartOrd.{u}} (T : STower B n F)
    (hT : T.IsFibClosed) [Nonempty F] : FCT.Geometry.IsCombFlat (T.gradFraming hT) := by
  have := T.finite_top
  exact (toCTower T).isCombFlat_gradFraming (isCombFlat_toCTower T hT)

end STower

end FCT.Truss
