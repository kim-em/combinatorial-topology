module

public import FCT.Mesh.Pullback
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Fibrewise compactification of 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), Constr 4.1.58 (fibrewise
compactification) and Obs 4.1.60 (pullbacks commute with compactification);
`docs/ReferenceResults.md` row DD14.

The fibrewise compactification `MeshFamily.compact` closes every open end of every fibre by adding
the realization bound as a new outermost cut.  Its total space is the closure of the total space
of the family (`total_compact`), so it is the closure of the realization, with the new end sheets
as extra strata.

**`MeshFamily.IsBundle.compact`**: the compactification of a 1-mesh bundle *with singular limits*
is a closed 1-mesh bundle with singular limits.  Lifts exist because singular limits pass to the
compactification.  For uniqueness, the new lowest and highest sheets are graphs of the continuous
bounds, so their formal entrance paths stay on those graphs (`entr_eq_of_isClosed`).  Every other
singular sheet comes from a sheet of the original family, and the formal entrance paths from it
correspond to formal entrance paths of the original family (`compact_entr_old`), where lifts are
unique.  **`pullback_compact`** is Obs 4.1.60, which holds by definition.

## The singular-limits hypothesis is needed

`Tests.circ` is a 1-mesh bundle over the circle, stratified by a point and the complementary arc.
Its fibres are the open interval `(-1, 1)` with one cut, at the angle coordinate in `[0, 1)`.
Leaving the point in one direction, the cut tends to `0`, the cut over the point.  Leaving it in
the other direction, the cut tends to the open upper end `1`.  The family is a 1-mesh bundle
(`Tests.isBundle_circ`), because the open end is not in the total space, so the cut over the arc
has exactly one lift over the point.  But
* its compactification is not a 1-mesh bundle (`Tests.not_isBundle_compact_circ`), because the
  new upper end gives the cut over the arc a second lift;
* its pullback along a path that approaches the point from the bad side is not a 1-mesh bundle
  (`Tests.not_isBundle_pullback_circ`), because there the cut over the arc has no lift;
* hence it has no singular limits (`Tests.not_hasSingularLimits_circ`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S}

namespace MeshFamily

variable (F : MeshFamily σ)

/-! ### Sheets and their closures -/

/-- A singular sheet is the graph of its cut over its base stratum. -/
lemma image_sheet {a : S} {j : ℕ} (hj : j < F.ncut a) :
    ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(a, 2 * j + 1)}) =
      (fun x ↦ (x, F.cut a j x)) '' (σ ⁻¹' {a}) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨h1, -, h2⟩ := F.tot_eq_sing_iff.1 hq
    rw [← e]
    exact ⟨q.1.1, h1, Prod.ext rfl h2.symm⟩
  · rintro ⟨x', hx', e⟩
    have hx'' : σ x' = a := hx'
    exact ⟨⟨(x', F.cut a j x'), hx'' ▸ F.cut_mem x' (hx'' ▸ hj)⟩,
      F.tot_eq_sing_iff.2 ⟨hx'', hj, rfl⟩, e⟩

variable {F}

/-- With singular limits, a point of the closure of a cut sheet is a cut of its fibre. -/
lemma HasSingularLimits.eq_cut_of_mem_closure (hL : F.HasSingularLimits) {a : S} {j : ℕ}
    (hj : j < F.ncut a) {b : B} {y : ℝ}
    (h : (b, y) ∈ closure ((fun x ↦ (x, F.cut a j x)) '' (σ ⁻¹' {a}))) :
    ∃ j' < F.ncut (σ b), y = F.cut (σ b) j' b := by
  set A := (fun x ↦ (x, F.cut a j x)) '' (σ ⁻¹' {a})
  have hb : b ∈ closure (σ ⁻¹' {a}) := by
    have := map_mem_closure continuous_fst h (t := σ ⁻¹' {a}) (by
      rintro _ ⟨x, hx, rfl⟩; exact hx)
    simpa using this
  obtain ⟨j', hj', hlim⟩ := hL a j hj b hb
  refine ⟨j', hj', ?_⟩
  have : NeBot (𝓝[A] (b, y)) := mem_closure_iff_nhdsWithin_neBot.1 h
  have hA : ∀ᶠ q in 𝓝[A] (b, y), q ∈ A := self_mem_nhdsWithin
  have h1 : Tendsto Prod.snd (𝓝[A] (b, y)) (𝓝 y) :=
    ((continuous_snd.tendsto (b, y))).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto Prod.fst (𝓝[A] (b, y)) (𝓝[σ ⁻¹' {a}] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (b, y)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hA] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact hx
  have h3 : Tendsto Prod.snd (𝓝[A] (b, y)) (𝓝 (F.cut (σ b) j' b)) := by
    refine (hlim.comp h2).congr' ?_
    filter_upwards [hA] with q hq
    obtain ⟨x, hx, rfl⟩ := hq
    rfl
  exact tendsto_nhds_unique h1 h3

/-- If a closed subset of the total space is exactly the union of the sheets `(a, h a)`, then
formal entrance paths from these sheets stay among them. -/
lemma entr_eq_of_isClosed {K : Set F.total} (hK : IsClosed K) {h : S → ℕ}
    (H1 : ∀ q : F.total, F.tot q = (σ q.1.1, h (σ q.1.1)) → q ∈ K)
    (H2 : ∀ q ∈ K, F.tot q = (σ q.1.1, h (σ q.1.1)))
    {a : S} {w : S × ℕ} (hw : Entr F.tot (a, h a) w) : w = (w.1, h w.1) := by
  induction hw with
  | refl => rfl
  | @tail v w' _ hvw ih =>
    obtain ⟨q, hq, rfl⟩ := hvw
    rw [ih] at hq
    refine H2 q (closure_minimal (fun q' hq' ↦ H1 q' ?_) hK hq)
    have hq'' : F.tot q' = (v.1, h v.1) := hq'
    have e : σ q'.1.1 = v.1 := congrArg Prod.fst hq''
    rw [e]; exact hq''

end MeshFamily

/-! ### The compactification -/

namespace MeshFamily

variable (F : MeshFamily σ)

open Classical in
/-- The number of cuts added at the lower end: `1` if the lower end is open. -/
def loNew (s : S) : ℕ := if F.loClosed s then 0 else 1

open Classical in
/-- The number of cuts added at the upper end: `1` if the upper end is open. -/
def hiNew (s : S) : ℕ := if F.hiClosed s then 0 else 1

lemma loNew_le (s : S) : F.loNew s ≤ 1 := by unfold loNew; split_ifs <;> simp

lemma hiNew_le (s : S) : F.hiNew s ≤ 1 := by unfold hiNew; split_ifs <;> simp

/-- Below an open lower end every cut is strictly above the bound. -/
lemma lo_lt_cut_of_loNew {b : B} (h : F.loNew (σ b) = 1) {i : ℕ} (hi : i < F.ncut (σ b)) :
    F.lo b < F.cut (σ b) i b := by
  have hc : ¬ F.loClosed (σ b) := by unfold loNew at h; split_ifs at h with h'; exact h'
  rcases (F.cut_mem b hi).1 with h' | ⟨h', -⟩
  exacts [h', absurd h' hc]

lemma cut_lt_hi_of_hiNew {b : B} (h : F.hiNew (σ b) = 1) {i : ℕ} (hi : i < F.ncut (σ b)) :
    F.cut (σ b) i b < F.hi b := by
  have hc : ¬ F.hiClosed (σ b) := by unfold hiNew at h; split_ifs at h with h'; exact h'
  rcases (F.cut_mem b hi).2 with h' | ⟨h', -⟩
  exacts [h', absurd h' hc]

lemma lo_lt_hi_of_new {b : B} (h : F.loNew (σ b) = 1 ∨ F.hiNew (σ b) = 1) : F.lo b < F.hi b := by
  refine (F.lo_le_hi b).lt_of_ne fun he ↦ ?_
  obtain ⟨h₁, h₂⟩ := F.closed_of_eq b he
  rcases h with h | h
  · unfold loNew at h; simp [h₁] at h
  · unfold hiNew at h; simp [h₂] at h

lemma loNew_eq_zero {s : S} (h : F.loNew s = 0) : F.loClosed s := by
  unfold loNew at h; split_ifs at h with h'; exact h'

lemma hiNew_eq_zero {s : S} (h : F.hiNew s = 0) : F.hiClosed s := by
  unfold hiNew at h; split_ifs at h with h'; exact h'

/-- **The fibrewise compactification** (DD Constr 4.1.58): every open end of every fibre is
closed by adding its realization bound as a new outermost cut. -/
def compact : MeshFamily σ where
  lo := F.lo
  hi := F.hi
  loClosed _ := True
  hiClosed _ := True
  ncut s := F.loNew s + F.ncut s + F.hiNew s
  cut s k b :=
    if k < F.loNew s then F.lo b
    else if k < F.loNew s + F.ncut s then F.cut s (k - F.loNew s) b else F.hi b
  lo_le_hi := F.lo_le_hi
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt b i j hij hj := by
    have ha := F.loNew_le (σ b)
    have he := F.hiNew_le (σ b)
    by_cases hi₁ : i < F.loNew (σ b)
    · have ha1 : F.loNew (σ b) = 1 := by omega
      have hj₁ : ¬ j < F.loNew (σ b) := by omega
      simp only [hi₁, hj₁, ite_true, ite_false]
      split_ifs with hj₂
      · exact F.lo_lt_cut_of_loNew ha1 (by omega)
      · exact F.lo_lt_hi_of_new (Or.inl ha1)
    · have hj₁ : ¬ j < F.loNew (σ b) := by omega
      simp only [hi₁, hj₁, ite_false]
      by_cases hi₂ : i < F.loNew (σ b) + F.ncut (σ b)
      · simp only [hi₂, ite_true]
        split_ifs with hj₂
        · exact F.cut_lt b (by omega) (by omega)
        · exact F.cut_lt_hi_of_hiNew (by omega) (by omega)
      · omega
  cut_mem b k hk := by
    have hm : F.lo b ≤ (if k < F.loNew (σ b) then F.lo b else
        if k < F.loNew (σ b) + F.ncut (σ b) then F.cut (σ b) (k - F.loNew (σ b)) b
        else F.hi b) ∧
        (if k < F.loNew (σ b) then F.lo b else
        if k < F.loNew (σ b) + F.ncut (σ b) then F.cut (σ b) (k - F.loNew (σ b)) b
        else F.hi b) ≤ F.hi b := by
      split_ifs with h₁ h₂
      · exact ⟨le_rfl, F.lo_le_hi b⟩
      · have hc := F.cut_mem b (i := k - F.loNew (σ b)) (by omega)
        exact ⟨F.lo_le_of_mem hc, F.le_hi_of_mem hc⟩
      · exact ⟨F.lo_le_hi b, le_rfl⟩
    exact ⟨hm.1.lt_or_eq.imp_right fun h ↦ ⟨trivial, h.symm⟩,
      hm.2.lt_or_eq.imp_right fun h ↦ ⟨trivial, h⟩⟩
  lo_cut b _ := by
    by_cases ha : F.loNew (σ b) = 0
    · obtain ⟨hpos, hcut⟩ := F.lo_cut b (F.loNew_eq_zero ha)
      refine ⟨by omega, ?_⟩
      simp only [ha, Nat.lt_irrefl, ite_false, zero_add, hpos, ite_true, Nat.sub_zero, hcut]
    · have : 0 < F.loNew (σ b) := Nat.pos_of_ne_zero ha
      exact ⟨by omega, by simp [this]⟩
  hi_cut b _ := by
    by_cases he : F.hiNew (σ b) = 0
    · obtain ⟨hpos, hcut⟩ := F.hi_cut b (F.hiNew_eq_zero he)
      refine ⟨by omega, ?_⟩
      have h₁ : ¬ F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) - 1 < F.loNew (σ b) := by omega
      have h₂ : F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) - 1 <
          F.loNew (σ b) + F.ncut (σ b) := by omega
      have h₃ : F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) - 1 - F.loNew (σ b) =
          F.ncut (σ b) - 1 := by omega
      simp only [h₁, h₂, h₃, ite_true, ite_false, hcut]
    · have he1 : F.hiNew (σ b) = 1 := by have := F.hiNew_le (σ b); omega
      refine ⟨by omega, ?_⟩
      have h₁ : ¬ F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) - 1 < F.loNew (σ b) := by omega
      have h₂ : ¬ F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) - 1 <
          F.loNew (σ b) + F.ncut (σ b) := by omega
      simp only [h₁, h₂, ite_false]
  continuousOn_lo := F.continuousOn_lo
  continuousOn_hi := F.continuousOn_hi
  continuousOn_cut s k _ := by
    split_ifs with h₁ h₂
    · exact F.continuousOn_lo s
    · exact F.continuousOn_cut s _ (by omega)
    · exact F.continuousOn_hi s

lemma compact_cut_old {s : S} {j : ℕ} (hj : j < F.ncut s) :
    F.compact.cut s (F.loNew s + j) = F.cut s j := by
  funext b
  simp only [compact, show ¬ F.loNew s + j < F.loNew s by omega,
    show F.loNew s + j < F.loNew s + F.ncut s by omega, ite_true, ite_false,
    Nat.add_sub_cancel_left]

lemma compact_ncut (s : S) : F.compact.ncut s = F.loNew s + F.ncut s + F.hiNew s := rfl

/-- The compactified fibres are closed. -/
lemma compact_closed (b : B) : F.compact.loClosed (σ b) ∧ F.compact.hiClosed (σ b) :=
  ⟨trivial, trivial⟩

lemma mem_total_compact {p : B × ℝ} :
    p ∈ F.compact.total ↔ F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1 := by
  change ((F.lo p.1 < p.2 ∨ (True ∧ p.2 = F.lo p.1)) ∧ (p.2 < F.hi p.1 ∨ (True ∧ p.2 = F.hi p.1)))
    ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.elim le_of_lt fun h ↦ h.2.ge, h₂.elim le_of_lt fun h ↦ h.2.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.lt_or_eq.imp_right fun h ↦ ⟨trivial, h.symm⟩,
      h₂.lt_or_eq.imp_right fun h ↦ ⟨trivial, h⟩⟩

/-- **The compactified total space is the closure of the realization**, when the realization
bounds are continuous. -/
theorem total_compact (hlo : Continuous F.lo) (hhi : Continuous F.hi) :
    F.compact.total = closure F.total := by
  apply Subset.antisymm
  · intro p hp
    rw [mem_total_compact] at hp
    rcases (F.lo_le_hi p.1).lt_or_eq with hlt | heq
    · have hsub : (fun y ↦ (p.1, y)) '' Ioo (F.lo p.1) (F.hi p.1) ⊆ F.total := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨Or.inl hy.1, Or.inl hy.2⟩
      refine closure_mono hsub ?_
      have := map_mem_closure (f := fun y ↦ (p.1, y)) (continuous_const.prodMk continuous_id)
        (t := (fun y ↦ (p.1, y)) '' Ioo (F.lo p.1) (F.hi p.1))
        (by rw [closure_Ioo hlt.ne]; exact hp) (fun y hy ↦ ⟨y, hy, rfl⟩)
      simpa using this
    · obtain ⟨h₁, h₂⟩ := F.closed_of_eq p.1 heq
      have hy : p.2 = F.lo p.1 := le_antisymm (heq ▸ hp.2) hp.1
      exact subset_closure ⟨Or.inr ⟨h₁, hy⟩, Or.inr ⟨h₂, hy.trans heq⟩⟩
  · refine closure_minimal (fun p hp ↦ F.mem_total_compact.2
      ⟨F.lo_le_of_mem hp, F.le_hi_of_mem hp⟩) ?_
    have : F.compact.total = {p : B × ℝ | F.lo p.1 ≤ p.2 ∧ p.2 ≤ F.hi p.1} := by
      ext p; exact F.mem_total_compact
    rw [this]
    exact (isClosed_le (hlo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hhi.comp continuous_fst))

variable {F}

/-- Singular limits pass to the compactification of a family with continuous bounds. -/
theorem HasSingularLimits.compact (hF : F.IsBundle) (hL : F.HasSingularLimits) :
    F.compact.HasSingularLimits := by
  intro r k hk b hb
  have hlo := hF.continuous_lo.continuousAt (x := b)
  have hhi := hF.continuous_hi.continuousAt (x := b)
  have hb₀ : 0 < F.compact.ncut (σ b) := (F.compact.lo_cut b trivial).1
  by_cases h₁ : k < F.loNew r
  · have : F.compact.cut r k = F.lo := by
      funext x
      show (if k < F.loNew r then F.lo x else _) = _
      simp only [h₁, ite_true]
    refine ⟨0, hb₀, ?_⟩
    rw [this, (F.compact.lo_cut b trivial).2]
    exact hlo.tendsto.mono_left nhdsWithin_le_nhds
  by_cases h₂ : k < F.loNew r + F.ncut r
  · obtain ⟨j, hj, hlim⟩ := hL r (k - F.loNew r) (by omega) b hb
    have : F.compact.cut r k = F.cut r (k - F.loNew r) := by
      have := F.compact_cut_old (s := r) (j := k - F.loNew r) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    refine ⟨F.loNew (σ b) + j, by rw [compact_ncut]; omega, ?_⟩
    rw [this, F.compact_cut_old hj]
    exact hlim
  · have : F.compact.cut r k = F.hi := by
      funext x
      show (if k < F.loNew r then F.lo x else
        if k < F.loNew r + F.ncut r then F.cut r (k - F.loNew r) x else F.hi x) = _
      simp only [h₁, h₂, ite_false]
    refine ⟨F.compact.ncut (σ b) - 1, Nat.sub_lt hb₀ one_pos, ?_⟩
    rw [this, (F.compact.hi_cut b trivial).2]
    exact hhi.tendsto.mono_left nhdsWithin_le_nhds

/-- Shift of sheet indices from `F` to its compactification. -/
def shift (F : MeshFamily σ) (t : S × ℕ) : S × ℕ := (t.1, t.2 + 2 * F.loNew t.1)

/-- Formal entrance paths in the compactification, starting at a sheet of `F`, come from formal
entrance paths of `F` between singular sheets. -/
theorem compact_entr_old (hL : F.HasSingularLimits) (p₀ : F.total) (hp₀ : F.IsSing (F.tot p₀))
    {w : S × ℕ} (hw : Entr F.compact.tot (F.shift (F.tot p₀)) w) :
    ∃ w', F.IsSing w' ∧ Entr F.tot (F.tot p₀) w' ∧ w = F.shift w' := by
  induction hw with
  | refl => exact ⟨_, hp₀, .refl, rfl⟩
  | @tail v v' _ hvv ih =>
    obtain ⟨⟨a, m⟩, ⟨j, hj, hjm⟩, hentr, rfl⟩ := ih
    simp only at hj hjm
    subst hjm
    obtain ⟨q, hq, rfl⟩ := hvv
    have hidx : F.shift (a, 2 * j + 1) = (a, 2 * (F.loNew a + j) + 1) := by
      simp only [shift]; congr 1; ring
    have hk : F.loNew a + j < F.compact.ncut a := by rw [compact_ncut]; omega
    rw [hidx, closure_subtype, F.compact.image_sheet hk, F.compact_cut_old hj] at hq
    obtain ⟨j', hj', hy⟩ := hL.eq_cut_of_mem_closure hj hq
    set b := q.1.1
    have hq' : (b, q.1.2) ∈ F.total := by
      show q.1.2 ∈ F.supp b
      rw [hy]; exact F.cut_mem b hj'
    set q' : F.total := ⟨(b, q.1.2), hq'⟩
    have htq' : F.tot q' = (σ b, 2 * j' + 1) := F.tot_eq_sing_iff.2 ⟨rfl, hj', hy⟩
    refine ⟨F.tot q', ⟨j', by rw [htq']; exact hj', by rw [htq']⟩, hentr.tail ?_, ?_⟩
    · refine closureMeets_of_mem_closure ?_
      rw [closure_subtype, F.image_sheet hj]
      exact hq
    · rw [htq']
      refine (F.compact.tot_eq_sing_iff (i := F.loNew (σ b) + j').2
        ⟨rfl, show F.loNew (σ b) + j' < F.loNew (σ b) + F.ncut (σ b) + F.hiNew (σ b) by omega,
          ?_⟩).trans ?_
      · rw [F.compact_cut_old hj']; exact hy
      · simp only [shift]; congr 1; ring

/-- **Compactifications of 1-mesh bundles** (DD Constr 4.1.58): the fibrewise compactification of
a 1-mesh bundle with singular limits is a closed 1-mesh bundle with singular limits. -/
theorem IsBundle.compact (hF : F.IsBundle) (hL : F.HasSingularLimits) :
    F.compact.IsClosedBundle ∧ F.compact.HasSingularLimits := by
  have hLc := hL.compact hF
  set Fc := F.compact
  -- the lowest and highest sheets of the compactification
  have hlow : ∀ {a w}, Entr Fc.tot (a, 2 * 0 + 1) w → w = (w.1, 2 * 0 + 1) := by
    intro a w hw
    refine entr_eq_of_isClosed (h := fun _ ↦ 2 * 0 + 1) (K := {q : Fc.total | q.1.2 = F.lo q.1.1})
      (isClosed_eq (continuous_snd.comp continuous_subtypeVal)
        (hF.continuous_lo.comp (continuous_fst.comp continuous_subtypeVal))) ?_ ?_ hw
    · intro q hq
      exact ((Fc.tot_eq_sing_iff.1 hq).2.2).trans (Fc.lo_cut q.1.1 trivial).2
    · intro q hq
      exact Fc.tot_eq_sing_iff.2 ⟨rfl, (Fc.lo_cut q.1.1 trivial).1,
        hq.trans (Fc.lo_cut q.1.1 trivial).2.symm⟩
  have hhigh : ∀ {a w}, Entr Fc.tot (a, 2 * (Fc.ncut a - 1) + 1) w →
      w = (w.1, 2 * (Fc.ncut w.1 - 1) + 1) := by
    intro a w hw
    refine entr_eq_of_isClosed (h := fun s ↦ 2 * (Fc.ncut s - 1) + 1)
      (K := {q : Fc.total | q.1.2 = F.hi q.1.1})
      (isClosed_eq (continuous_snd.comp continuous_subtypeVal)
        (hF.continuous_hi.comp (continuous_fst.comp continuous_subtypeVal))) ?_ ?_ hw
    · intro q hq
      exact ((Fc.tot_eq_sing_iff.1 hq).2.2).trans (Fc.hi_cut q.1.1 trivial).2
    · intro q hq
      exact Fc.tot_eq_sing_iff.2 ⟨rfl, Nat.sub_lt (Fc.hi_cut q.1.1 trivial).1 one_pos,
        hq.trans (Fc.hi_cut q.1.1 trivial).2.symm⟩
  refine ⟨⟨⟨hF.continuous_lo, hF.continuous_hi, ?_⟩, fun b ↦ ⟨trivial, trivial⟩⟩, hLc⟩
  intro r s hrs p hp hsing
  obtain ⟨j, hj, hentr⟩ := hLc.exists_sing_lift hrs p hp hsing
  obtain ⟨k, hk, hpk⟩ := hsing
  have hpk' : Fc.tot p = (r, 2 * k + 1) := Prod.ext hp hpk
  have hk' : k < Fc.ncut r := hp ▸ hk
  -- any two lifts over `s` agree
  suffices H : ∀ v₁ v₂ : S × ℕ, v₁.1 = s → v₂.1 = s → Entr Fc.tot (Fc.tot p) v₁ →
      Entr Fc.tot (Fc.tot p) v₂ → v₁ = v₂ from
    ⟨(s, 2 * j + 1), ⟨rfl, hentr, j, hj, rfl⟩, fun v hv hpv ↦ H v _ hv rfl hpv hentr⟩
  intro v₁ v₂ h₁ h₂ e₁ e₂
  rw [hpk'] at e₁ e₂
  by_cases hk0 : k = 0
  · subst hk0
    rw [hlow e₁, hlow e₂, h₁, h₂]
  by_cases hktop : k = Fc.ncut r - 1
  · subst hktop
    rw [hhigh e₁, hhigh e₂, h₁, h₂]
  -- an interior cut, coming from a cut of `F`
  have ha := F.loNew_le r
  have he := F.hiNew_le r
  rw [compact_ncut] at hk' hktop
  set i := k - F.loNew r
  have hi : i < F.ncut r := by omega
  have hki : k = F.loNew r + i := by omega
  have hy : p.1.2 = F.cut r i p.1.1 := by
    have := (Fc.tot_eq_sing_iff.1 hpk').2.2
    rwa [hki, F.compact_cut_old hi] at this
  have hr : σ p.1.1 = r := hp
  have hp₀ : (p.1.1, p.1.2) ∈ F.total := by
    show p.1.2 ∈ F.supp p.1.1
    rw [hy, ← hr]; exact F.cut_mem p.1.1 (hr ▸ hi)
  set p₀ : F.total := ⟨(p.1.1, p.1.2), hp₀⟩
  have htp₀ : F.tot p₀ = (r, 2 * i + 1) := F.tot_eq_sing_iff.2 ⟨hr, hi, hy⟩
  have hsh : F.shift (F.tot p₀) = (r, 2 * k + 1) := by
    rw [htp₀]; simp only [shift]; congr 1; omega
  have hsing₀ : F.IsSing (F.tot p₀) := by rw [htp₀]; exact ⟨i, hi, rfl⟩
  obtain ⟨u, -, huniq⟩ := hF.constructible r s hrs p₀ hr hsing₀
  obtain ⟨w₁, -, f₁, rfl⟩ := compact_entr_old hL p₀ hsing₀ (hsh ▸ e₁)
  obtain ⟨w₂, -, f₂, rfl⟩ := compact_entr_old hL p₀ hsing₀ (hsh ▸ e₂)
  rw [huniq w₁ h₁ f₁, huniq w₂ h₂ f₂]

/-! ### Pullbacks commute with compactification -/

variable {B' : Type*} [TopologicalSpace B'] {S' : Type*} {σ' : B' → S'}

/-- **Pullbacks commute with fibrewise compactification** (DD Obs 4.1.60). -/
theorem pullback_compact (F : MeshFamily σ) {G : B' → B} (hG : Continuous G) {g : S' → S}
    (hσ : ∀ b', σ (G b') = g (σ' b')) :
    (F.pullback hG hσ).compact = F.compact.pullback hG hσ := rfl

end MeshFamily

/-! ### The singular-limits hypothesis is needed -/

namespace Tests

open MeshFamily

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The angle coordinate of the circle, in `[0, 1)`. -/
def angle (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

lemma angle_mem (x : UnitAddCircle) : angle x ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := (AddCircle.equivIco 1 (0 : ℝ) x).2
  refine ⟨h₁, ?_⟩
  unfold angle
  linarith

lemma angle_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : angle t = t :=
  AddCircle.equivIco_coe_of_mem (by rwa [zero_add])

lemma angle_zero : angle 0 = 0 := by
  have := angle_coe (t := 0) ⟨le_rfl, one_pos⟩
  rwa [AddCircle.coe_zero] at this

lemma coe_angle (x : UnitAddCircle) : ((angle x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

lemma coe_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : UnitAddCircle) ≠ 0 := fun h ↦
  ht.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht.1.le, ht.2⟩).1 h)

lemma continuousAt_angle {x : UnitAddCircle} (hx : x ≠ 0) : ContinuousAt angle x :=
  continuous_subtypeVal.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 (by simpa using hx))

/-- Over the circle, stratified by the point `0` and the complementary arc, fibres `(-1, 1)` with
one cut, at the angle coordinate. -/
def circ : MeshFamily (fun x : UnitAddCircle ↦ x = 0) where
  lo _ := -1
  hi _ := 1
  loClosed _ := False
  hiClosed _ := False
  ncut _ := 1
  cut _ _ x := angle x
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt _ _ _ hij hj := by omega
  cut_mem x _ _ := ⟨Or.inl (by linarith [(angle_mem x).1]), Or.inl (angle_mem x).2⟩
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut s _ _ := by
    by_cases hs : s
    · refine Set.Subsingleton.continuousOn (fun x hx y hy ↦ ?_) _
      have hx' : x = 0 := by simpa [hs] using hx
      have hy' : y = 0 := by simpa [hs] using hy
      rw [hx', hy']
    · exact fun x hx ↦ (continuousAt_angle (by simpa [hs] using hx)).continuousWithinAt

lemma circ_tot_iff (q : circ.total) : circ.tot q = (q.1.1 = 0, 2 * 0 + 1) ↔ q.1.2 = angle q.1.1 :=
  by rw [circ.tot_eq_sing_iff]; simp [circ]

/-- The points `(t, t)` for `0 < t < 1` lie on the cut sheet over the arc. -/
lemma mem_closure_sheet_circ {T : Set (UnitAddCircle × ℝ)}
    (hT : ∀ t ∈ Ioo (0 : ℝ) 1, ((t : UnitAddCircle), t) ∈ T) {l : Filter ℝ} [NeBot l]
    (hl : ∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1) {x : UnitAddCircle} {y : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ ((t : UnitAddCircle), t)) l (𝓝 (x, y))) : (x, y) ∈ closure T :=
  mem_closure_of_tendsto hlim (hl.mono hT)

lemma tendsto_zero : Tendsto (fun t : ℝ ↦ ((t : UnitAddCircle), t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
  have : Tendsto (fun t : ℝ ↦ ((t : UnitAddCircle), t)) (𝓝 0) (𝓝 (((0 : ℝ) : UnitAddCircle), 0)) :=
    ((AddCircle.continuous_mk' 1).prodMk continuous_id).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

lemma tendsto_one : Tendsto (fun t : ℝ ↦ ((t : UnitAddCircle), t)) (𝓝[<] 1) (𝓝 (0, 1)) := by
  have : Tendsto (fun t : ℝ ↦ ((t : UnitAddCircle), t)) (𝓝 1) (𝓝 (((1 : ℝ) : UnitAddCircle), 1)) :=
    ((AddCircle.continuous_mk' 1).prodMk continuous_id).tendsto 1
  rw [AddCircle.coe_period] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma eventually_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT one_pos

lemma eventually_one : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT one_pos

/-- In the base, the only formal entrance paths between distinct strata go from the arc to the
point, and the cut sheet over the arc reaches the cut over the point. -/
lemma entr_circ {r s : Prop} (h : Entr (fun x : UnitAddCircle ↦ x = 0) r s) :
    Entr circ.tot (r, 2 * 0 + 1) (s, 2 * 0 + 1) := by
  induction h with
  | refl => exact .refl
  | @tail a a' _ haa ih =>
    refine ih.trans ?_
    by_cases he : a' = a
    · rw [he]
    obtain ⟨x, hx, rfl⟩ := haa
    by_cases ha : a
    · obtain rfl : a = True := eq_true ha
      have : (fun x : UnitAddCircle ↦ x = 0) ⁻¹' {True} = {0} := by ext; simp
      rw [this, closure_singleton] at hx
      rw [hx] at he
      simp at he
    obtain rfl : a = False := eq_false ha
    have hx0 : x = 0 := by
      by_contra h0
      exact he (by simp [h0])
    subst hx0
    refine Relation.ReflTransGen.single ⟨⟨(0, 0), ?_⟩, ?_, ?_⟩
    · exact ⟨Or.inl (by simp only [circ]; norm_num), Or.inl (by simp only [circ]; norm_num)⟩
    · rw [closure_subtype]
      refine mem_closure_sheet_circ (fun t ht ↦ ?_) eventually_zero tendsto_zero
      have hmem : ((t : UnitAddCircle), t) ∈ circ.total :=
        ⟨Or.inl (by simp only [circ]; linarith [ht.1]), Or.inl ht.2⟩
      refine ⟨⟨_, hmem⟩, ?_, rfl⟩
      rw [mem_preimage, mem_singleton_iff, show False = ((t : UnitAddCircle) = 0) from
        (eq_false (coe_ne_zero ht)).symm]
      exact (circ_tot_iff ⟨_, hmem⟩).2 (angle_coe ⟨ht.1.le, ht.2⟩).symm
    · exact (circ_tot_iff _).2 angle_zero.symm

/-- **The circle family is a 1-mesh bundle.** -/
theorem isBundle_circ : circ.IsBundle := by
  refine ⟨continuous_const, continuous_const, ?_⟩
  intro r s hrs p hp hsing
  obtain ⟨i, hi, hpi⟩ := hsing
  have hi0 : i = 0 := by simp [circ] at hi; omega
  subst hi0
  have hp' : circ.tot p = (r, 2 * 0 + 1) := Prod.ext hp hpi
  -- the cut sheets form a closed subset of the total space
  have hK : IsClosed {q : circ.total | ((q.1.2 : UnitAddCircle) = q.1.1) ∧ 0 ≤ q.1.2} :=
    (isClosed_eq ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp continuous_subtypeVal))
      (continuous_fst.comp continuous_subtypeVal)).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal))
  have hstay : ∀ w, Entr circ.tot (r, 2 * 0 + 1) w → w = (w.1, 2 * 0 + 1) := by
    intro w hw
    refine entr_eq_of_isClosed hK (h := fun _ ↦ 2 * 0 + 1) ?_ ?_ hw
    · intro q hq
      have := (circ_tot_iff q).1 hq
      exact ⟨by rw [this, coe_angle], by rw [this]; exact (angle_mem _).1⟩
    · rintro q ⟨h₁, h₂⟩
      refine (circ_tot_iff q).2 ?_
      have hlt : q.1.2 < 1 := by
        rcases q.2.2 with h | ⟨h, -⟩
        · exact h
        · exact h.elim
      rw [← h₁, angle_coe ⟨h₂, hlt⟩]
  refine ⟨(s, 2 * 0 + 1), ⟨rfl, hp' ▸ entr_circ hrs, 0, by simp [circ], rfl⟩, ?_⟩
  intro v hv hpv
  rw [hp'] at hpv
  rw [hstay v hpv, hv]

/-- **The compactification of the circle family is not a 1-mesh bundle**: the cut sheet over the
arc has two lifts over the point, the old cut `0` and the new upper end `1`. -/
theorem not_isBundle_compact_circ : ¬ circ.compact.IsBundle := by
  intro h
  set Fc := circ.compact
  have hlo : circ.loNew False = 1 := by simp [loNew, circ]
  have hlo' : circ.loNew True = 1 := by simp [loNew, circ]
  have hhi' : circ.hiNew True = 1 := by simp [hiNew, circ]
  have hn : Fc.ncut True = 3 := by rw [compact_ncut, hlo', hhi']; rfl
  have hn' : Fc.ncut False = 3 := by
    rw [compact_ncut, hlo]; simp [hiNew, circ]
  have hcut1 : Fc.cut False 1 = angle := by
    have := circ.compact_cut_old (s := False) (j := 0) (by simp [circ])
    rw [hlo] at this; exact this
  -- the cut sheet over the arc
  have hmem : ∀ x : UnitAddCircle, (x, angle x) ∈ Fc.total := fun x ↦ by
    rw [mem_total_compact]
    exact ⟨by simp only [circ]; linarith [(angle_mem x).1], (angle_mem x).2.le⟩
  have hsheet : ∀ t ∈ Ioo (0 : ℝ) 1, ((t : UnitAddCircle), t) ∈
      ((↑) : Fc.total → UnitAddCircle × ℝ) '' (Fc.tot ⁻¹' {(False, 2 * 1 + 1)}) := by
    intro t ht
    rw [Fc.image_sheet (by rw [hn']; norm_num), hcut1]
    exact ⟨t, eq_false (coe_ne_zero ht), Prod.ext rfl (angle_coe ⟨ht.1.le, ht.2⟩)⟩
  set p : Fc.total := ⟨_, hmem ((1 / 2 : ℝ) : UnitAddCircle)⟩
  have hp : Fc.tot p = (False, 2 * 1 + 1) := by
    obtain ⟨q, hq, hq'⟩ := hsheet (1 / 2) ⟨by norm_num, by norm_num⟩
    have : q = p := Subtype.ext (hq'.trans (Prod.ext rfl (angle_coe ⟨by norm_num, by norm_num⟩).symm))
    exact this ▸ hq
  have hentr : Entr (fun x : UnitAddCircle ↦ x = 0) False True := by
    refine Relation.ReflTransGen.single ⟨0, ?_, by simp⟩
    have := mem_closure_sheet_circ (T := (fun x ↦ (x, angle x)) '' {x | x ≠ 0})
      (fun t ht ↦ ⟨t, coe_ne_zero ht, Prod.ext rfl (angle_coe ⟨ht.1.le, ht.2⟩)⟩) eventually_zero
      tendsto_zero
    have := map_mem_closure continuous_fst this (t := {x : UnitAddCircle | x ≠ 0})
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    convert this using 2
    ext x; simp
  obtain ⟨u, -, huniq⟩ := h.constructible False True hentr p
    (eq_false (coe_ne_zero ⟨by norm_num, by norm_num⟩)) ⟨1, by rw [hp, hn']; norm_num, by rw [hp]⟩
  have hq₁ : ((0 : UnitAddCircle), (0 : ℝ)) ∈ Fc.total :=
    circ.mem_total_compact.2 ⟨by simp [circ], by simp [circ]⟩
  have hq₂ : ((0 : UnitAddCircle), (1 : ℝ)) ∈ Fc.total :=
    circ.mem_total_compact.2 ⟨by simp [circ], by simp [circ]⟩
  set q₁ : Fc.total := ⟨_, hq₁⟩
  set q₂ : Fc.total := ⟨_, hq₂⟩
  have htq₁ : Fc.tot q₁ = (True, 2 * 1 + 1) := by
    refine Fc.tot_eq_sing_iff.2 ⟨by simp [q₁], by rw [hn]; norm_num, ?_⟩
    have := circ.compact_cut_old (s := True) (j := 0) (by simp [circ])
    rw [hlo'] at this
    rw [this]
    exact angle_zero.symm
  have htq₂ : Fc.tot q₂ = (True, 2 * 2 + 1) := by
    refine Fc.tot_eq_sing_iff.2 ⟨by simp [q₂], by rw [hn]; norm_num, ?_⟩
    have := (Fc.hi_cut (0 : UnitAddCircle) trivial).2
    simp only [hn] at this
    exact this.symm
  have e₁ := huniq (Fc.tot q₁) (by rw [htq₁]) (by
    rw [hp]
    refine Relation.ReflTransGen.single (closureMeets_of_mem_closure ?_)
    rw [closure_subtype]
    exact mem_closure_sheet_circ hsheet eventually_zero tendsto_zero)
  have e₂ := huniq (Fc.tot q₂) (by rw [htq₂]) (by
    rw [hp]
    refine Relation.ReflTransGen.single (closureMeets_of_mem_closure ?_)
    rw [closure_subtype]
    exact mem_closure_sheet_circ hsheet eventually_one tendsto_one)
  have := htq₁.symm.trans (e₁.trans (e₂.symm.trans htq₂))
  simp at this

/-- A path into the point of the circle from the bad side: `t ≤ 0` goes to the point, and
`t > 0` goes to the angle `1 - min t (1/2)`. -/
def path (t : ℝ) : UnitAddCircle := ((1 - max 0 (min t (1 / 2)) : ℝ) : UnitAddCircle)

lemma continuous_path : Continuous path :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.sub
    (continuous_const.max (continuous_id.min continuous_const)))

lemma path_eq_zero (t : ℝ) : (path t = 0) = (t ≤ 0) := by
  apply propext
  unfold path
  constructor
  · intro h
    by_contra ht
    have ht' : 0 < t := lt_of_not_ge ht
    have hm : max 0 (min t (1 / 2)) = min t (1 / 2) := max_eq_right (le_min ht'.le (by norm_num))
    rw [hm] at h
    refine coe_ne_zero ⟨?_, ?_⟩ h
    · linarith [min_le_right t (1 / 2)]
    · linarith [lt_min ht' (by norm_num : (0 : ℝ) < 1 / 2)]
  · intro ht
    rw [max_eq_left (min_le_of_left_le ht), sub_zero, AddCircle.coe_period]

/-- **The pullback of the circle family along `path` is not a 1-mesh bundle**: over `t > 0` the cut
tends to the open upper end as `t → 0`, so its sheet has no lift over `t = 0`. -/
theorem not_isBundle_pullback_circ :
    ¬ (circ.pullback continuous_path (g := id) path_eq_zero).IsBundle := by
  intro h
  set P := circ.pullback continuous_path (g := id) path_eq_zero
  have hcut : ∀ t : ℝ, 0 < t → angle (path t) = 1 - min t (1 / 2) := by
    intro t ht
    unfold path
    rw [max_eq_right (le_min ht.le (by norm_num))]
    exact angle_coe ⟨by linarith [min_le_right t (1 / 2)],
      by linarith [lt_min ht (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  have htot : ∀ q : P.total, P.tot q = (q.1.1 ≤ 0, 2 * 0 + 1) ↔ q.1.2 = angle (path q.1.1) := by
    intro q
    rw [P.tot_eq_sing_iff]
    simp [P, MeshFamily.pullback, circ]
  have hmem : ((1 : ℝ), angle (path 1)) ∈ P.total := by
    rw [hcut 1 one_pos]
    exact ⟨Or.inl (by simp [P, MeshFamily.pullback, circ]),
      Or.inl (by simp [P, MeshFamily.pullback, circ])⟩
  set p : P.total := ⟨_, hmem⟩
  have hp : P.tot p = (False, 2 * 0 + 1) := by
    have := (htot p).2 rfl
    rw [this]; simp [p]
  -- the cut sheet over `t > 0` is closed in the total space
  have hK : IsClosed {q : P.total | q.1.2 = 1 - max 0 (min q.1.1 (1 / 2))} :=
    isClosed_eq (continuous_snd.comp continuous_subtypeVal) (continuous_const.sub
      (continuous_const.max ((continuous_fst.comp continuous_subtypeVal).min continuous_const)))
  have hclosed : ∀ v, ClosureMeets P.tot (P.tot p) v → v = P.tot p := by
    rintro v ⟨q, hq, rfl⟩
    rw [hp] at hq ⊢
    have hqK : q ∈ {q : P.total | q.1.2 = 1 - max 0 (min q.1.1 (1 / 2))} := by
      refine closure_minimal (fun q' hq' ↦ ?_) hK hq
      have hq'' : P.tot q' = (False, 2 * 0 + 1) := hq'
      have hpos : ¬ q'.1.1 ≤ 0 := by
        have := congrArg Prod.fst hq''
        simp only [tot, P, MeshFamily.pullback] at this
        simpa using this
      have hpos' : 0 < q'.1.1 := lt_of_not_ge hpos
      have h' := (htot q').1 (by rw [hq'', eq_false hpos])
      show q'.1.2 = _
      rw [h', hcut _ hpos', max_eq_right (le_min hpos'.le (by norm_num))]
    have hpos : 0 < q.1.1 := by
      by_contra h0
      have h0' : q.1.1 ≤ 0 := not_lt.1 h0
      have hq2 : q.1.2 = 1 := by
        rw [hqK, max_eq_left (min_le_of_left_le h0'), sub_zero]
      have := q.2.2
      rcases this with h' | ⟨h', -⟩
      · simp [P, MeshFamily.pullback, circ, hq2] at h'
      · exact h'
    have := (htot q).2 (by
      rw [hqK, hcut _ hpos, max_eq_right (le_min hpos.le (by norm_num))])
    rw [this, eq_false (not_le.2 hpos)]
  have hentr : Entr (fun t : ℝ ↦ t ≤ 0) False True := by
    refine Relation.ReflTransGen.single ⟨0, ?_, by simp⟩
    have : (fun t : ℝ ↦ t ≤ 0) ⁻¹' {False} = Ioi 0 := by ext t; simp
    rw [this, closure_Ioi]
    exact self_mem_Ici
  obtain ⟨u, ⟨hu, hpu, -⟩, -⟩ := h.constructible False True hentr p (by simp [p]) (by
    rw [hp]; exact ⟨0, by simp [P, MeshFamily.pullback, circ], rfl⟩)
  have := hpu.eq_of_closureMeets hclosed
  rw [this, hp] at hu
  simp at hu

/-- **The circle family has no singular limits.** -/
theorem not_hasSingularLimits_circ : ¬ circ.HasSingularLimits := fun hL ↦
  not_isBundle_pullback_circ (isBundle_circ.pullback circ continuous_path path_eq_zero hL).1

end Tests

end FCT.Mesh
