module

public import Diagram.Theory.Comparison.IndexMaps

/-!
# Open 1-truss bordisms and HRV zigzag maps (one level)

The open 1-truss with `k` singular heights (DD `defn:1-trusses`, `papers/2112.14700/pq.tex:2589`)
has cells `Fin (2k+1)` in frame order: even cells `2i` are regular (`dim = 1`), odd cells `2j+1`
singular (`dim = 0`). The face order `⊴` has `2i ⊴ 2i±1`: a regular cell has its adjacent
singular cells as faces (DD: `a ◁ b` means `b` is a face of `a`; `dim : (T, ⊴) → [1]ᵒᵖ`). This is
the cospan direction `r i → s i ← r (i+1)` of `docs/Conventions.md` §4.

A **1-truss bordism** `R : T ⇸ S` (DD `defn:1-truss-bord`, `pq.tex:2772`) is a non-empty Boolean
profunctor `(T, ⊴)ᵒᵖ × (S, ⊴) → Bool` which is *functional* on singular cells, *cofunctional* on
regular cells, and *bimonotone* for the frame orders. `IsBordism` writes this out.

Results.

* `eq_bordOfSing` (**proved for all sizes**): a bordism of open 1-trusses is determined by its
  singular function, and is DD's explicit relation `bordOfSing f` (proof of DD Lemma 2.51,
  `pq.tex:2850`). The proof uses profunctoriality, bimonotonicity, uniqueness of the singular
  function and existence of the regular function; non-emptiness is not needed.
* `bordOfSing_spec` (kernel-checked for all monotone `f` with `k, l ≤ 3`): `bordOfSing f` is a
  bordism, its singular function is `f`, and its regular function is HRV's Wraith dual
  `regDual f`.
* `generating_table`: the generating cross arrows of the collage of `bordOfSing f` (cross pairs
  that do not factor through a nontrivial face arrow on either side) are **exactly** the HRV slice
  positions: `(r (regDual f i), r i)` for target regular `i` and `(s j, s (f j))` for source
  singular `j` (`2205.08952/arxiv.tex:509–559`). So the data of an HRV zigzag map (`fˢ`, regular
  and singular slices) is the data of a labelled open bordism on generators; the HRV square
  equations are the commutation conditions of the collage.
* `comp_bord_table`: relational composition of `bordOfSing` agrees with composition of singular
  maps (`k, l, p ≤ 3`).

Together with `IndexMaps` this is the one-level inclusion: open bordisms `T̊_k ⇸ T̊_l` ↔ monotone
`Fin k → Fin l` (`Δ₊`) ↔ monotone endpoint-preserving `Fin (l+1) → Fin (k+1)` (`Δ₌ᵒᵖ`), with the
endpoint condition a genuine restriction of the monotone regular maps (`card_table`).
-/

@[expose] public section

namespace Diagram.Theory.Comparison

/-- Cells of the open 1-truss with `k` singular heights, in frame order. -/
abbrev Cell (k : ℕ) := Fin (2 * k + 1)

/-- The singular cell at singular height `j`. -/
def sCell {k : ℕ} (j : Fin k) : Cell k := ⟨2 * j.val + 1, by omega⟩

/-- The regular cell at regular height `i`. -/
def rCell {k : ℕ} (i : Fin (k + 1)) : Cell k := ⟨2 * i.val, by omega⟩

/-- Face order: `a ⊴ b` iff `a = b` or `a` is regular and `b` an adjacent singular. -/
def faceB {k : ℕ} (a b : Cell k) : Bool :=
  a.val == b.val || (a.val % 2 == 0 && (b.val == a.val + 1 || b.val + 1 == a.val))

/-- A Boolean relation between the cells of two open 1-trusses. -/
abbrev Rel (k l : ℕ) := Cell k → Cell l → Bool

/-- DD `defn:1-truss-bord`, specialised to open 1-trusses. -/
structure IsBordism {k l : ℕ} (R : Rel k l) : Prop where
  /-- Profunctoriality in the source: `a ⊴ a'` and `R a' b` give `R a b`. -/
  profL : ∀ a a' b, faceB a a' = true → R a' b = true → R a b = true
  /-- Profunctoriality in the target: `b' ⊴ b` and `R a b'` give `R a b`. -/
  profR : ∀ a b b', faceB b' b = true → R a b' = true → R a b = true
  nonempty : ∃ a b, R a b = true
  /-- Functional on singular cells. -/
  singFun : ∀ j : Fin k, ∃! j' : Fin l, R (sCell j) (sCell j') = true
  /-- Cofunctional on regular cells. -/
  regCofun : ∀ i : Fin (l + 1), ∃! i' : Fin (k + 1), R (rCell i') (rCell i) = true
  /-- No transpositions for the frame orders. -/
  bimono : ∀ x x' : Cell k, ∀ y y' : Cell l, x.val < x'.val → y.val < y'.val →
    R x y' = true → R x' y = true → False

/-- `IsBordism`, as a `Bool`. -/
def isBordismB {k l : ℕ} (R : Rel k l) : Bool :=
  (allFin fun a => allFin fun a' => allFin fun b => !faceB a a' || !R a' b || R a b) &&
  (allFin fun a => allFin fun b => allFin fun b' => !faceB b' b || !R a b' || R a b) &&
  (anyFin fun a => anyFin fun b => R a b) &&
  (allFin fun j : Fin k => anyFin fun j' : Fin l => R (sCell j) (sCell j') &&
    allFin fun j'' => !R (sCell j) (sCell j'') || j'' == j') &&
  (allFin fun i : Fin (l + 1) => anyFin fun i' : Fin (k + 1) => R (rCell i') (rCell i) &&
    allFin fun i'' => !R (rCell i'') (rCell i) || i'' == i') &&
  (allFin fun x => allFin fun x' => allFin fun y => allFin fun y' =>
    !(decide (x.val < x'.val) && decide (y.val < y'.val) && R x y' && R x' y))

theorem isBordism_of_isBordismB {k l : ℕ} {R : Rel k l} (h : isBordismB R = true) :
    IsBordism R := by
  simp only [isBordismB, Bool.and_eq_true, allFin_iff, anyFin_iff, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_imp, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, ?_, h3, ?_, ?_, ?_⟩
  · intro a a' b hf hr
    rcases h1 a a' b with (h | h) | h <;> simp_all
  · intro a b b' hf hr
    rcases h2 a b b' with (h | h) | h <;> simp_all
  · intro j
    obtain ⟨j', hj', hu⟩ := h4 j
    refine ⟨j', hj', fun j'' hj'' => ?_⟩
    rcases hu j'' with h | h <;> simp_all
  · intro i
    obtain ⟨i', hi', hu⟩ := h5 i
    refine ⟨i', hi', fun i'' hi'' => ?_⟩
    rcases hu i'' with h | h <;> simp_all
  · intro x x' y y' hx hy hr hr'
    have := h6 x x' y y' ⟨⟨hx, hy⟩, hr⟩
    simp_all

/-- `f` as a function on naturals (junk value `0` out of range). -/
def fN {k l : ℕ} (f : Fin k → Fin l) (j : ℕ) : ℕ := if h : j < k then (f ⟨j, h⟩).val else 0

/-- DD's explicit singular-determined bordism (proof of Lemma 2.51): a singular cell `2j+1`
relates exactly to `2 f j + 1`; a regular cell `2i` relates to every `b` with
`s (f (i-1)) ≤ b ≤ s (f i)` (bounds omitted at the ends). -/
def bordOfSing {k l : ℕ} (f : Fin k → Fin l) : Rel k l := fun a b =>
  if a.val % 2 = 1 then decide (b.val = 2 * fN f (a.val / 2) + 1)
  else decide ((a.val = 0 ∨ 2 * fN f (a.val / 2 - 1) + 1 ≤ b.val) ∧
    (a.val = 2 * k ∨ b.val ≤ 2 * fN f (a.val / 2) + 1))

/-! ### Uniqueness, for all sizes -/

/-- **DD Lemma 2.51 (singular determined), open case.** A bordism of open 1-trusses whose
singular function is `f` is `bordOfSing f`. -/
theorem eq_bordOfSing {k l : ℕ} {R : Rel k l} (hR : IsBordism R) (f : Fin k → Fin l)
    (hf : ∀ j, R (sCell j) (sCell (f j)) = true) : R = bordOfSing f := by
  -- values of `f` at the neighbours of a cell
  have hfN : ∀ (j : ℕ) (hj : j < k), fN f j = (f ⟨j, hj⟩).val := fun j hj => by simp [fN, hj]
  have hfR : ∀ (j : ℕ) (hj : j < k) (b : Cell l), b.val = 2 * fN f j + 1 →
      R ⟨2 * j + 1, by omega⟩ b = true := by
    intro j hj b hb
    have : b = sCell (f ⟨j, hj⟩) := Fin.ext (by simp [sCell, hb, hfN j hj])
    rw [this]; exact hf ⟨j, hj⟩
  have hfl : ∀ j, fN f j < l ∨ k ≤ j := fun j => by
    by_cases hj : j < k
    · rw [hfN j hj]; exact Or.inl (f _).isLt
    · exact Or.inr (by omega)
  -- singular sources
  have hsing : ∀ (a : Cell k) (b : Cell l), a.val % 2 = 1 →
      (R a b = true ↔ b.val = 2 * fN f (a.val / 2) + 1) := by
    intro a b ha
    have hj : a.val / 2 < k := by omega
    have ha' : a = ⟨2 * (a.val / 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hfa := (f ⟨a.val / 2, hj⟩).isLt
    rw [hfN _ hj] at *
    constructor
    · intro hab
      have hs : R a ⟨2 * (f ⟨a.val / 2, hj⟩).val + 1, by omega⟩ = true := by
        have := hfR _ hj ⟨2 * (f ⟨a.val / 2, hj⟩).val + 1, by omega⟩ (by simp [hfN _ hj])
        rwa [← ha'] at this
      have hodd : b.val % 2 = 1 := by
        by_contra hb
        rcases Nat.lt_or_gt_of_ne (show b.val ≠ 2 * (f ⟨a.val / 2, hj⟩).val + 1 by omega)
          with hlt | hgt
        · have h1 : R ⟨a.val - 1, by omega⟩ ⟨2 * (f ⟨a.val / 2, hj⟩).val + 1, by omega⟩ = true :=
            hR.profL _ a _ (by simp [faceB]; omega) hs
          exact hR.bimono ⟨a.val - 1, by omega⟩ a b _ (by simp; omega) hlt h1 hab
        · have ha1 : a.val + 1 < 2 * k + 1 := by omega
          have h1 : R ⟨a.val + 1, ha1⟩ ⟨2 * (f ⟨a.val / 2, hj⟩).val + 1, by omega⟩ = true :=
            hR.profL _ a _ (by simp [faceB]; omega) hs
          exact hR.bimono a ⟨a.val + 1, ha1⟩ _ b (by simp) hgt hab h1
      have hbl : b.val / 2 < l := by omega
      have hb' : b = sCell ⟨b.val / 2, hbl⟩ := Fin.ext (by simp [sCell]; omega)
      have hsa : a = sCell ⟨a.val / 2, hj⟩ := Fin.ext (by simp [sCell]; omega)
      have hu := (hR.singFun ⟨a.val / 2, hj⟩).unique (y₁ := ⟨b.val / 2, hbl⟩)
        (y₂ := f ⟨a.val / 2, hj⟩) (by rw [← hb', ← hsa]; exact hab) (hf _)
      rw [← hu]; simp; omega
    · intro hb
      have := hfR _ hj b (by rw [hfN _ hj]; exact hb)
      rwa [← ha'] at this
  -- regular sources, regular targets
  have hregreg : ∀ (a : Cell k) (b : Cell l), a.val % 2 = 0 → b.val % 2 = 0 →
      (a.val = 0 ∨ 2 * fN f (a.val / 2 - 1) + 1 ≤ b.val) →
      (a.val = 2 * k ∨ b.val ≤ 2 * fN f (a.val / 2) + 1) → R a b = true := by
    intro a b ha hb hlo hhi
    have hbi : b.val / 2 < l + 1 := by omega
    obtain ⟨a', ha', -⟩ := hR.regCofun ⟨b.val / 2, hbi⟩
    have hrb : rCell ⟨b.val / 2, hbi⟩ = b := Fin.ext (by simp [rCell]; omega)
    rw [hrb] at ha'
    rcases Nat.lt_trichotomy (rCell a').val a.val with hlt | heq | hgt
    · -- the regular preimage lies strictly left of `a`: transposition with `a - 1`
      exfalso
      have hj : a.val / 2 - 1 < k := by omega
      have hpos : a.val ≠ 0 := by simp [rCell] at hlt; omega
      have hlo' := hlo.resolve_left hpos
      have hs := hfR (a.val / 2 - 1) hj ⟨2 * fN f (a.val / 2 - 1) + 1, by
        rcases hfl (a.val / 2 - 1) with h | h <;> omega⟩ rfl
      exact hR.bimono (rCell a') ⟨2 * (a.val / 2 - 1) + 1, by omega⟩ _ b
        (by simp [rCell] at hlt ⊢; omega) (by simp; omega) ha' hs
    · have : rCell a' = a := Fin.ext heq
      rw [← this]; exact ha'
    · exfalso
      have hj : a.val / 2 < k := by simp [rCell] at hgt; omega
      have hnk : a.val ≠ 2 * k := by omega
      have hhi' := hhi.resolve_left hnk
      have hs := hfR (a.val / 2) hj ⟨2 * fN f (a.val / 2) + 1, by
        rcases hfl (a.val / 2) with h | h <;> omega⟩ rfl
      exact hR.bimono ⟨2 * (a.val / 2) + 1, by omega⟩ (rCell a') b _
        (by simp [rCell] at hgt ⊢; omega) (by simp; omega) hs ha'
  funext a b
  apply Bool.eq_iff_iff.2
  by_cases ha : a.val % 2 = 1
  · rw [hsing a b ha]; simp [bordOfSing, ha]
  have ha0 : a.val % 2 = 0 := by omega
  simp only [bordOfSing, ha, ite_false, decide_eq_true_eq]
  constructor
  · intro hab
    constructor
    · by_cases h0 : a.val = 0
      · exact Or.inl h0
      right
      have hj : a.val / 2 - 1 < k := by omega
      by_contra hlt
      have hs := hfR (a.val / 2 - 1) hj ⟨2 * fN f (a.val / 2 - 1) + 1, by
        rcases hfl (a.val / 2 - 1) with h | h <;> omega⟩ rfl
      exact hR.bimono ⟨2 * (a.val / 2 - 1) + 1, by omega⟩ a b _ (by simp; omega)
        (by simp; omega) hs hab
    · by_cases hk : a.val = 2 * k
      · exact Or.inl hk
      right
      have hj : a.val / 2 < k := by omega
      by_contra hlt
      have hs := hfR (a.val / 2) hj ⟨2 * fN f (a.val / 2) + 1, by
        rcases hfl (a.val / 2) with h | h <;> omega⟩ rfl
      exact hR.bimono a ⟨2 * (a.val / 2) + 1, by omega⟩ _ b (by simp; omega)
        (by simp; omega) hab hs
  · rintro ⟨hlo, hhi⟩
    by_cases hb : b.val % 2 = 0
    · exact hregreg a b ha0 hb hlo hhi
    -- singular target
    by_cases hlo' : a.val ≠ 0 ∧ b.val = 2 * fN f (a.val / 2 - 1) + 1
    · have hj : a.val / 2 - 1 < k := by omega
      exact hR.profL a ⟨2 * (a.val / 2 - 1) + 1, by omega⟩ b (by simp [faceB]; omega)
        (hfR _ hj b hlo'.2)
    by_cases hhi' : a.val ≠ 2 * k ∧ b.val = 2 * fN f (a.val / 2) + 1
    · have hj : a.val / 2 < k := by omega
      exact hR.profL a ⟨2 * (a.val / 2) + 1, by omega⟩ b (by simp [faceB]; omega)
        (hfR _ hj b hhi'.2)
    -- strictly inside: go through the regular cell `b - 1`
    have h1 := hregreg a ⟨b.val - 1, by omega⟩ ha0 (by simp; omega)
      (by
        by_cases h0 : a.val = 0
        · exact Or.inl h0
        · right; rcases hlo with h | h
          · omega
          · simp only; omega)
      (by
        by_cases h0 : a.val = 2 * k
        · exact Or.inl h0
        · right; rcases hhi with h | h
          · omega
          · simp only; omega)
    exact hR.profR a b _ (by simp [faceB]; omega) h1

/-! ### Existence and the HRV dictionary, kernel-checked on sizes `≤ 3` -/

/-- `regDual f i` as a natural-number function on regular heights. -/
def regDualN {k l : ℕ} (f : Fin k → Fin l) (i : ℕ) : ℕ :=
  if h : i < l + 1 then (regDual f ⟨i, h⟩).val else 0

/-- Generating cross pairs of the collage of `R`: related pairs not factoring through a
nontrivial face arrow `a ⊴ a'` (with `R a' b`) or `b' ⊴ b` (with `R a b'`). -/
def generatingB {k l : ℕ} (R : Rel k l) (a : Cell k) (b : Cell l) : Bool :=
  R a b && !(anyFin fun a' => a'.val != a.val && faceB a a' && R a' b) &&
    !(anyFin fun b' => b'.val != b.val && faceB b' b && R a b')

/-- HRV slice positions of a zigzag map with singular map `f`: singular slices
`s j → s (f j)` and regular slices `r (regDual f i) → r i`. -/
def sliceB {k l : ℕ} (f : Fin k → Fin l) (a : Cell k) (b : Cell l) : Bool :=
  (a.val % 2 == 1 && b.val == 2 * fN f (a.val / 2) + 1) ||
    (b.val % 2 == 0 && a.val == 2 * regDualN f (b.val / 2))

/-- Per-pair check for `bordOfSing`. -/
def bordB (k l : ℕ) : Bool :=
  (allMono k l).all fun f =>
    isBordismB (bordOfSing f) &&
    (allFin fun j => bordOfSing f (sCell j) (sCell (f j))) &&
    (allFin fun i => bordOfSing f (rCell (regDual f i)) (rCell i)) &&
    (allFin fun a => allFin fun b => generatingB (bordOfSing f) a b == sliceB f a b)

theorem bord_table : ∀ k < 4, ∀ l < 4, bordB k l = true := by decide +kernel

/-- Relational composition of Boolean relations. -/
def relComp {k l p : ℕ} (R : Rel k l) (S : Rel l p) : Rel k p :=
  fun a c => anyFin fun b => R a b && S b c

/-- Per-triple check: `bordOfSing f ; bordOfSing g = bordOfSing (g ∘ f)`. -/
def compBordB (k l p : ℕ) : Bool :=
  (allMono k l).all fun f => (allMono l p).all fun g =>
    allFin fun a => allFin fun c => relComp (bordOfSing f) (bordOfSing g) a c == bordOfSing (g ∘ f) a c

theorem comp_bord_table : ∀ k < 4, ∀ l < 4, ∀ p < 4, compBordB k l p = true := by decide +kernel

theorem bordOfSing_spec {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3) {f : Fin k → Fin l}
    (hf : Monotone f) :
    IsBordism (bordOfSing f) ∧ (∀ j, bordOfSing f (sCell j) (sCell (f j)) = true) ∧
      (∀ i, bordOfSing f (rCell (regDual f i)) (rCell i) = true) ∧
      ∀ a b, generatingB (bordOfSing f) a b = sliceB f a b := by
  have h := bord_table k (by omega) l (by omega)
  simp only [bordB, List.all_eq_true, Bool.and_eq_true, allFin_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h f (mem_allMono.2 hf)
  exact ⟨isBordism_of_isBordismB h1, h2, h3, h4⟩

/-- **One-level classification** (`k, l ≤ 3`): open bordisms `T̊_k ⇸ T̊_l` are exactly the
relations `bordOfSing f` for monotone `f`, and `f` is determined by the bordism. -/
theorem bordism_iff {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3) (R : Rel k l) :
    IsBordism R ↔ ∃ f : Fin k → Fin l, Monotone f ∧ R = bordOfSing f := by
  constructor
  · intro hR
    choose f hf _ using hR.singFun
    refine ⟨f, ?_, eq_bordOfSing hR f hf⟩
    intro x y hxy
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hxy with rfl | hxy'
    · exact lt_irrefl _ hlt
    exact hR.bimono (sCell x) (sCell y) (sCell (f y)) (sCell (f x))
      (by simp [sCell]; exact hxy') (by simp [sCell]; exact hlt) (hf x) (hf y)
  · rintro ⟨f, hf, rfl⟩
    exact (bordOfSing_spec hk hl hf).1

end Diagram.Theory.Comparison
