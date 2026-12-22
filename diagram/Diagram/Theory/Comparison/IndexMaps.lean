module

public import Diagram.Theory.Comparison.Enumerate

/-!
# Singular and regular index maps (DD Lemma 2.1.53, HRV Wraith duality)

A length-`n` open zigzag has singular heights `Fin n` and regular heights `Fin (n + 1)`
(`docs/Conventions.md` §4). A zigzag map / open 1-truss bordism with `n` source and `m` target
singular heights is determined by its **singular map** `f : Fin n → Fin m` (monotone) and,
equivalently, by its **regular map** `Fin (m + 1) → Fin (n + 1)` (monotone, endpoint-preserving,
pointing backwards).

* `regDual f` is HRV's formula (`papers/2205.08952/arxiv.tex:499–502`):
  `i ↦ min ({j ∈ n | f j ≥ i} ∪ {n})`. (RV `1902.03831` prints `max`, a typo: see note 07 §2.1.)
* `singDual g` recovers the singular map: `j ↦ #{i ∈ 1..m | g i ≤ j}`.

Checked by kernel evaluation on **all** monotone maps with `n, m ≤ 3` (and all composable pairs
with `n, m, k ≤ 3`):

* `regDual_spec`: `regDual f` is monotone and endpoint-preserving, and `singDual (regDual f) = f`
  (so `regDual` is injective on monotone maps);
* `regDual_surjective`: every monotone endpoint-preserving `g` is `regDual f` for a monotone `f`;
* `regDual_comp`, `regDual_id`: contravariant functoriality, i.e. `Δ₊ ≃ Δ₌ᵒᵖ` on these sizes;
* `card_table`: the counts of monotone singular maps, endpoint-preserving regular maps and *all*
  monotone regular maps (the larger class of Heidemann-style regular maps, which need not preserve
  endpoints), for each pair of sizes.
-/

@[expose] public section

namespace Diagram.Theory.Comparison

/-- HRV's Wraith dual: the regular map of the singular map `f`,
`i ↦ min ({j | f j ≥ i} ∪ {n})`. -/
def regDual {n m : ℕ} (f : Fin n → Fin m) (i : Fin (m + 1)) : Fin (n + 1) :=
  match firstFin (fun j => decide (i.val ≤ (f j).val)) with
  | some j => j.castSucc
  | none => Fin.last n

/-- The singular map of a regular map `g : Fin (m + 1) → Fin (n + 1)`:
`j ↦ #{i ∈ 1..m | g i ≤ j}`. Valued in `Fin (m + 1)`; for monotone endpoint-preserving `g`
the value is `< m` (see `regDual_surjective`). -/
def singDual {n m : ℕ} (g : Fin (m + 1) → Fin (n + 1)) (j : Fin n) : Fin (m + 1) :=
  ⟨countFin (fun i : Fin m => decide (g i.succ ≤ j.castSucc)), Nat.lt_succ_of_le (countFin_le _)⟩

/-- Endpoint preservation for a regular map. -/
def epB {n m : ℕ} (g : Fin (m + 1) → Fin (n + 1)) : Bool :=
  g 0 == 0 && g (Fin.last m) == Fin.last n

/-- Monotone endpoint-preserving maps `Fin (m + 1) → Fin (n + 1)` (HRV's `Δ₌`). -/
def allEp (m n : ℕ) : List (Fin (m + 1) → Fin (n + 1)) := (allMono (m + 1) (n + 1)).filter epB

/-! ### The tables -/

/-- Per-pair check: duality in both directions. -/
def dualityB (n m : ℕ) : Bool :=
  (allMono n m).all (fun f => monoB (regDual f) && epB (regDual f) &&
      allFin fun j => singDual (regDual f) j == (f j).castSucc) &&
  (allEp m n).all (fun g => (allMono n m).any fun f => funEqB (regDual f) g)

/-- Per-triple check: `regDual (g ∘ f) = regDual f ∘ regDual g`. -/
def compB (n m k : ℕ) : Bool :=
  (allMono n m).all fun f => (allMono m k).all fun g =>
    funEqB (regDual (g ∘ f)) (regDual f ∘ regDual g)

theorem duality_table : ∀ n < 4, ∀ m < 4, dualityB n m = true := by decide +kernel

theorem comp_table : ∀ n < 4, ∀ m < 4, ∀ k < 4, compB n m k = true := by decide +kernel

theorem id_table : ∀ n < 4, funEqB (regDual (id : Fin n → Fin n)) id = true := by decide +kernel

/-- Sizes: `(n, m, #monotone Fin n → Fin m, #endpoint-preserving Fin (m+1) → Fin (n+1),
#all monotone Fin (m+1) → Fin (n+1))`. The third and fourth columns agree (the duality); the
fifth (`C(n+m+1, m+1)`) is strictly larger whenever `n > 0`. -/
def cardTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 4).flatMap fun n => (List.range 4).map fun m =>
    (n, m, (allMono n m).length, (allEp m n).length, (allMono (m + 1) (n + 1)).length)

theorem card_table : cardTable =
    [(0, 0, 1, 1, 1), (0, 1, 1, 1, 1), (0, 2, 1, 1, 1), (0, 3, 1, 1, 1),
     (1, 0, 0, 0, 2), (1, 1, 1, 1, 3), (1, 2, 2, 2, 4), (1, 3, 3, 3, 5),
     (2, 0, 0, 0, 3), (2, 1, 1, 1, 6), (2, 2, 3, 3, 10), (2, 3, 6, 6, 15),
     (3, 0, 0, 0, 4), (3, 1, 1, 1, 10), (3, 2, 4, 4, 20), (3, 3, 10, 10, 35)] := by
  decide +kernel

/-! ### Transfer to `Prop` -/

theorem epB_iff {n m : ℕ} (g : Fin (m + 1) → Fin (n + 1)) :
    epB g = true ↔ g 0 = 0 ∧ g (Fin.last m) = Fin.last n := by
  simp [epB]

/-- On all sizes `n, m ≤ 3`: the regular map of a monotone singular map is monotone and
endpoint-preserving, and the singular map is recovered from it. -/
theorem regDual_spec {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {f : Fin n → Fin m}
    (hf : Monotone f) :
    Monotone (regDual f) ∧ regDual f 0 = 0 ∧ regDual f (Fin.last m) = Fin.last n ∧
      ∀ j, singDual (regDual f) j = (f j).castSucc := by
  have h := duality_table n (by omega) m (by omega)
  simp only [dualityB, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 f (mem_allMono.2 hf)
  simp only [monoB_iff, epB_iff, allFin_iff, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩

theorem regDual_injective {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {f f' : Fin n → Fin m}
    (hf : Monotone f) (hf' : Monotone f') (h : regDual f = regDual f') : f = f' := by
  funext j
  have e := (regDual_spec hn hm hf).2.2.2 j
  rw [h, (regDual_spec hn hm hf').2.2.2 j] at e
  exact (Fin.castSucc_injective _ e).symm

/-- On all sizes `n, m ≤ 3`: every monotone endpoint-preserving regular map is the regular
map of a monotone singular map. -/
theorem regDual_surjective {n m : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) {g : Fin (m + 1) → Fin (n + 1)}
    (hg : Monotone g) (h0 : g 0 = 0) (hl : g (Fin.last m) = Fin.last n) :
    ∃ f : Fin n → Fin m, Monotone f ∧ regDual f = g := by
  have h := duality_table n (by omega) m (by omega)
  simp only [dualityB, Bool.and_eq_true, List.all_eq_true] at h
  have hmem : g ∈ allEp m n := by
    simp only [allEp, List.mem_filter, mem_allMono]
    exact ⟨hg, (epB_iff g).2 ⟨h0, hl⟩⟩
  obtain ⟨f, hfm, hfe⟩ := List.any_eq_true.1 (h.2 g hmem)
  exact ⟨f, mem_allMono.1 hfm, (funEqB_iff _ _).1 hfe⟩

theorem regDual_comp {n m k : ℕ} (hn : n ≤ 3) (hm : m ≤ 3) (hk : k ≤ 3)
    {f : Fin n → Fin m} {g : Fin m → Fin k} (hf : Monotone f) (hg : Monotone g) :
    regDual (g ∘ f) = regDual f ∘ regDual g := by
  have h := comp_table n (by omega) m (by omega) k (by omega)
  simp only [compB, List.all_eq_true] at h
  exact (funEqB_iff _ _).1 (h f (mem_allMono.2 hf) g (mem_allMono.2 hg))

theorem regDual_id {n : ℕ} (hn : n ≤ 3) : regDual (id : Fin n → Fin n) = id :=
  (funEqB_iff _ _).1 (id_table n (by omega))

end Diagram.Theory.Comparison
