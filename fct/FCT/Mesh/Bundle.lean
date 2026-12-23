module

public import FCT.Mesh.Interval
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Constructions
import Mathlib.Tactic.IntervalCases

/-!
# Families of 1-meshes and 1-mesh bundles

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700): App. B, Def B.6 and Def B.10
(formal entrance paths and entrance path posets), Term 4.20 (fiber 1-framing bounds), Term 4.29
(singular and regular strata), Def 4.19 and Def 4.30 (constructible 1-mesh bundles) and
Term 4.23 (open and closed bundles); `docs/ReferenceResults.md` row DD14.

## Encoding

A stratification of a space `X` is recorded by its characteristic function `τ : X → I`, whose
nonempty fibres are the strata.  A *formal entrance path* `r → s` means that the closure of the
stratum `r` meets `s` (`ClosureMeets`), and the arrows of the entrance path poset are its
reflexive-transitive closure (`Entr`).  Entrance arrows go from generic to special, as in
`docs/Conventions.md` §4.

A family of 1-meshes over `(B, σ)` is identified with its realization in `B × ℝ` (DD Rmk 4.25).
It is given stratumwise, in the form that DD Obs 4.28 (trivialization over base strata) shows
any family has.  Over a base stratum `s` the fibres have
* framing bounds `lo b ≤ hi b`, continuous on the stratum;
* a fixed end type: `loClosed s`, `hiClosed s`;
* `ncut s` cut points `cut s 0 b < ⋯ < cut s (ncut s - 1) b`, each continuous on the stratum,
  with every closed end cut.
The total stratification is then determined.  Its strata are the sheets over the base strata,
indexed by `(s, k)` where `k` is the height in the fibre: the cut `i` has height `2 i + 1`, and
the open interval just below it has height `2 i` (`MeshFamily.tot`).  Odd heights are singular
and even heights are regular (Term 4.29).

## Main declarations

* `FCT.Mesh.ClosureMeets`, `FCT.Mesh.Entr`: formal entrance paths and the entrance path
  (pre)order.
* `FCT.Mesh.MeshFamily σ`: a family of 1-meshes over `(B, σ)`; `MeshFamily.fib b : Mesh1` is the
  fibre 1-mesh, with `fib_cut` and `fib_supp`.
* `MeshFamily.total`, `MeshFamily.tot`: the total space and its total stratification.
  **`MeshFamily.tot_eq_sing_iff`** identifies the singular strata with the cut sheets.
* **`MeshFamily.IsBundle`**: constructible 1-mesh bundles (Def 4.19, Def 4.30), with
  constructibility stated as a lifting condition.  The framing bounds are continuous, and every
  formal entrance arrow `r → s` of the base lifts uniquely from each singular stratum over `r` to a
  stratum over `s`, which is singular.
* `MeshFamily.IsClosedBundle`, `MeshFamily.IsOpenBundle`: Term 4.23.
* `MeshFamily.const σ M` and **`MeshFamily.isBundle_const`**: the trivial family with fibre `M`
  is a 1-mesh bundle over any base.  Each cut sheet is closed, so its formal entrance paths keep
  their height, and they lift stratum by stratum.  So the definition is not vacuous.
* Checks:
  * `Tests.not_isBundle_evaporate`, a pinching boundary.  The closed upper end of the fibres
    over `b ≠ 0` converges to the open upper end of the fibre over `0`, so its sheet has no lift.
  * `Tests.not_isBundle_tear`, a tearing section.  A cut over `ℝ² \ {0}` has a different limit
    along each ray into the origin, so its closure meets both a singular and a regular stratum
    over the origin.
  Both families have constant, hence continuous, framing bounds.  They are rejected by
  constructibility alone.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-! ### Formal entrance paths -/

section Entrance

variable {X : Type*} [TopologicalSpace X] {I : Type*}

/-- A formal entrance path from the stratum `r` to the stratum `s` (DD Def B.6):
the closure of `r` meets `s`. -/
def ClosureMeets (τ : X → I) (r s : I) : Prop :=
  (closure (τ ⁻¹' {r}) ∩ τ ⁻¹' {s}).Nonempty

/-- Arrows of the entrance path (pre)order: chains of formal entrance paths. -/
def Entr (τ : X → I) : I → I → Prop := Relation.ReflTransGen (ClosureMeets τ)

/-- If no formal entrance path leaves `t` except to itself, then `t` only reaches itself. -/
lemma Entr.eq_of_closureMeets {τ : X → I} {t u : I} (h : Entr τ t u)
    (ht : ∀ v, ClosureMeets τ t v → v = t) : u = t := by
  induction h with
  | refl => rfl
  | tail _ hvw ih => subst ih; exact ht _ hvw

lemma closureMeets_of_mem_closure {τ : X → I} {x : X} {r : I}
    (hx : x ∈ closure (τ ⁻¹' {r})) : ClosureMeets τ r (τ x) := ⟨x, hx, rfl⟩

end Entrance

/-! ### Families of 1-meshes -/

variable {B : Type*} [TopologicalSpace B] {S : Type*}

/-- A family of 1-meshes over a stratified space `(B, σ)` (compare DD Def 4.19), realized in
`B × ℝ` and given stratumwise: over each base stratum the end types and the number of cuts are
fixed, and the framing bounds and the sorted cuts vary continuously. -/
structure MeshFamily (σ : B → S) where
  /-- The lower framing bound `γ⁻`. -/
  lo : B → ℝ
  /-- The upper framing bound `γ⁺`. -/
  hi : B → ℝ
  /-- The lower end of the fibres over a stratum is closed. -/
  loClosed : S → Prop
  /-- The upper end of the fibres over a stratum is closed. -/
  hiClosed : S → Prop
  /-- The number of cuts in the fibres over a stratum. -/
  ncut : S → ℕ
  /-- The `i`-th cut, from below, over a stratum. -/
  cut : S → ℕ → B → ℝ
  lo_le_hi : ∀ b, lo b ≤ hi b
  closed_of_eq : ∀ b, lo b = hi b → loClosed (σ b) ∧ hiClosed (σ b)
  cut_lt : ∀ b {i j}, i < j → j < ncut (σ b) → cut (σ b) i b < cut (σ b) j b
  cut_mem : ∀ b {i}, i < ncut (σ b) →
    (lo b < cut (σ b) i b ∨ (loClosed (σ b) ∧ cut (σ b) i b = lo b)) ∧
    (cut (σ b) i b < hi b ∨ (hiClosed (σ b) ∧ cut (σ b) i b = hi b))
  lo_cut : ∀ b, loClosed (σ b) → 0 < ncut (σ b) ∧ cut (σ b) 0 b = lo b
  hi_cut : ∀ b, hiClosed (σ b) → 0 < ncut (σ b) ∧ cut (σ b) (ncut (σ b) - 1) b = hi b
  continuousOn_lo : ∀ s, ContinuousOn lo (σ ⁻¹' {s})
  continuousOn_hi : ∀ s, ContinuousOn hi (σ ⁻¹' {s})
  continuousOn_cut : ∀ s i, i < ncut s → ContinuousOn (cut s i) (σ ⁻¹' {s})

namespace MeshFamily

variable {σ : B → S} (F : MeshFamily σ)

/-- The support of the fibre over `b`. -/
def supp (b : B) : Set ℝ :=
  {y | (F.lo b < y ∨ (F.loClosed (σ b) ∧ y = F.lo b)) ∧
    (y < F.hi b ∨ (F.hiClosed (σ b) ∧ y = F.hi b))}

/-- The cut points of the fibre over `b`. -/
def cutSet (b : B) : Finset ℝ :=
  (Finset.range (F.ncut (σ b))).image fun i ↦ F.cut (σ b) i b

lemma mem_cutSet {b : B} {y : ℝ} : y ∈ F.cutSet b ↔ ∃ i < F.ncut (σ b), F.cut (σ b) i b = y := by
  simp [cutSet]

lemma cut_injective {b : B} {i j : ℕ} (hi : i < F.ncut (σ b)) (hj : j < F.ncut (σ b))
    (h : F.cut (σ b) i b = F.cut (σ b) j b) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (F.cut_lt b hij hj).ne
  · rfl
  · exact absurd h (F.cut_lt b hij hi).ne'

lemma cut_le {b : B} {i j : ℕ} (hij : i ≤ j) (hj : j < F.ncut (σ b)) :
    F.cut (σ b) i b ≤ F.cut (σ b) j b := by
  rcases hij.lt_or_eq with h | rfl
  · exact (F.cut_lt b h hj).le
  · exact le_rfl

lemma lo_le_of_mem {b : B} {y : ℝ} (hy : y ∈ F.supp b) : F.lo b ≤ y := by
  rcases hy.1 with h | ⟨-, rfl⟩
  exacts [h.le, le_rfl]

lemma le_hi_of_mem {b : B} {y : ℝ} (hy : y ∈ F.supp b) : y ≤ F.hi b := by
  rcases hy.2 with h | ⟨-, rfl⟩
  exacts [h.le, le_rfl]

/-- The fibre over `b` is a 1-mesh (DD Def 4.7). -/
def fib (b : B) : Mesh1 where
  supp := F.supp b
  cut := F.cutSet b
  ordConnected := by
    refine ⟨fun x hx y hy z hz ↦ ⟨?_, ?_⟩⟩
    · rcases hx.1 with h | h
      · exact Or.inl (h.trans_le hz.1)
      · rcases hz.1.lt_or_eq with h' | rfl
        · exact Or.inl (h.2 ▸ h')
        · exact Or.inr h
    · rcases hy.2 with h | h
      · exact Or.inl (hz.2.trans_lt h)
      · rcases hz.2.lt_or_eq with h' | rfl
        · exact Or.inl (h.2 ▸ h')
        · exact Or.inr h
  nonempty := by
    rcases (F.lo_le_hi b).lt_or_eq with h | h
    · exact ⟨(F.lo b + F.hi b) / 2, Or.inl (by linarith), Or.inl (by linarith)⟩
    · obtain ⟨h₁, h₂⟩ := F.closed_of_eq b h
      exact ⟨F.lo b, Or.inr ⟨h₁, rfl⟩, Or.inr ⟨h₂, h⟩⟩
  bddBelow := ⟨F.lo b, fun _ hy ↦ F.lo_le_of_mem hy⟩
  bddAbove := ⟨F.hi b, fun _ hy ↦ F.le_hi_of_mem hy⟩
  cut_subset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hy
    exact F.cut_mem b hi
  isLeast_mem x hx := by
    have hxlo : x = F.lo b := by
      rcases hx.1.1 with h | ⟨-, h⟩
      · have hmid : (F.lo b + x) / 2 ∈ F.supp b :=
          ⟨Or.inl (by linarith), Or.inl (by linarith [F.le_hi_of_mem hx.1])⟩
        linarith [hx.2 hmid]
      · exact h
    rcases hx.1.1 with h | ⟨hc, -⟩
    · exact absurd hxlo h.ne'
    · obtain ⟨hpos, hcut⟩ := F.lo_cut b hc
      exact F.mem_cutSet.2 ⟨0, hpos, hcut.trans hxlo.symm⟩
  isGreatest_mem x hx := by
    have hxhi : x = F.hi b := by
      rcases hx.1.2 with h | ⟨-, h⟩
      · have hmid : (x + F.hi b) / 2 ∈ F.supp b :=
          ⟨Or.inl (by linarith [F.lo_le_of_mem hx.1]), Or.inl (by linarith)⟩
        linarith [hx.2 hmid]
      · exact h
    rcases hx.1.2 with h | ⟨hc, -⟩
    · exact absurd hxhi h.ne
    · obtain ⟨hpos, hcut⟩ := F.hi_cut b hc
      exact F.mem_cutSet.2 ⟨_, Nat.sub_lt hpos one_pos, hcut.trans hxhi.symm⟩

@[simp] lemma fib_supp (b : B) : (F.fib b).supp = F.supp b := rfl

@[simp] lemma fib_cut (b : B) : (F.fib b).cut = F.cutSet b := rfl

/-! ### The total stratification -/

/-- The total space, the realization of the family. -/
def total : Set (B × ℝ) := {p | p.2 ∈ F.supp p.1}

/-- The number of cuts below `y` in the fibre over `b`. -/
def below (b : B) (y : ℝ) : ℕ :=
  ((Finset.range (F.ncut (σ b))).filter fun i ↦ F.cut (σ b) i b < y).card

open Classical in
/-- The height of `y` in the fibre over `b`: the cut `i` has height `2 i + 1`, and the open
interval just below it has height `2 i`. -/
def height (b : B) (y : ℝ) : ℕ := 2 * F.below b y + if y ∈ F.cutSet b then 1 else 0

/-- The total stratification: a point lies in the sheet `(σ b, height)`. -/
def tot (p : F.total) : S × ℕ := (σ p.1.1, F.height p.1.1 p.1.2)

lemma below_cut {b : B} {i : ℕ} (hi : i < F.ncut (σ b)) : F.below b (F.cut (σ b) i b) = i := by
  have : (Finset.range (F.ncut (σ b))).filter (fun j ↦ F.cut (σ b) j b < F.cut (σ b) i b) =
      Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hlt⟩
      by_contra h
      exact (F.cut_le (not_lt.1 h) hj).not_gt hlt
    · intro hj
      exact ⟨hj.trans hi, F.cut_lt b hj hi⟩
  rw [below, this, Finset.card_range]

/-- **Singular sheets are cut sheets.**  A point is in the singular stratum `(s, 2 i + 1)` exactly
when it is the `i`-th cut over a point of the base stratum `s`. -/
theorem height_eq_odd_iff {b : B} {y : ℝ} {i : ℕ} :
    F.height b y = 2 * i + 1 ↔ i < F.ncut (σ b) ∧ y = F.cut (σ b) i b := by
  constructor
  · intro h
    by_cases hy : y ∈ F.cutSet b
    · obtain ⟨j, hj, rfl⟩ := F.mem_cutSet.1 hy
      simp only [height, hy, ite_true, F.below_cut hj] at h
      obtain rfl : j = i := by omega
      exact ⟨hj, rfl⟩
    · simp only [height, hy, ite_false] at h
      omega
  · rintro ⟨hi, rfl⟩
    simp [height, F.below_cut hi, F.mem_cutSet.2 ⟨i, hi, rfl⟩]

lemma tot_eq_sing_iff {p : F.total} {s : S} {i : ℕ} :
    F.tot p = (s, 2 * i + 1) ↔ σ p.1.1 = s ∧ i < F.ncut s ∧ p.1.2 = F.cut s i p.1.1 := by
  simp only [tot, Prod.mk.injEq, height_eq_odd_iff]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

lemma height_even_of_notMem {b : B} {y : ℝ} (hy : y ∉ F.cutSet b) :
    F.height b y = 2 * F.below b y := by
  simp [height, hy]

/-- Singular strata: odd heights below `2 * ncut + 1` (Term 4.29). -/
def IsSing (t : S × ℕ) : Prop := ∃ i < F.ncut t.1, t.2 = 2 * i + 1

lemma isSing_tot_iff (p : F.total) : F.IsSing (F.tot p) ↔ p.1.2 ∈ F.cutSet p.1.1 := by
  constructor
  · rintro ⟨i, hi, h⟩
    have := (F.height_eq_odd_iff (b := p.1.1) (y := p.1.2)).1 h
    exact F.mem_cutSet.2 ⟨i, this.1, this.2.symm⟩
  · intro hy
    obtain ⟨i, hi, hiy⟩ := F.mem_cutSet.1 hy
    exact ⟨i, hi, F.height_eq_odd_iff.2 ⟨hi, hiy.symm⟩⟩

/-! ### 1-mesh bundles -/

/-- **Constructible 1-mesh bundles** (DD Def 4.19, Def 4.30), in lifting form.
1. *Continuity*: the framing bounds are continuous.
2. *Constructibility*: for every arrow `r → s` of the entrance path poset of the base and every
   singular stratum `t` over `r`, there is exactly one stratum `u` over `s` with an arrow
   `t → u` in the entrance path poset of the total stratification, and it is singular. -/
structure IsBundle : Prop where
  continuous_lo : Continuous F.lo
  continuous_hi : Continuous F.hi
  constructible : ∀ r s, Entr σ r s → ∀ p : F.total, σ p.1.1 = r → F.IsSing (F.tot p) →
    ∃ u : S × ℕ, (u.1 = s ∧ Entr F.tot (F.tot p) u ∧ F.IsSing u) ∧
      ∀ v : S × ℕ, v.1 = s → Entr F.tot (F.tot p) v → v = u

/-- A closed 1-mesh bundle: all fibres are closed (Term 4.23). -/
def IsClosedBundle : Prop := F.IsBundle ∧ ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)

/-- An open 1-mesh bundle: all fibres are open (Term 4.23). -/
def IsOpenBundle : Prop := F.IsBundle ∧ ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)

end MeshFamily

/-! ### The trivial bundle -/

namespace Mesh1

variable (M : Mesh1)

/-- The `i`-th cut point of a 1-mesh, from below (`0` past the last). -/
def cutAt (i : ℕ) : ℝ := if h : i < M.cut.card then M.cut.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma cutAt_mem {i : ℕ} (hi : i < M.cut.card) : M.cutAt i ∈ M.cut := by
  simp only [cutAt, hi, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem _ _ _

lemma cutAt_lt {i j : ℕ} (hij : i < j) (hj : j < M.cut.card) : M.cutAt i < M.cutAt j := by
  simp only [cutAt, hij.trans hj, hj, ↓reduceDIte]
  exact (M.cut.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)

lemma cutAt_zero (h : M.lo ∈ M.supp) : 0 < M.cut.card ∧ M.cutAt 0 = M.lo := by
  have hc : M.lo ∈ M.cut := M.lo_mem_cut_iff.2 h
  have hpos : 0 < M.cut.card := Finset.card_pos.2 ⟨_, hc⟩
  refine ⟨hpos, ?_⟩
  simp only [cutAt, hpos, ↓reduceDIte]
  rw [Finset.orderEmbOfFin_zero rfl hpos]
  exact le_antisymm (Finset.min'_le _ _ hc) (Finset.le_min' _ _ _ fun y hy ↦ M.lo_le (M.cut_subset hy))

lemma cutAt_last (h : M.hi ∈ M.supp) :
    0 < M.cut.card ∧ M.cutAt (M.cut.card - 1) = M.hi := by
  have hc : M.hi ∈ M.cut := M.hi_mem_cut_iff.2 h
  have hpos : 0 < M.cut.card := Finset.card_pos.2 ⟨_, hc⟩
  refine ⟨hpos, ?_⟩
  simp only [cutAt, Nat.sub_lt hpos one_pos, ↓reduceDIte]
  rw [Finset.orderEmbOfFin_last rfl hpos]
  exact le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ M.le_hi (M.cut_subset hy)) (Finset.le_max' _ _ hc)

end Mesh1

namespace MeshFamily

/-- The trivial family with fibre `M` over `(B, σ)`. -/
def const (σ : B → S) (M : Mesh1) : MeshFamily σ where
  lo _ := M.lo
  hi _ := M.hi
  loClosed _ := M.lo ∈ M.supp
  hiClosed _ := M.hi ∈ M.supp
  ncut _ := M.cut.card
  cut _ i _ := M.cutAt i
  lo_le_hi _ := M.lo_le_hi
  closed_of_eq _ h := by
    obtain ⟨hs, -, -⟩ := M.supp_eq_of_lo_eq_hi h
    exact ⟨hs ▸ rfl, by rw [hs, ← h]; rfl⟩
  cut_lt _ _ _ hij hj := M.cutAt_lt hij hj
  cut_mem _ _ hi := by
    obtain ⟨h₁, h₂⟩ := M.mem_supp_iff.1 (M.cut_subset (M.cutAt_mem hi))
    exact ⟨h₁.imp_right fun h ↦ ⟨h.2, h.1⟩, h₂.imp_right fun h ↦ ⟨h.2, h.1⟩⟩
  lo_cut _ h := M.cutAt_zero h
  hi_cut _ h := M.cutAt_last h
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

variable {σ : B → S}

/-- **The trivial family is a 1-mesh bundle**, over any base. -/
theorem isBundle_const (M : Mesh1) : (const σ M).IsBundle := by
  set F := const σ M
  -- the sheet of a cut is closed and keeps its height
  have hstep : ∀ (p : F.total) (i : ℕ), F.tot p = (σ p.1.1, 2 * i + 1) → ∀ v,
      ClosureMeets F.tot (F.tot p) v → v.2 = 2 * i + 1 ∧ ClosureMeets σ (σ p.1.1) v.1 := by
    rintro p i hpi v ⟨q, hq, rfl⟩
    have hi : i < M.cut.card := (F.tot_eq_sing_iff.1 hpi).2.1
    rw [hpi] at hq
    have hsub : ((↑) : F.total → B × ℝ) '' (F.tot ⁻¹' {(σ p.1.1, 2 * i + 1)}) ⊆
        (σ ⁻¹' {σ p.1.1}) ×ˢ {M.cutAt i} := by
      rintro _ ⟨q', hq', rfl⟩
      obtain ⟨h₁, -, h₂⟩ := F.tot_eq_sing_iff.1 hq'
      exact ⟨h₁, h₂⟩
    have hcl := closure_mono hsub (closure_subtype.1 hq)
    rw [closure_prod_eq, closure_singleton] at hcl
    refine ⟨?_, closureMeets_of_mem_closure hcl.1⟩
    exact (F.height_eq_odd_iff.2 ⟨hi, hcl.2⟩)
  constructor
  · exact continuous_const
  · exact continuous_const
  · intro r s hrs p hp hsing
    obtain ⟨i, hi, hpi⟩ := hsing
    have hpi' : F.tot p = (σ p.1.1, 2 * i + 1) := Prod.ext rfl hpi
    have hmem : ∀ b : B, (b, M.cutAt i) ∈ F.total := fun b ↦ F.cut_mem b hi
    refine ⟨(s, 2 * i + 1), ⟨rfl, ?_, ⟨i, hi, rfl⟩⟩, ?_⟩
    · -- lift the chain of formal entrance paths stratum by stratum
      rw [hpi', hp]
      induction hrs with
      | refl => exact .refl
      | tail _ hab ih =>
        obtain ⟨b, hb, rfl⟩ := hab
        refine ih.tail ⟨⟨(b, M.cutAt i), hmem b⟩, ?_, ?_⟩
        · rw [closure_subtype]
          refine map_mem_closure (f := fun b ↦ (b, M.cutAt i)) (continuous_id.prodMk
            continuous_const) hb fun b' hb' ↦ ⟨⟨(b', M.cutAt i), hmem b'⟩, ?_, rfl⟩
          exact F.tot_eq_sing_iff.2 ⟨hb', hi, rfl⟩
        · exact F.tot_eq_sing_iff.2 ⟨rfl, hi, rfl⟩
    · -- every arrow out of a singular sheet stays at its height
      intro v hv hpv
      have key : ∀ w, Entr F.tot (F.tot p) w → w.2 = 2 * i + 1 := by
        intro w hw
        induction hw with
        | refl => exact hpi
        | tail _ hab ih =>
          obtain ⟨q, hq, -⟩ := id hab
          obtain ⟨p', hp'⟩ : (F.tot ⁻¹' {_}).Nonempty := by
            by_contra hne
            rw [Set.not_nonempty_iff_eq_empty] at hne
            rw [hne, closure_empty] at hq
            exact hq
          rw [mem_preimage, mem_singleton_iff] at hp'
          have hp'' : F.tot p' = (σ p'.1.1, 2 * i + 1) := Prod.ext rfl (hp'.symm ▸ ih)
          exact (hstep p' i hp'' _ (hp' ▸ hab)).1
      exact Prod.ext hv (key v hpv)

end MeshFamily

/-! ### Checks: families rejected by constructibility -/

namespace Tests

open MeshFamily

/-- Over `ℝ` stratified by `{0}` and its complement, fibres `[0, 1]` cut at both ends, except
that over `0` the fibre is `[0, 1)`: the closed upper end pinches out to an open end. -/
def evaporate : MeshFamily (fun b : ℝ ↦ b = 0) where
  lo _ := 0
  hi _ := 1
  loClosed _ := True
  hiClosed s := ¬ s
  ncut s := @ite _ s (Classical.propDecidable s) 1 2
  cut _ i _ := i
  lo_le_hi _ := zero_le_one
  closed_of_eq _ h := absurd h zero_ne_one
  cut_lt _ _ _ hij _ := by exact_mod_cast hij
  cut_mem b i hi := by
    by_cases hb : b = 0
    · simp [hb] at hi
      obtain rfl : i = 0 := by omega
      simp
    · simp [hb] at hi
      interval_cases i <;> simp [hb]
  lo_cut b _ := by by_cases hb : b = 0 <;> simp [hb]
  hi_cut b h := by
    have hb : ¬ b = 0 := h
    simp [hb]
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut _ _ _ := continuousOn_const

/-- **A pinching boundary is not constructible**: the upper end sheet over `b ≠ 0` has no lift
of the formal entrance path into the stratum `{0}`. -/
theorem not_isBundle_evaporate : ¬ evaporate.IsBundle := by
  intro h
  have hpt : ((1, 1) : ℝ × ℝ) ∈ evaporate.total :=
    ⟨Or.inl (by norm_num [evaporate]), Or.inr ⟨by simp [evaporate], rfl⟩⟩
  set p : evaporate.total := ⟨(1, 1), hpt⟩
  -- the sheet of `p` is closed in the total space
  have hsheet : ∀ q : evaporate.total, evaporate.tot q = evaporate.tot p ↔
      q.1.1 ≠ 0 ∧ q.1.2 = 1 := by
    intro q
    have hp : evaporate.tot p = (False, 2 * 1 + 1) :=
      evaporate.tot_eq_sing_iff.2 ⟨by simp [p], by simp [evaporate], by simp [p, evaporate]⟩
    rw [hp, evaporate.tot_eq_sing_iff]
    simp only [evaporate, eq_iff_iff, iff_false, Nat.cast_one]
    constructor
    · rintro ⟨h₁, -, h₂⟩; exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩; exact ⟨h₁, by simp, h₂⟩
  have hclosed : ∀ v, ClosureMeets evaporate.tot (evaporate.tot p) v → v = evaporate.tot p := by
    rintro v ⟨q, hq, rfl⟩
    rw [closure_subtype] at hq
    have hsub : ((↑) : evaporate.total → ℝ × ℝ) '' (evaporate.tot ⁻¹' {evaporate.tot p}) ⊆
        {x : ℝ × ℝ | x.2 = 1} := by
      rintro _ ⟨q', hq', rfl⟩
      exact ((hsheet q').1 hq').2
    have hq1 : q.1.2 = 1 :=
      closure_minimal hsub (isClosed_eq continuous_snd continuous_const) hq
    refine (hsheet q).2 ⟨fun h0 ↦ ?_, hq1⟩
    have := q.2.2
    rw [hq1] at this
    rcases this with h' | ⟨h', -⟩
    · exact lt_irrefl _ h'
    · exact h' (by simpa using h0)
  have hentr : Entr (fun b : ℝ ↦ b = 0) False True := by
    refine Relation.ReflTransGen.single ⟨0, ?_, by simp⟩
    have : (fun b : ℝ ↦ b = 0) ⁻¹' {False} = {0}ᶜ := by ext b; simp
    rw [this, closure_compl, interior_singleton, compl_empty]
    exact mem_univ _
  obtain ⟨u, ⟨hu, hpu, -⟩, -⟩ := h.constructible False True hentr p (by simp [p])
    ((evaporate.isSing_tot_iff p).2 (evaporate.mem_cutSet.2 ⟨1, by simp [p, evaporate],
      by simp [p, evaporate]⟩))
  have := hpu.eq_of_closureMeets hclosed
  subst this
  simp [tot, p] at hu

/-- The tearing section: the direction cosine `x / ‖(x, y)‖∞` of a point of the punctured plane. -/
def tearCut (b : ℝ × ℝ) : ℝ := b.1 / max |b.1| |b.2|

lemma abs_tearCut_le (b : ℝ × ℝ) : |tearCut b| ≤ 1 := by
  rw [tearCut, abs_div]
  rcases (le_max_left |b.1| |b.2|).lt_or_eq with h | h
  · rw [abs_of_nonneg ((abs_nonneg _).trans h.le)]
    exact div_le_one_of_le₀ (le_max_left _ _) ((abs_nonneg _).trans h.le)
  · rw [← h, abs_abs]
    exact div_self_le_one _

/-- Over `ℝ²` stratified by the origin and its complement, fibres `[-2, 2]` cut at both ends and
at the tearing section, which is `0` over the origin. -/
def tear : MeshFamily (fun b : ℝ × ℝ ↦ b = 0) where
  lo _ := -2
  hi _ := 2
  loClosed _ := True
  hiClosed _ := True
  ncut _ := 3
  cut _ i b := if i = 0 then -2 else if i = 1 then tearCut b else 2
  lo_le_hi _ := by norm_num
  closed_of_eq _ h := by norm_num at h
  cut_lt b i j hij hj := by
    have := abs_le.1 (abs_tearCut_le b)
    interval_cases j <;> interval_cases i <;> simp <;> linarith
  cut_mem b i hi := by
    have := abs_le.1 (abs_tearCut_le b)
    interval_cases i
    · simp
    · exact ⟨Or.inl (by simp; linarith), Or.inl (by simp; linarith)⟩
    · simp
  lo_cut _ _ := by simp
  hi_cut _ _ := by simp
  continuousOn_lo _ := continuousOn_const
  continuousOn_hi _ := continuousOn_const
  continuousOn_cut s i _ := by
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]; exact continuousOn_const
    by_cases hi1 : i = 1
    · simp only [hi1, ite_true]
      by_cases hs : s
      · -- over the origin the stratum is a point
        refine Set.Subsingleton.continuousOn (fun x hx y hy ↦ ?_) _
        have hx' : x = 0 := by simpa [hs] using hx
        have hy' : y = 0 := by simpa [hs] using hy
        rw [hx', hy']
      · refine ContinuousOn.div continuousOn_fst
          (continuous_fst.abs.max continuous_snd.abs).continuousOn fun b hb ↦ ?_
        have hb0 : b ≠ 0 := by simpa [hs] using hb
        intro h
        apply hb0
        have h1 : |b.1| = 0 := le_antisymm (h ▸ le_max_left _ _) (abs_nonneg _)
        have h2 : |b.2| = 0 := le_antisymm (h ▸ le_max_right _ _) (abs_nonneg _)
        exact Prod.ext (abs_eq_zero.1 h1) (abs_eq_zero.1 h2)
    · simp only [hi0, hi1, ite_false]; exact continuousOn_const

/-- **A tearing section is not constructible**: the closure of the cut sheet over the punctured
plane meets both the singular stratum `0` and a regular stratum over the origin. -/
theorem not_isBundle_tear : ¬ tear.IsBundle := by
  intro h
  -- the sheet of the tearing section
  have hsheet : ∀ q : tear.total, tear.tot q = (False, 2 * 1 + 1) ↔
      q.1.1 ≠ 0 ∧ q.1.2 = tearCut q.1.1 := by
    intro q
    rw [tear.tot_eq_sing_iff]
    simp [tear]
  have hmem : ∀ x : ℝ × ℝ, (x, tearCut x) ∈ tear.total := fun x ↦ by
    have := abs_le.1 (abs_tearCut_le x)
    exact ⟨Or.inl (by simp only [tear]; linarith), Or.inl (by simp only [tear]; linarith)⟩
  have hmem' : ∀ y : ℝ, |y| ≤ 1 → (((0 : ℝ × ℝ), y)) ∈ tear.total := fun y hy ↦ by
    have := abs_le.1 hy
    exact ⟨Or.inl (by simp only [tear]; linarith), Or.inl (by simp only [tear]; linarith)⟩
  -- points of the closure of the sheet
  have hclos : ∀ (a : ℝ × ℝ) (y : ℝ) (hy : |y| ≤ 1), (∀ t : ℝ, 0 < t → tearCut (t • a) = y) →
      a ≠ 0 → (⟨(0, y), hmem' y hy⟩ : tear.total) ∈
        closure (tear.tot ⁻¹' {(False, 2 * 1 + 1)}) := by
    intro a y hy ha ha0
    rw [closure_subtype]
    refine mem_closure_of_tendsto (f := fun t : ℝ ↦ (t • a, y)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ (t • a, y)) (𝓝 0) (𝓝 ((0 : ℝ) • a, y)) :=
        ((continuous_id.smul continuous_const).prodMk continuous_const).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine ⟨⟨(t • a, y), ha t ht ▸ hmem _⟩, ?_, rfl⟩
      refine (hsheet _).2 ⟨fun h0 ↦ ha0 ?_, (ha t ht).symm⟩
      rw [← inv_smul_smul₀ ht.ne' a]
      exact (congrArg (t⁻¹ • ·) h0).trans (smul_zero _)
  have hentr : Entr (fun b : ℝ × ℝ ↦ b = 0) False True := by
    refine Relation.ReflTransGen.single ⟨0, ?_, by simp⟩
    refine mem_closure_of_tendsto (f := fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).tendsto _
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht.ne']
  set p : tear.total := ⟨((1, 0), tearCut (1, 0)), hmem _⟩
  have hp : tear.tot p = (False, 2 * 1 + 1) := (hsheet p).2 ⟨by simp [p], rfl⟩
  obtain ⟨u, -, huniq⟩ := h.constructible False True hentr p (by simp [p])
    ⟨1, by simp [tear], by rw [hp]⟩
  -- two lifts over the origin
  set q₁ : tear.total := ⟨(0, 0), hmem' 0 (by simp)⟩
  set q₂ : tear.total := ⟨(0, 1 / 2), hmem' (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)⟩
  have h₁ : Entr tear.tot (tear.tot p) (tear.tot q₁) := by
    rw [hp]
    refine Relation.ReflTransGen.single (closureMeets_of_mem_closure (hclos (0, 1) 0 (by simp)
      (fun t ht ↦ by simp [tearCut]) (by simp)))
  have h₂ : Entr tear.tot (tear.tot p) (tear.tot q₂) := by
    rw [hp]
    refine Relation.ReflTransGen.single (closureMeets_of_mem_closure (hclos (1 / 2, 1) (1 / 2)
      (by rw [abs_of_pos (by norm_num)]; norm_num) (fun t ht ↦ ?_) (by simp)))
    simp only [tearCut, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [abs_of_pos (by positivity), abs_of_pos ht, max_eq_right (by linarith)]
    field_simp
  have e₁ := huniq _ (by simp [tot, q₁]) h₁
  have e₂ := huniq _ (by simp [tot, q₂]) h₂
  have hq₁ : tear.tot q₁ = (True, 2 * 1 + 1) :=
    tear.tot_eq_sing_iff.2 ⟨by simp [q₁], by simp [tear], by simp [q₁, tear, tearCut]⟩
  have := (tear.tot_eq_sing_iff.1 (e₂.trans (e₁.symm.trans hq₁))).2.2
  simp [q₂, tear, tearCut] at this

end Tests

end FCT.Mesh
