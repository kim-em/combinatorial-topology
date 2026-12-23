module

public import FCT.ManifoldDiagram.OpenStar
public import FCT.Realization.BundleIsoOpen
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import FCT.Truss.Determination
public import FCT.Geometry.LocalBrace

/-!
# Fibres of open stars (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2)

The open star of a sheet `x'` of a 1-mesh family `F` (the points whose sheet lies below `x'`)
meets each fibre over the base star in an open interval between two cuts.  This file proves that
from the bordism axioms of the entrance path truss bundle (DD arXiv:2112.14700, Def. 2.40, Constr
4.74), and identifies the open star with the band of `F` over the open star of the base.

* **`IsBordism.rel_of_between`**: for a bordism `R`, the elements related to a fixed `b` form a
  frame interval (from bimonotonicity).
* **`MeshFamily.exists_starHeights`**: for an open family with an entrance path truss bundle and
  `s ≤ fproj x'`, the sheets over `s` below `x'` are exactly those of heights `2a, …, 2a + 2c`,
  with `a + c ≤ ncut s`.  Their ends are regular, since singular sheets are faces of their
  neighbours.
* `MeshFamily.starBand x'`: the band data of the open star, `0` off the base star.
* **`MeshFamily.fpos_le_iff_band`**: a point lies in the open star of `x'` iff its base point lies
  in the open star of `fproj x'` and its height is in the band, that is, it lies strictly between
  `bandLo` and `bandHi`.  **`starSet_eq_band`** restates this as an equality of sets, and
  **`image_starSet`**: the open star projects onto the open star of the base.
* **`eventually_bandLo_lt`**, **`eventually_lt_bandHi`**: on the base star the band bounds are
  upper resp. lower semicontinuous (the open star is open).  They are not continuous in general:
  over a point stratum, a cut that is not the limit of any cut of a neighbouring stratum bounds
  the open star there, while over the neighbouring stratum the bound is a lower cut.  So the open
  star itself need not be a band with continuous bounds, and it is shrunk instead.
* **`exists_continuous_between`**: on a normal paracompact space a continuous function fits
  strictly between an upper semicontinuous function and a pointwise larger lower semicontinuous
  one (Katětov–Tong form, via partitions of unity).
* `bandIn`, `bandTop`: the lowest and highest cut of a band (its bounds if it has none).
  **`le_of_le_of_isSing`**: singular sheets above a singular sheet of the open star, over the base
  star, lie in the open star (constructibility).  **`limit_mem_starHeights`**: limits of cuts of
  the open star are cuts of the open star.  Hence **`eventually_lt_bandIn`** and
  **`eventually_bandTop_lt`**: the extreme cuts are lower resp. upper semicontinuous.
* **`exists_shrink`**, **`exists_shrinkData`**: continuous bounds `lo' < hi'` over the base star,
  strictly between the band bounds and the extreme cuts, with a given point of the open star
  between them.
* `ShrinkData`, **`MeshFamily.shrink E`**: the shrunk open star, the open family over the base
  star between `lo'` and `hi'` with the cuts of the band; `shrinkIncl` (an embedding,
  `isEmbedding_shrinkIncl`) into `F`, shifting heights by `2 a` (**`tot_shrinkIncl`**).
* **`hasSingularLimits_shrink`**, **`isBundle_shrink`**, **`isOpenBundle_shrink`**: the shrunk
  open star is an open 1-mesh bundle with singular limits.
* `shrinkSheet` (the sheet of `F` containing a sheet of the shrunk star), and
  **`shrinkSheet_le_iff`**: it reflects the entrance path order, by singular determination of
  bordisms (DD Lemma 2.51) applied to the restriction of `F`'s bordisms to the bands.  Hence
  **`shrinkFPosIso : FPos (shrink E).tot ≃o Set.Iic x'`**, and **`entrIso_shrink`**: the
  entrance path bundle of the shrunk star is `(F.entrBundleGen hE).restrict x'` (one level of the
  local brace, `Bundle.restrict`) over `starFPosIso`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace FCT

namespace Truss

namespace IsBordism

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S} {R : T → S → Prop}

/-- **Preimages of a bordism are frame intervals**: if `a₁ ≺ a ≺ a₂`, both ends are related to
`b`, and `a` is related to something, then `a` is related to `b`. -/
theorem rel_of_between (h : IsBordism X Y R) {a₁ a a₂ : T} {b : S} (h₁ : X.FLT a₁ a)
    (h₂ : X.FLT a a₂) (hR₁ : R a₁ b) (hR₂ : R a₂ b) (ha : ∃ b', R a b') : R a b := by
  obtain ⟨b', hb'⟩ := ha
  let := Y.frame
  rcases lt_trichotomy b b' with hlt | rfl | hlt
  · exact (h.bimono h₂ hlt hb' hR₂).elim
  · exact hb'
  · exact (h.bimono h₁ hlt hR₁ hb').elim

end IsBordism

end Truss

namespace Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]

/-! ### Sheets below a sheet, over a lower base stratum -/

section Heights

lemma fibStr_dim_eq_zero {x : FPos σ} {a : F.Fib x} (h : ht a % 2 = 1) :
    (F.fibStr x).dim a = 0 := by
  simp only [fibStr_dim, show ¬ ht a % 2 = 0 by omega, ↓reduceIte]

lemma fibStr_dim_eq_one {x : FPos σ} {a : F.Fib x} (h : ht a % 2 = 0) :
    (F.fibStr x).dim a = 1 := by
  simp only [fibStr_dim, h, ↓reduceIte]

/-- The sheet of height `k` over `x` in an open family. -/
abbrev Fib.mkO (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (x : FPos σ) {k : ℕ}
    (hk : k ≤ 2 * F.ncut x.1) : F.Fib x :=
  Fib.mk (k := k) x (by rw [(minH_maxH_of_open hO x).1]; omega)
    (by rw [(minH_maxH_of_open hO x).2]; omega)

variable (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
include hO


lemma ht_le_of_open {x : FPos σ} (e : F.Fib x) :
    ht e ≤ 2 * F.ncut x.1 := by
  have := (ht_mem e).2
  rwa [(minH_maxH_of_open hO x).2] at this

include hE

/-- Every sheet over `x` with a lower neighbour is below some sheet over `y ≥ x`. -/
lemma exists_le_of_pos {x y : FPos σ} (hxy : x ≤ y) (a : F.Fib x) (ha : 0 < ht a) :
    ∃ b : F.Fib y, a.1 ≤ b.1 := by
  have hb := hE hxy
  rcases Nat.even_or_odd (ht a) with he | ho
  · -- the singular lower neighbour
    have hk : ht a - 1 ≤ 2 * F.ncut x.1 := by have := ht_le_of_open hO a; omega
    let a' : F.Fib x := Fib.mkO hO x hk
    have ha' : (F.fibStr x).dim a' = 0 :=
      fibStr_dim_eq_zero (by simp only [a', ht_mk]; obtain ⟨m, hm⟩ := he; omega)
    obtain ⟨b, -, hab⟩ := hb.sing_exists a' ha'
    refine ⟨b, le_trans ?_ hab⟩
    change a ≤ a'
    rw [Fib.le_iff]
    simp only [a', ht_mk]
    obtain ⟨m, hm⟩ := he
    unfold FibRel
    omega
  · obtain ⟨b, -, hab⟩ := hb.sing_exists a
      (fibStr_dim_eq_zero (by obtain ⟨m, hm⟩ := ho; omega))
    exact ⟨b, hab⟩

/-- Some sheet over `x ≤ y` lies below a given sheet over `y`. -/
lemma exists_le_of_le {x y : FPos σ} (hxy : x ≤ y) (b : F.Fib y) : ∃ a : F.Fib x, a.1 ≤ b.1 := by
  have hb := hE hxy
  -- a regular sheet below `b`
  obtain ⟨b₀, hb₀, hb₀b⟩ : ∃ b₀ : F.Fib y, (F.fibStr y).dim b₀ = 1 ∧ b₀ ≤ b := by
    rcases Nat.even_or_odd (ht b) with he | ho
    · exact ⟨b, fibStr_dim_eq_one (by obtain ⟨m, hm⟩ := he; omega), le_rfl⟩
    · have hk : ht b - 1 ≤ 2 * F.ncut y.1 := by have := ht_le_of_open hO b; omega
      refine ⟨Fib.mkO hO y hk, ?_, ?_⟩
      · exact fibStr_dim_eq_one (by simp only [ht_mk]; obtain ⟨m, hm⟩ := ho; omega)
      · rw [Fib.le_iff]; simp only [ht_mk]; obtain ⟨m, hm⟩ := ho; unfold FibRel; omega
  obtain ⟨a, -, hab⟩ := hb.reg_exists b₀ hb₀
  exact ⟨a, le_trans hab hb₀b⟩

/-- **The sheets below a sheet form an even-ended interval of heights.**  For an open family
with an entrance path truss bundle, `x ≤ y` and a sheet `b` over `y`, the sheets over `x` below
`b` are those of heights `2 a, …, 2 a + 2 c`, with `a + c ≤ ncut x`. -/
theorem exists_starHeights {x y : FPos σ} (hxy : x ≤ y) (b : F.Fib y) :
    ∃ a c : ℕ, a + c ≤ F.ncut x.1 ∧
      ∀ e : F.Fib x, e.1 ≤ b.1 ↔ 2 * a ≤ ht e ∧ ht e ≤ 2 * a + 2 * c := by
  classical
  have hb := hE hxy
  let N := 2 * F.ncut x.1
  let P : ℕ → Prop := fun k => ∃ e : F.Fib x, ht e = k ∧ e.1 ≤ b.1
  have hP : ∃ k, P k := by
    obtain ⟨a, ha⟩ := exists_le_of_le hO hE hxy b
    exact ⟨_, a, rfl, ha⟩
  have hPN : ∀ k, P k → k ≤ N := fun k ⟨e, he, _⟩ => he ▸ ht_le_of_open hO e
  obtain ⟨m, M, hm, hM, hbd⟩ : ∃ m M, P m ∧ P M ∧ ∀ k, P k → m ≤ k ∧ k ≤ M :=
    ⟨Nat.find hP, Nat.findGreatest P N, Nat.find_spec hP,
      Nat.findGreatest_spec (hPN _ (Nat.find_spec hP)) (Nat.find_spec hP),
      fun k hk => ⟨Nat.find_min' hP hk, Nat.le_findGreatest (hPN k hk) hk⟩⟩
  have hmM : m ≤ M := (hbd m hm).2
  have hMN : M ≤ N := hPN M hM
  -- closure under faces
  have hface : ∀ e e' : F.Fib x, e ≤ e' → e'.1 ≤ b.1 → e.1 ≤ b.1 := fun e e' h h' => le_trans h h'
  -- the ends are even
  have hmeven : m % 2 = 0 := by
    by_contra hodd
    obtain ⟨e, he, heb⟩ := hm
    have hk : m - 1 ≤ N := by omega
    let e' : F.Fib x := Fib.mkO hO x hk
    have : P (m - 1) := ⟨e', by simp [e'], hface e' e (by
      rw [Fib.le_iff]; simp only [e', ht_mk, he]; unfold FibRel; omega) heb⟩
    have := (hbd _ this).1
    omega
  have hMeven : M % 2 = 0 := by
    by_contra hodd
    obtain ⟨e, he, heb⟩ := hM
    have hk : M + 1 ≤ N := by omega
    let e' : F.Fib x := Fib.mkO hO x hk
    have : P (M + 1) := ⟨e', by simp [e'], hface e' e (by
      rw [Fib.le_iff]; simp only [e', ht_mk, he]; unfold FibRel; omega) heb⟩
    have := (hbd _ this).2
    omega
  refine ⟨m / 2, (M - m) / 2, by omega, fun e => ⟨fun he => ?_, fun ⟨h₁, h₂⟩ => ?_⟩⟩
  · have := hbd _ ⟨e, rfl, he⟩
    omega
  · obtain ⟨e₁, he₁, he₁b⟩ := hm
    obtain ⟨e₂, he₂, he₂b⟩ := hM
    rcases (show ht e = m ∨ ht e = M ∨ (m < ht e ∧ ht e < M) by omega) with h | h | ⟨h₃, h₄⟩
    · rwa [show e = e₁ from ht_injective (h.trans he₁.symm)]
    · rwa [show e = e₂ from ht_injective (h.trans he₂.symm)]
    · obtain ⟨b', hb'⟩ := exists_le_of_pos hO hE hxy e (by omega)
      have := hb.rel_of_between (a₁ := e₁) (a₂ := e₂) (b := b)
        (show ht e₁ < ht e by omega) (show ht e < ht e₂ by omega) he₁b he₂b
        ⟨b', hb'⟩
      exact this

end Heights

/-! ### Band bounds and heights -/

section BandHeights

omit [Fact (IsEntrAntisymm σ)]

variable (D : F.BandData) (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
include hO

/-- In an open family, a point of the fibre lies above the lower band bound iff its height is at
least `2 a`. -/
lemma bandLo_lt_iff {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    bandLo D b < y ↔ 2 * D.a (σ b) ≤ F.height b y := by
  have hle := D.le (σ b)
  unfold bandLo
  split_ifs with h
  · rw [h]
    exact ⟨fun _ => Nat.zero_le _, fun _ => hy.1.resolve_right fun h' => (hO b).1 h'.1⟩
  · rw [← not_le, le_cut_iff_height (by omega)]
    omega

/-- In an open family, a point of the fibre lies below the upper band bound iff its height is at
most `2 a + 2 c`. -/
lemma lt_bandHi_iff {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    y < bandHi D b ↔ F.height b y ≤ 2 * D.a (σ b) + 2 * D.c (σ b) := by
  have hle := D.le (σ b)
  unfold bandHi
  split_ifs with h
  · have := height_le_two_ncut (F := F) b y
    exact ⟨fun _ => by omega, fun _ => hy.2.resolve_right fun h' => (hO b).2 h'.1⟩
  · rw [← not_le, cut_le_iff_height (by omega)]
    omega

end BandHeights

/-! ### The band of an open star -/

section Star

variable (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot)
include hO hE

/-- The sheet `x'` as an element of its fibre. -/
abbrev Fib.self : F.Fib (F.fproj x') := ⟨x', rfl⟩

open Classical in
/-- The index of the first cut of the open star of `x'` over the base stratum `t`, `0` off the
base star. -/
def starA (t : FPos σ) : ℕ :=
  if h : t ≤ F.fproj x' then (exists_starHeights hO hE h (Fib.self x')).choose else 0

open Classical in
/-- The number of cuts of the open star of `x'` over the base stratum `t`, `0` off the base star.
-/
def starC (t : FPos σ) : ℕ :=
  if h : t ≤ F.fproj x' then (exists_starHeights hO hE h (Fib.self x')).choose_spec.choose else 0

lemma starA_add_starC_le (t : FPos σ) : starA hO hE x' t + starC hO hE x' t ≤ F.ncut t.1 := by
  unfold starA starC
  split_ifs with h
  · exact (exists_starHeights hO hE h (Fib.self x')).choose_spec.choose_spec.1
  · omega

lemma le_iff_starHeights {t : FPos σ} (ht : t ≤ F.fproj x') (e : F.Fib t) :
    e.1 ≤ x' ↔ 2 * starA hO hE x' t ≤ MeshFamily.ht e ∧
      MeshFamily.ht e ≤ 2 * starA hO hE x' t + 2 * starC hO hE x' t := by
  unfold starA starC
  split_ifs
  exact (exists_starHeights hO hE ht (Fib.self x')).choose_spec.choose_spec.2 e

open Classical in
/-- **The band data of the open star of `x'`**: over each base stratum below `fproj x'`, the first
cut and the number of cuts whose sheets lie below `x'`. -/
def starBand : F.BandData where
  a s := if h : (σ ⁻¹' {s}).Nonempty then starA hO hE x' ⟨s, h⟩ else 0
  c s := if h : (σ ⁻¹' {s}).Nonempty then starC hO hE x' ⟨s, h⟩ else 0
  le s := by
    split_ifs with h
    · exact starA_add_starC_le hO hE x' ⟨s, h⟩
    · omega

lemma starBand_a (b : B) : (starBand hO hE x').a (σ b) = starA hO hE x' (FPos.of σ b) := by
  simp only [starBand]
  split_ifs with h
  · rfl
  · exact absurd ⟨b, rfl⟩ h

lemma starBand_c (b : B) : (starBand hO hE x').c (σ b) = starC hO hE x' (FPos.of σ b) := by
  simp only [starBand]
  split_ifs with h
  · rfl
  · exact absurd ⟨b, rfl⟩ h

omit hO hE in
lemma fproj_of (p : F.total) : F.fproj (FPos.of F.tot p) = FPos.of σ p.1.1 := rfl

/-- **The open star in heights**: a point lies in the open star of `x'` iff its base point lies in
the open star of `fproj x'` and its height lies in the band. -/
theorem fpos_le_iff_height (p : F.total) :
    FPos.of F.tot p ≤ x' ↔ FPos.of σ p.1.1 ≤ F.fproj x' ∧
      2 * (starBand hO hE x').a (σ p.1.1) ≤ F.height p.1.1 p.1.2 ∧
      F.height p.1.1 p.1.2 ≤ 2 * (starBand hO hE x').a (σ p.1.1) +
        2 * (starBand hO hE x').c (σ p.1.1) := by
  rw [starBand_a, starBand_c]
  constructor
  · intro h
    have hb : FPos.of σ p.1.1 ≤ F.fproj x' := (fproj_of p).symm.trans_le (F.fproj.monotone h)
    exact ⟨hb, (le_iff_starHeights hO hE x' hb (⟨FPos.of F.tot p, rfl⟩ : F.Fib _)).1 h⟩
  · rintro ⟨hb, h⟩
    exact (le_iff_starHeights hO hE x' hb (⟨FPos.of F.tot p, rfl⟩ : F.Fib _)).2 h

/-- **The open star is the band over the open star of the base.** -/
theorem fpos_le_iff_band (p : F.total) :
    FPos.of F.tot p ≤ x' ↔ FPos.of σ p.1.1 ≤ F.fproj x' ∧
      p.1.2 ∈ Ioo (bandLo (starBand hO hE x') p.1.1) (bandHi (starBand hO hE x') p.1.1) := by
  rw [fpos_le_iff_height, mem_Ioo, bandLo_lt_iff _ hO p.2, lt_bandHi_iff _ hO p.2]

theorem starSet_eq_band :
    starSet x' = {p : F.total | p.1.1 ∈ starSet (F.fproj x') ∧
      p.1.2 ∈ Ioo (bandLo (starBand hO hE x') p.1.1) (bandHi (starBand hO hE x') p.1.1)} :=
  Set.ext fun p => fpos_le_iff_band hO hE x' p

/-- **The open star projects onto the open star of the base.** -/
theorem image_starSet :
    (fun p : F.total => p.1.1) '' starSet x' = starSet (F.fproj x') := by
  ext b
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((fpos_le_iff_band hO hE x' p).1 hp).1
  · intro hb
    set D := starBand hO hE x'
    have hlt := bandLo_lt_bandHi D hO b
    set y := (bandLo D b + bandHi D b) / 2
    have hy : y ∈ Ioo (bandLo D b) (bandHi D b) := ⟨by simp only [y]; linarith,
      by simp only [y]; linarith⟩
    have hyF : y ∈ F.supp b := band_supp_subset D hO b ((mem_supp_band D hO).2 hy)
    exact ⟨⟨(b, y), hyF⟩, (fpos_le_iff_band hO hE x' _).2 ⟨hb, hy⟩, rfl⟩

/-! ### Semicontinuity of the band bounds -/

omit hE [Fact (IsEntrAntisymm σ)] in
/-- The total space of an open family with continuous framing bounds is open. -/
lemma isOpen_total (hlo : Continuous F.lo) (hhi : Continuous F.hi) : IsOpen F.total := by
  have e : F.total = {q : B × ℝ | F.lo q.1 < q.2} ∩ {q | q.2 < F.hi q.1} := by
    ext q
    change q.2 ∈ F.supp q.1 ↔ _
    refine ⟨fun h => ⟨h.1.resolve_right fun h' => (hO q.1).1 h'.1,
      h.2.resolve_right fun h' => (hO q.1).2 h'.1⟩, fun h => ⟨Or.inl h.1, Or.inl h.2⟩⟩
  rw [e]
  exact (isOpen_lt (hlo.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hhi.comp continuous_fst))

/-- **Band membership is locally constant from the base**: a height strictly inside the band
over a point of the base star stays inside the band over nearby points. -/
theorem eventually_mem_band (hfin : (range F.tot).Finite) (hlo : Continuous F.lo)
    (hhi : Continuous F.hi) {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ}
    (hy : y ∈ Ioo (bandLo (starBand hO hE x') b₀) (bandHi (starBand hO hE x') b₀)) :
    ∀ᶠ b in 𝓝 b₀, y ∈ Ioo (bandLo (starBand hO hE x') b) (bandHi (starBand hO hE x') b) := by
  set D := starBand hO hE x'
  have hyF : y ∈ F.supp b₀ := band_supp_subset D hO b₀ ((mem_supp_band D hO).2 hy)
  let p₀ : F.total := ⟨(b₀, y), hyF⟩
  have hp₀ : p₀ ∈ starSet x' := (fpos_le_iff_band hO hE x' p₀).2 ⟨hb₀, hy⟩
  have hW : IsOpen (((↑) : F.total → B × ℝ) '' starSet x') :=
    (isOpen_total hO hlo hhi).isOpenMap_subtypeVal _ (isOpen_starSet hfin x')
  have hc : Continuous fun b : B => (b, y) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨p₀, hp₀, rfl⟩)] with b hb
  obtain ⟨q, hq, hqb⟩ := hb
  have := ((fpos_le_iff_band hO hE x' q).1 hq).2
  rwa [hqb] at this

/-- **The lower band bound is upper semicontinuous** on the base star. -/
theorem eventually_bandLo_lt (hfin : (range F.tot).Finite) (hlo : Continuous F.lo)
    (hhi : Continuous F.hi) {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ}
    (hy : bandLo (starBand hO hE x') b₀ < y) :
    ∀ᶠ b in 𝓝 b₀, bandLo (starBand hO hE x') b < y := by
  set D := starBand hO hE x'
  have hlt := bandLo_lt_bandHi D hO b₀
  set y' := (bandLo D b₀ + min y (bandHi D b₀)) / 2
  have h₁ : bandLo D b₀ < y' := by simp only [y']; linarith [lt_min hy hlt]
  have h₂ : y' < min y (bandHi D b₀) := by simp only [y']; linarith [lt_min hy hlt]
  filter_upwards [eventually_mem_band hO hE x' hfin hlo hhi hb₀
    ⟨h₁, h₂.trans_le (min_le_right _ _)⟩] with b hb
  exact hb.1.trans (h₂.trans_le (min_le_left _ _))

/-- **The upper band bound is lower semicontinuous** on the base star. -/
theorem eventually_lt_bandHi (hfin : (range F.tot).Finite) (hlo : Continuous F.lo)
    (hhi : Continuous F.hi) {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ}
    (hy : y < bandHi (starBand hO hE x') b₀) :
    ∀ᶠ b in 𝓝 b₀, y < bandHi (starBand hO hE x') b := by
  set D := starBand hO hE x'
  have hlt := bandLo_lt_bandHi D hO b₀
  set y' := (max y (bandLo D b₀) + bandHi D b₀) / 2
  have h₁ : max y (bandLo D b₀) < y' := by simp only [y']; linarith [max_lt hy hlt]
  have h₂ : y' < bandHi D b₀ := by simp only [y']; linarith [max_lt hy hlt]
  filter_upwards [eventually_mem_band hO hE x' hfin hlo hhi hb₀
    ⟨(le_max_right _ _).trans_lt h₁, h₂⟩] with b hb
  exact ((le_max_left _ _).trans_lt h₁).trans hb.2

/-! ### The inner bounds of a band: its extreme cuts -/

lemma starBand_a_eq (t : FPos σ) : (starBand hO hE x').a t.1 = starA hO hE x' t := by
  simp only [starBand]
  split_ifs with h
  · rfl
  · exact absurd t.2 h

lemma starBand_c_eq (t : FPos σ) : (starBand hO hE x').c t.1 = starC hO hE x' t := by
  simp only [starBand]
  split_ifs with h
  · rfl
  · exact absurd t.2 h

end Star

section Inner

omit [Fact (IsEntrAntisymm σ)]

variable (D : F.BandData)

/-- The lowest cut of a band, or its upper bound if it has no cuts. -/
def bandIn (b : B) : ℝ := if D.c (σ b) = 0 then bandHi D b else F.cut (σ b) (D.a (σ b)) b

/-- The highest cut of a band, or its lower bound if it has no cuts. -/
def bandTop (b : B) : ℝ :=
  if D.c (σ b) = 0 then bandLo D b else F.cut (σ b) (D.a (σ b) + D.c (σ b) - 1) b

variable (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
include hO

lemma bandLo_lt_bandIn (b : B) : bandLo D b < bandIn D b := by
  have := D.le (σ b)
  unfold bandIn
  split_ifs with h
  · exact bandLo_lt_bandHi D hO b
  · exact bandLo_lt_cut D hO le_rfl (by omega)

lemma bandIn_le_bandHi (b : B) : bandIn D b ≤ bandHi D b := by
  unfold bandIn
  split_ifs with h
  · exact le_rfl
  · exact (cut_lt_bandHi D hO (by omega)).le

lemma bandLo_le_bandTop (b : B) : bandLo D b ≤ bandTop D b := by
  have := D.le (σ b)
  unfold bandTop
  split_ifs with h
  · exact le_rfl
  · exact (bandLo_lt_cut D hO (by omega) (by omega)).le

lemma bandTop_lt_bandHi (b : B) : bandTop D b < bandHi D b := by
  unfold bandTop
  split_ifs with h
  · exact bandLo_lt_bandHi D hO b
  · exact cut_lt_bandHi D hO (by omega)

omit hO in
/-- The cuts of a band lie between its inner bounds. -/
lemma bandIn_le_cut {b : B} {j : ℕ} (h₁ : D.a (σ b) ≤ j) (h₂ : j < D.a (σ b) + D.c (σ b)) :
    bandIn D b ≤ F.cut (σ b) j b := by
  have := D.le (σ b)
  simp only [bandIn, show D.c (σ b) ≠ 0 by omega, ↓reduceIte]
  exact F.cut_le h₁ (by omega)

omit hO in
lemma cut_le_bandTop {b : B} {j : ℕ} (h₁ : D.a (σ b) ≤ j) (h₂ : j < D.a (σ b) + D.c (σ b)) :
    F.cut (σ b) j b ≤ bandTop D b := by
  have := D.le (σ b)
  simp only [bandTop, show D.c (σ b) ≠ 0 by omega, ↓reduceIte]
  exact F.cut_le (by omega) (by omega)

end Inner

section StarInner

variable (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle)

include hB in
/-- **Singular sheets above a singular sheet of the open star stay in it** (over the base star):
both enter a unique sheet over the base stratum of `x'`, by constructibility. -/
theorem le_of_le_of_isSing {u w : FPos F.tot} (hu : F.IsSing u.1) (hux : u ≤ x') (huw : u ≤ w)
    (hw : F.IsSing w.1) (hwx : F.fproj w ≤ F.fproj x') : w ≤ x' := by
  obtain ⟨p, hp⟩ := u.2
  obtain ⟨p', hp'⟩ := w.2
  have hp : F.tot p = u.1 := hp
  have hp' : F.tot p' = w.1 := hp'
  have hux' : Entr σ u.1.1 x'.1.1 := F.fproj.monotone hux
  obtain ⟨U, -, hU⟩ := hB.constructible _ _ hux' p (congrArg Prod.fst hp) (hp ▸ hu)
  obtain ⟨V, ⟨hV, hwV, -⟩, -⟩ := hB.constructible _ _ hwx p' (congrArg Prod.fst hp') (hp' ▸ hw)
  have h₁ : x'.1 = U := hU _ rfl (hp ▸ hux)
  have h₂ : V = U := hU _ hV (hp ▸ (show Entr F.tot u.1 w.1 from huw).trans (hp' ▸ hwV))
  change Entr F.tot w.1 x'.1
  rw [h₁, ← h₂, ← hp']
  exact hwV

variable (hL : F.HasSingularLimits) (hfin : (range F.tot).Finite) (hfinσ : (range σ).Finite)

/-- The sheet of a cut, over a base stratum, as an element of the entrance path poset. -/
abbrev cutSheet (t : FPos σ) {i : ℕ} (hi : i < F.ncut t.1) : F.Fib t :=
  Fib.mkO hO t (k := 2 * i + 1) (by omega)

include hE hB in
/-- **Limits of cuts of the band are cuts of the band**: if the cut `i` over `s` is a cut of the
open star and tends to the cut `j` over `σ b₀`, then the cut `j` is a cut of the open star. -/
theorem limit_mem_starHeights {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {s : S}
    (hcl : b₀ ∈ closure (σ ⁻¹' {s})) {i : ℕ} (hi : i < F.ncut s)
    (hin : 2 * (starBand hO hE x').a s ≤ 2 * i + 1 ∧
      2 * i + 1 ≤ 2 * (starBand hO hE x').a s + 2 * (starBand hO hE x').c s)
    {j : ℕ} (hj : j < F.ncut (σ b₀))
    (hlim : Tendsto (F.cut s i) (𝓝[σ ⁻¹' {s}] b₀) (𝓝 (F.cut (σ b₀) j b₀))) :
    2 * (starBand hO hE x').a (σ b₀) ≤ 2 * j + 1 ∧
      2 * j + 1 ≤ 2 * (starBand hO hE x').a (σ b₀) + 2 * (starBand hO hE x').c (σ b₀) := by
  have hne : (σ ⁻¹' {s}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  let t : FPos σ := ⟨s, hne⟩
  have ht : t ≤ FPos.of σ b₀ := Relation.ReflTransGen.single ⟨b₀, hcl, rfl⟩
  have htx := ht.trans hb₀
  let u := cutSheet hO t hi
  let w := cutSheet hO (FPos.of σ b₀) hj
  have hux : u.1 ≤ x' := by
    rw [le_iff_starHeights hO hE x' htx, ← starBand_c_eq hO hE x' t,
      ← starBand_a_eq hO hE x' t]
    exact hin
  have huw : u.1 ≤ w.1 := by
    refine Relation.ReflTransGen.single ⟨⟨(b₀, F.cut (σ b₀) j b₀), F.cut_mem b₀ hj⟩, ?_, ?_⟩
    · have : NeBot (𝓝[σ ⁻¹' {s}] b₀) := mem_closure_iff_nhdsWithin_neBot.1 hcl
      rw [closure_subtype]
      refine mem_closure_of_tendsto
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : σ x = s)
      refine ⟨⟨(x, F.cut s i x), hx ▸ F.cut_mem x (hx ▸ hi)⟩, ?_, rfl⟩
      exact F.tot_eq_sing_iff.2 ⟨hx, hi, rfl⟩
    · exact F.tot_eq_sing_iff.2 ⟨rfl, hj, rfl⟩
  have hwx : w.1 ≤ x' :=
    le_of_le_of_isSing x' hB ⟨i, hi, rfl⟩ hux huw ⟨j, hj, rfl⟩ (by rw [w.2]; exact hb₀)
  have := (le_iff_starHeights hO hE x' hb₀ w).1 hwx
  rw [starBand_a, starBand_c]
  exact this

include hE hB hL hfin hfinσ in
/-- **The lowest cut of the open star is lower semicontinuous** on the base star: its cuts tend to
cuts of the open star (singular limits and constructibility), and the upper bound is lower
semicontinuous where there are no cuts. -/
theorem eventually_lt_bandIn (hlo : Continuous F.lo) (hhi : Continuous F.hi) {b₀ : B}
    (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ} (hy : y < bandIn (starBand hO hE x') b₀) :
    ∀ᶠ b in 𝓝 b₀, y < bandIn (starBand hO hE x') b := by
  set D := starBand hO hE x' with hD
  have key : ∀ s ∈ range σ, ∀ᶠ b in 𝓝 b₀, b ∈ σ ⁻¹' {s} → y < bandIn D b := by
    intro s _
    rw [← eventually_nhdsWithin_iff]
    by_cases hcl : b₀ ∈ closure (σ ⁻¹' {s})
    · by_cases hc : D.c s = 0
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_bandHi hO hE x' hfin hlo hhi hb₀
          (hy.trans_le (bandIn_le_bandHi D hO b₀))), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandIn, hbs, hc, ↓reduceIte]
        exact hb
      · have hle := D.le s
        have hi : D.a s < F.ncut s := by omega
        obtain ⟨j, hj, hlim⟩ := hL s _ hi b₀ hcl
        have hin := limit_mem_starHeights hO hE x' hB hb₀ hcl hi (by rw [← hD]; omega) hj hlim
        rw [← hD] at hin
        have hlt : y < F.cut (σ b₀) j b₀ :=
          hy.trans_le (bandIn_le_cut D (by omega) (by omega))
        filter_upwards [hlim (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandIn, hbs, hc, ↓reduceIte]
        exact hb
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact eventually_bot
  filter_upwards [(eventually_all_finite hfinσ).2 key] with b hb
  exact hb (σ b) ⟨b, rfl⟩ rfl

include hE hB hL hfin hfinσ in
/-- **The highest cut of the open star is upper semicontinuous** on the base star. -/
theorem eventually_bandTop_lt (hlo : Continuous F.lo) (hhi : Continuous F.hi) {b₀ : B}
    (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ} (hy : bandTop (starBand hO hE x') b₀ < y) :
    ∀ᶠ b in 𝓝 b₀, bandTop (starBand hO hE x') b < y := by
  set D := starBand hO hE x' with hD
  have key : ∀ s ∈ range σ, ∀ᶠ b in 𝓝 b₀, b ∈ σ ⁻¹' {s} → bandTop D b < y := by
    intro s _
    rw [← eventually_nhdsWithin_iff]
    by_cases hcl : b₀ ∈ closure (σ ⁻¹' {s})
    · by_cases hc : D.c s = 0
      · filter_upwards [nhdsWithin_le_nhds (eventually_bandLo_lt hO hE x' hfin hlo hhi hb₀
          ((bandLo_le_bandTop D hO b₀).trans_lt hy)), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandTop, hbs, hc, ↓reduceIte]
        exact hb
      · have hle := D.le s
        have hi : D.a s + D.c s - 1 < F.ncut s := by omega
        obtain ⟨j, hj, hlim⟩ := hL s _ hi b₀ hcl
        have hin := limit_mem_starHeights hO hE x' hB hb₀ hcl hi (by rw [← hD]; omega) hj hlim
        rw [← hD] at hin
        have hlt : F.cut (σ b₀) j b₀ < y :=
          (cut_le_bandTop D (by omega) (by omega)).trans_lt hy
        filter_upwards [hlim (Iio_mem_nhds hlt), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandTop, hbs, hc, ↓reduceIte]
        exact hb
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact eventually_bot
  filter_upwards [(eventually_all_finite hfinσ).2 key] with b hb
  exact hb (σ b) ⟨b, rfl⟩ rfl

end StarInner

end MeshFamily

/-! ### Continuous functions between semicontinuous bounds -/

/-- **Insertion of a continuous function** (Katětov–Tong form, on a normal paracompact space): a
continuous function fits strictly between an upper semicontinuous `f` and a lower
semicontinuous `g > f`.  Locally a constant does, and a partition of unity glues the constants,
since the open intervals are convex. -/
theorem exists_continuous_between {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [ParacompactSpace X] {f g : X → ℝ} (hf : ∀ x y, f x < y → ∀ᶠ x' in 𝓝 x, f x' < y)
    (hg : ∀ x y, y < g x → ∀ᶠ x' in 𝓝 x, y < g x') (hfg : ∀ x, f x < g x) :
    ∃ h : C(X, ℝ), ∀ x, f x < h x ∧ h x < g x :=
  exists_continuous_forall_mem_convex_of_local_const (t := fun x => Ioo (f x) (g x))
    (fun _ => convex_Ioo _ _) fun x =>
      ⟨(f x + g x) / 2, (hf x _ (by linarith [hfg x])).and (hg x _ (by linarith [hfg x]))⟩

section Update

variable {X : Type*} [TopologicalSpace X] [T1Space X] [DecidableEq X] {f : X → ℝ}

/-- Raising an upper semicontinuous function at one point keeps it upper semicontinuous. -/
lemma usc_update (hf : ∀ x y, f x < y → ∀ᶠ x' in 𝓝 x, f x' < y) (z : X) {A : ℝ} (hA : f z ≤ A) :
    ∀ x y, Function.update f z A x < y → ∀ᶠ x' in 𝓝 x, Function.update f z A x' < y := by
  intro x y hxy
  by_cases hx : x = z
  · subst hx
    rw [Function.update_self] at hxy
    filter_upwards [hf x y (hA.trans_lt hxy)] with x' hx'
    by_cases h : x' = x
    · rw [h, Function.update_self]; exact hxy
    · rwa [Function.update_of_ne h]
  · rw [Function.update_of_ne hx] at hxy
    filter_upwards [hf x y hxy, eventually_ne_nhds hx] with x' hx' hne
    rwa [Function.update_of_ne hne]

/-- Lowering a lower semicontinuous function at one point keeps it lower semicontinuous. -/
lemma lsc_update (hf : ∀ x y, y < f x → ∀ᶠ x' in 𝓝 x, y < f x') (z : X) {A : ℝ} (hA : A ≤ f z) :
    ∀ x y, y < Function.update f z A x → ∀ᶠ x' in 𝓝 x, y < Function.update f z A x' := by
  intro x y hxy
  by_cases hx : x = z
  · subst hx
    rw [Function.update_self] at hxy
    filter_upwards [hf x y (hxy.trans_le hA)] with x' hx'
    by_cases h : x' = x
    · rw [h, Function.update_self]; exact hxy
    · rwa [Function.update_of_ne h]
  · rw [Function.update_of_ne hx] at hxy
    filter_upwards [hf x y hxy, eventually_ne_nhds hx] with x' hx' hne
    rwa [Function.update_of_ne hne]

end Update

namespace MeshFamily

section Shrink

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]

variable (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfin : (range F.tot).Finite)
  (hfinσ : (range σ).Finite)

include hB hL hfin hfinσ in
/-- **Continuous bounds inside the open star**: over the open star of the base, continuous
functions `lo' < hi'` with `bandLo < lo' <` the lowest cut of the band and the highest cut of the
band `< hi' < bandHi`, and with a given point of the open star strictly between them.  The open
star itself has semicontinuous bounds only; the band between `lo'` and `hi'` is the shrunk star. -/
theorem exists_shrink [NormalSpace (starSet (F.fproj x'))] [ParacompactSpace (starSet (F.fproj x'))]
    [T1Space (starSet (F.fproj x'))] (z : starSet (F.fproj x')) {y : ℝ}
    (hy : y ∈ Ioo (bandLo (starBand hO hE x') z) (bandHi (starBand hO hE x') z)) :
    ∃ lo' hi' : C(starSet (F.fproj x'), ℝ),
      (∀ b : starSet (F.fproj x'), bandLo (starBand hO hE x') b < lo' b ∧
        lo' b < bandIn (starBand hO hE x') b ∧ bandTop (starBand hO hE x') b < hi' b ∧ hi' b < bandHi (starBand hO hE x') b ∧
        lo' b < hi' b) ∧ lo' z < y ∧ y < hi' z := by
  classical
  set D := starBand hO hE x'
  obtain ⟨hlo, hhi⟩ := And.intro hB.continuous_lo hB.continuous_hi
  have hval : Continuous ((↑) : starSet (F.fproj x') → B) := continuous_subtypeVal
  -- the lower bound
  set f₁ : starSet (F.fproj x') → ℝ := fun b => bandLo D b
  set g₁ : starSet (F.fproj x') → ℝ :=
    Function.update (fun b => bandIn D b) z (min (bandIn D z) y)
  have hf₁ : ∀ b t, f₁ b < t → ∀ᶠ b' in 𝓝 b, f₁ b' < t := fun b t h =>
    hval.continuousAt.eventually (eventually_bandLo_lt hO hE x' hfin hlo hhi b.2 h)
  have hg₁ := lsc_update (f := fun b : starSet (F.fproj x') => bandIn D b)
    (fun b t h => hval.continuousAt.eventually
      (eventually_lt_bandIn hO hE x' hB hL hfin hfinσ hlo hhi b.2 h)) z
    (min_le_left (bandIn D z) y)
  have hfg₁ : ∀ b, f₁ b < g₁ b := by
    intro b
    by_cases hb : b = z
    · subst hb
      simp only [f₁, g₁, Function.update_self]
      exact lt_min (bandLo_lt_bandIn D hO _) hy.1
    · simp only [f₁, g₁, Function.update_of_ne hb]
      exact bandLo_lt_bandIn D hO _
  obtain ⟨lo', hlo'⟩ := exists_continuous_between hf₁ hg₁ hfg₁
  -- the upper bound
  set f₂ : starSet (F.fproj x') → ℝ :=
    Function.update (fun b => max (bandTop D b) (lo' b)) z (max (max (bandTop D z) (lo' z)) y)
  set g₂ : starSet (F.fproj x') → ℝ := fun b => bandHi D b
  have hf₂ := usc_update (f := fun b : starSet (F.fproj x') => max (bandTop D b) (lo' b))
    (fun b t h => by
      rw [max_lt_iff] at h
      filter_upwards [hval.continuousAt.eventually
        (eventually_bandTop_lt hO hE x' hB hL hfin hfinσ hlo hhi b.2 h.1),
        lo'.continuous.continuousAt (Iio_mem_nhds h.2)] with b' h₁ h₂
      exact max_lt h₁ h₂) z (le_max_left (max (bandTop D z) (lo' z)) y)
  have hg₂ : ∀ b t, t < g₂ b → ∀ᶠ b' in 𝓝 b, t < g₂ b' := fun b t h =>
    hval.continuousAt.eventually (eventually_lt_bandHi hO hE x' hfin hlo hhi b.2 h)
  have hlo'_hi : ∀ b : starSet (F.fproj x'), lo' b < bandHi D b := fun b => by
    have h := (hlo' b).2
    by_cases hb : b = z
    · subst hb
      simp only [Function.update_self] at h
      exact (h.trans_le (min_le_left _ _)).trans_le (bandIn_le_bandHi D hO _)
    · simp only [Function.update_of_ne hb] at h
      exact h.trans_le (bandIn_le_bandHi D hO _)
  have hfg₂ : ∀ b, f₂ b < g₂ b := by
    intro b
    by_cases hb : b = z
    · subst hb
      simp only [f₂, g₂, Function.update_self]
      exact max_lt (max_lt (bandTop_lt_bandHi D hO _) (hlo'_hi _)) hy.2
    · simp only [f₂, g₂, Function.update_of_ne hb]
      exact max_lt (bandTop_lt_bandHi D hO _) (hlo'_hi _)
  obtain ⟨hi', hhi'⟩ := exists_continuous_between hf₂ hg₂ hfg₂
  have hf₂ge : ∀ b : starSet (F.fproj x'), max (bandTop D b) (lo' b) ≤ f₂ b := fun b => by
    by_cases hb : b = z
    · subst hb; simp only [f₂, Function.update_self]; exact le_max_left _ _
    · simp only [f₂, Function.update_of_ne hb]; exact le_rfl
  have hg₁le : ∀ b : starSet (F.fproj x'), g₁ b ≤ bandIn D b := fun b => by
    by_cases hb : b = z
    · subst hb; simp only [g₁, Function.update_self]; exact min_le_left _ _
    · simp only [g₁, Function.update_of_ne hb]; exact le_rfl
  refine ⟨lo', hi', fun b => ⟨(hlo' b).1, (hlo' b).2.trans_le (hg₁le b),
    (le_max_left _ _).trans_lt (((hf₂ge b)).trans_lt (hhi' b).1), (hhi' b).2,
    (le_max_right _ _).trans_lt ((hf₂ge b).trans_lt (hhi' b).1)⟩, ?_, ?_⟩
  · have h := (hlo' z).2
    simp only [Function.update_self] at h
    exact h.trans_le (min_le_right _ _)
  · have h := (hhi' z).1
    simp only [Function.update_self] at h
    exact (le_max_right _ _).trans_lt h

end Shrink

/-! ### The shrunk band -/

section ShrinkFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}

/-- **Shrinking data** for a band over a subset `U` of the base: continuous bounds `lo' < hi'`
strictly between the band bounds and its extreme cuts. -/
structure ShrinkData (D : F.BandData) (U : Set B) where
  /-- The new lower bound. -/
  lo : C(U, ℝ)
  /-- The new upper bound. -/
  hi : C(U, ℝ)
  bandLo_lt : ∀ b : U, bandLo D b < lo b
  lt_bandIn : ∀ b : U, lo b < bandIn D b
  bandTop_lt : ∀ b : U, bandTop D b < hi b
  lt_bandHi : ∀ b : U, hi b < bandHi D b
  lo_lt_hi : ∀ b : U, lo b < hi b

variable {D : F.BandData} {U : Set B} (E : ShrinkData D U)

/-- **The shrunk band**: over `U`, the open family between the continuous bounds of `E`, with the
cuts of the band. -/
def shrink : MeshFamily (restrStrat σ U) where
  lo := E.lo
  hi := E.hi
  loClosed _ := False
  hiClosed _ := False
  ncut := D.c
  cut s i b := F.cut s (D.a s + i) b.1
  lo_le_hi b := (E.lo_lt_hi b).le
  closed_of_eq b h := absurd h (E.lo_lt_hi b).ne
  cut_lt b i j hij hj := F.cut_lt b.1 (by omega) (by have := D.le (σ b.1); exact
    (show D.a (σ b.1) + j < F.ncut (σ b.1) by change j < D.c (σ b.1) at hj; omega))
  cut_mem b i hi := by
    change i < D.c (σ b.1) at hi
    have h₂ : D.a (σ b.1) + i < D.a (σ b.1) + D.c (σ b.1) := by omega
    exact ⟨Or.inl ((E.lt_bandIn b).trans_le
        (bandIn_le_cut D (b := b.1) (Nat.le_add_right _ _) h₂)),
      Or.inl ((cut_le_bandTop D (b := b.1) (Nat.le_add_right _ _) h₂).trans_lt (E.bandTop_lt b))⟩
  lo_cut _ h := h.elim
  hi_cut _ h := h.elim
  continuousOn_lo _ := E.lo.continuous.continuousOn
  continuousOn_hi _ := E.hi.continuous.continuousOn
  continuousOn_cut s i hi := by
    have hlt : D.a s + i < F.ncut s := by have := D.le s; change i < D.c s at hi; omega
    refine ((F.continuousOn_cut s _ hlt).comp continuous_subtypeVal.continuousOn ?_)
    intro b hb
    exact hb

lemma continuous_shrink_lo : Continuous (shrink E).lo := E.lo.continuous

lemma continuous_shrink_hi : Continuous (shrink E).hi := E.hi.continuous

lemma isOpen_shrink (b : U) : ¬ (shrink E).loClosed (restrStrat σ U b) ∧
    ¬ (shrink E).hiClosed (restrStrat σ U b) := ⟨id, id⟩

lemma mem_supp_shrink {b : U} {y : ℝ} : y ∈ (shrink E).supp b ↔ y ∈ Ioo (E.lo b) (E.hi b) := by
  simp [supp, shrink]

/-- The heights in the shrunk band are those of the band. -/
lemma height_shrink (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (b : U) (y : ℝ) :
    (shrink E).height b y = (band D hF).height b.1 y := rfl

/-- **The shrunk band lies in the band.** -/
lemma shrink_supp_subset (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (b : U) :
    (shrink E).supp b ⊆ (band D hF).supp b.1 := fun y hy => by
  rw [mem_supp_shrink] at hy
  exact (mem_supp_band D hF).2 ⟨(E.bandLo_lt b).trans hy.1, hy.2.trans (E.lt_bandHi b)⟩

/-- **Heights in the shrunk band are heights in the family shifted by `2 a`.** -/
theorem height_shrink_add (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) {b : U} {y : ℝ}
    (hy : y ∈ (shrink E).supp b) :
    F.height b.1 y = (shrink E).height b y + 2 * D.a (σ b.1) := by
  rw [height_shrink E hF]
  exact height_band D hF (shrink_supp_subset E hF b hy)

/-- The inclusion of the shrunk band into the family. -/
def shrinkIncl (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (p : (shrink E).total) :
    F.total :=
  ⟨(p.1.1.1, p.1.2), band_supp_subset D hF _ (shrink_supp_subset E hF p.1.1 p.2)⟩

lemma isEmbedding_shrinkIncl (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) :
    IsEmbedding (shrinkIncl E hF) := by
  refine IsEmbedding.of_comp ?_ continuous_subtypeVal ?_
  · exact (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtypeVal).subtype_mk _
  · change IsEmbedding (fun p : (shrink E).total => (p.1.1.1, p.1.2))
    exact ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal)

/-- **The inclusion of the shrunk band respects strata**, with the height shift `2 a`. -/
theorem tot_shrinkIncl (hF : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b))
    (p : (shrink E).total) :
    F.tot (shrinkIncl E hF p) =
      (((shrink E).tot p).1, ((shrink E).tot p).2 + 2 * D.a ((shrink E).tot p).1) :=
  Prod.ext rfl (height_shrink_add E hF p.2)

end ShrinkFamily

/-! ### The shrunk open star is an open 1-mesh bundle -/

section ShrinkBundle

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle) (hL : F.HasSingularLimits)
  (E : ShrinkData (starBand hO hE x') (starSet (F.fproj x')))

include hB hL in
/-- **The shrunk open star has singular limits**: the cuts of `F` in the open star tend to cuts of
`F` in the open star (`limit_mem_starHeights`). -/
theorem hasSingularLimits_shrink : (shrink E).HasSingularLimits := by
  set D := starBand hO hE x' with hD
  intro r i hi b hb
  change i < D.c r at hi
  have hb' : b.1 ∈ closure (σ ⁻¹' {r}) :=
    map_mem_closure continuous_subtypeVal hb fun y hy => hy
  have hle := D.le r
  have hlt : D.a r + i < F.ncut r := by omega
  obtain ⟨j, hj, hlim⟩ := hL r _ hlt b.1 hb'
  have hin := limit_mem_starHeights hO hE x' hB b.2 hb' hlt (by rw [← hD]; omega) hj hlim
  rw [← hD] at hin
  refine ⟨j - D.a (σ b.1), by change _ < D.c (σ b.1); omega, ?_⟩
  have e : D.a (σ b.1) + (j - D.a (σ b.1)) = j := by omega
  change Tendsto (fun b' : starSet (F.fproj x') => F.cut r (D.a r + i) b'.1) _
    (𝓝 (F.cut (σ b.1) (D.a (σ b.1) + (j - D.a (σ b.1))) b.1))
  rw [e]
  exact hlim.comp (continuous_subtypeVal.continuousWithinAt.tendsto_nhdsWithin fun y hy => hy)

include hB hL in
/-- **The shrunk open star is a 1-mesh bundle**: singular lifts exist by singular limits, and are
unique because they are unique in `F` (the inclusion shifts heights by `2 a`). -/
theorem isBundle_shrink : (shrink E).IsBundle := by
  refine ⟨continuous_shrink_lo E, continuous_shrink_hi E, ?_⟩
  intro r s hrs p hpr hsing
  obtain ⟨j, hj, hentr⟩ := (hasSingularLimits_shrink hO hE x' hB hL E).exists_sing_lift hrs p hpr
    hsing
  refine ⟨(s, 2 * j + 1), ⟨rfl, hentr, ⟨j, hj, rfl⟩⟩, fun v hv hpv => ?_⟩
  let ψ : S × ℕ → S × ℕ := fun t => (t.1, t.2 + 2 * (starBand hO hE x').a t.1)
  have hcont : Continuous (shrinkIncl E hO) := (isEmbedding_shrinkIncl E hO).continuous
  have hc : ∀ q, F.tot (shrinkIncl E hO q) = ψ ((shrink E).tot q) := tot_shrinkIncl E hO
  have hrs' : Entr σ r s := hrs.of_restrStrat
  obtain ⟨i, hi, hpi⟩ := hsing
  have hi' : i < (starBand hO hE x').c r := by rw [← hpr]; exact hi
  have hle := (starBand hO hE x').le r
  have hsing' : F.IsSing (F.tot (shrinkIncl E hO p)) := by
    rw [hc]
    refine ⟨(starBand hO hE x').a r + i, ?_, ?_⟩
    · change (starBand hO hE x').a r + i < F.ncut ((shrink E).tot p).1
      rw [show ((shrink E).tot p).1 = r from hpr]
      omega
    · change ((shrink E).tot p).2 + 2 * (starBand hO hE x').a ((shrink E).tot p).1 = _
      rw [hpi, show ((shrink E).tot p).1 = r from hpr]
      ring
  obtain ⟨U', -, hU'⟩ := hB.constructible r s hrs' (shrinkIncl E hO p) hpr hsing'
  have h₁ := hU' (ψ v) hv (by rw [hc]; exact Entr.map hcont hc hpv)
  have h₂ := hU' (ψ (s, 2 * j + 1)) rfl (by rw [hc]; exact Entr.map hcont hc hentr)
  have h := h₁.trans h₂.symm
  simp only [ψ, Prod.mk.injEq, hv] at h
  exact Prod.ext hv (by omega)

include hB hL in
theorem isOpenBundle_shrink : (shrink E).IsOpenBundle :=
  ⟨isBundle_shrink hO hE x' hB hL E, isOpen_shrink E⟩

omit E in
include hB hL in
/-- **Shrinking data exist** around any point of the open star (normal paracompact T1 base star,
finitely many strata). -/
theorem exists_shrinkData (hfin : (range F.tot).Finite) (hfinσ : (range σ).Finite)
    [NormalSpace (starSet (F.fproj x'))] [ParacompactSpace (starSet (F.fproj x'))]
    [T1Space (starSet (F.fproj x'))] (z : starSet (F.fproj x')) {y : ℝ}
    (hy : y ∈ Ioo (bandLo (starBand hO hE x') z) (bandHi (starBand hO hE x') z)) :
    ∃ E : ShrinkData (starBand hO hE x') (starSet (F.fproj x')), E.lo z < y ∧ y < E.hi z := by
  obtain ⟨lo', hi', h, h₁, h₂⟩ := exists_shrink hO hE x' hB hL hfin hfinσ z hy
  exact ⟨⟨lo', hi', fun b => (h b).1, fun b => (h b).2.1, fun b => (h b).2.2.1,
    fun b => (h b).2.2.2.1, fun b => (h b).2.2.2.2⟩, h₁, h₂⟩

end ShrinkBundle

/-! ### The entrance path poset of the shrunk open star -/

section ShrinkPoset

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hO : ∀ b, ¬ F.loClosed (σ b) ∧ ¬ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  {x' : FPos F.tot} (E : ShrinkData (starBand hO hE x') (starSet (F.fproj x')))

/-- The sheet of `F` containing a sheet of the shrunk open star (heights shifted by `2 a`). -/
def shrinkSheet (t : FPos (shrink E).tot) : FPos F.tot :=
  ⟨(t.1.1, t.1.2 + 2 * (starBand hO hE x').a t.1.1), by
    obtain ⟨p, hp⟩ := t.2
    have hp : (shrink E).tot p = t.1 := hp
    refine ⟨shrinkIncl E hO p, ?_⟩
    change F.tot (shrinkIncl E hO p) = _
    rw [tot_shrinkIncl, hp]⟩

@[simp] lemma shrinkSheet_val (t : FPos (shrink E).tot) :
    (shrinkSheet hO hE E t).1 = (t.1.1, t.1.2 + 2 * (starBand hO hE x').a t.1.1) := rfl

lemma shrinkSheet_of (p : (shrink E).total) :
    shrinkSheet hO hE E (FPos.of _ p) = FPos.of F.tot (shrinkIncl E hO p) :=
  Subtype.ext (tot_shrinkIncl E hO p).symm

lemma shrinkSheet_mono : Monotone (shrinkSheet hO hE E) := fun _ _ h =>
  Entr.map (ψ := fun u : S × ℕ => (u.1, u.2 + 2 * (starBand hO hE x').a u.1))
    (isEmbedding_shrinkIncl E hO).continuous (tot_shrinkIncl E hO) h

lemma shrinkSheet_injective : Function.Injective (shrinkSheet hO hE E) := fun t t' h => by
  have h := congrArg Subtype.val h
  simp only [shrinkSheet_val, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₁] at h₂
  exact Subtype.ext (Prod.ext h₁ (by omega))

/-- **Sheets of the shrunk open star lie in the open star.** -/
lemma shrinkSheet_le (t : FPos (shrink E).tot) : shrinkSheet hO hE E t ≤ x' := by
  rw [← FPos.of_rep t, shrinkSheet_of]
  set p := t.rep
  refine (fpos_le_iff_band hO hE x' _).2 ⟨p.1.1.2, ?_⟩
  exact (mem_supp_band _ hO).1 (shrink_supp_subset E hO p.1.1 p.2)

/-- **Every sheet of the open star is a sheet of the shrunk open star.** -/
lemma exists_shrinkSheet {e : FPos F.tot} (he : e ≤ x') : ∃ t, shrinkSheet hO hE E t = e := by
  set q := e.rep
  have hq : FPos.of F.tot q = e := FPos.of_rep e
  rw [← hq] at he
  obtain ⟨hb, h₁, h₂⟩ := (fpos_le_iff_height hO hE x' q).1 he
  let b : starSet (F.fproj x') := ⟨q.1.1, hb⟩
  have hmax : (shrink E).maxH (σ q.1.1) = 2 * (starBand hO hE x').c (σ q.1.1) := by
    simp [maxH, shrink]
  have hne : ((shrink E).tot ⁻¹' {(σ q.1.1,
      F.height q.1.1 q.1.2 - 2 * (starBand hO hE x').a (σ q.1.1))}).Nonempty := by
    refine tot_nonempty_iff.2 ⟨⟨b, rfl⟩, ?_, ?_⟩
    · simp [minH, shrink]
    · rw [hmax]; omega
  refine ⟨⟨_, hne⟩, ?_⟩
  rw [← hq]
  refine Subtype.ext (Prod.ext rfl ?_)
  change F.height q.1.1 q.1.2 - 2 * (starBand hO hE x').a (σ q.1.1) +
    2 * (starBand hO hE x').a (σ q.1.1) = F.height q.1.1 q.1.2
  omega

/-- **The shrunk open star has the entrance path order of the open star**: sheets of the shrunk
star are below each other iff their sheets in `F` are.  Over one base stratum both orders are
`FibRel`; across base strata the restriction of `F`'s bordism to the bands is a bordism of the
fibres of the shrunk star with the same singular rows, so it is the shrunk star's bordism by
singular determination (DD Lemma 2.51). -/
theorem shrinkSheet_le_iff (hB : F.IsBundle) (hL : F.HasSingularLimits)
    (hfinσ : (range σ).Finite) {t t' : FPos (shrink E).tot} :
    shrinkSheet hO hE E t ≤ shrinkSheet hO hE E t' ↔ t ≤ t' := by
  refine ⟨fun h => ?_, fun h => shrinkSheet_mono hO hE E h⟩
  let r := (shrink E).fproj t
  let s := (shrink E).fproj t'
  have hψ' := shrinkSheet_le hO hE E t'
  have hrs : r ≤ s := by
    change Entr (restrStrat σ (starSet (F.fproj x'))) t.1.1 t'.1.1
    exact (entr_starStrat_iff hfinσ (F.fproj x') (r := t.1.1)
      (t := F.fproj (shrinkSheet hO hE E t')) (F.fproj.monotone hψ')).2 (F.fproj.monotone h)
  have hG := isEntrBundle_of_isOpenBundle (isOpenBundle_shrink hO hE x' hB hL E)
    (hasSingularLimits_shrink hO hE x' hB hL E) hrs
  let rF := F.fproj (shrinkSheet hO hE E t)
  let sF := F.fproj (shrinkSheet hO hE E t')
  have hF := hE (F.fproj.monotone h)
  let φ : (shrink E).Fib r → F.Fib rF := fun a => ⟨shrinkSheet hO hE E a.1, Subtype.ext (Fib.fst a)⟩
  let φ' : (shrink E).Fib s → F.Fib sF := fun a =>
    ⟨shrinkSheet hO hE E a.1, Subtype.ext (Fib.fst a)⟩
  have htφ : ∀ a, MeshFamily.ht (φ a) = MeshFamily.ht a + 2 * (starBand hO hE x').a r.1 :=
    fun a => by
      change a.1.1.2 + 2 * (starBand hO hE x').a a.1.1.1 = a.1.1.2 + _
      rw [Fib.fst a]
  have htφ' : ∀ a, MeshFamily.ht (φ' a) = MeshFamily.ht a + 2 * (starBand hO hE x').a s.1 :=
    fun a => by
      change a.1.1.2 + 2 * (starBand hO hE x').a a.1.1.1 = a.1.1.2 + _
      rw [Fib.fst a]
  have hdim : ∀ a, (F.fibStr rF).dim (φ a) = ((shrink E).fibStr r).dim a := fun a => by
    simp only [fibStr_dim, htφ, Nat.add_mul_mod_self_left]
  have hdim' : ∀ a, (F.fibStr sF).dim (φ' a) = ((shrink E).fibStr s).dim a := fun a => by
    simp only [fibStr_dim, htφ', Nat.add_mul_mod_self_left]
  have hinj : Function.Injective φ := fun a a' e =>
    Subtype.ext (shrinkSheet_injective hO hE E (congrArg Subtype.val e))
  have hinj' : Function.Injective φ' := fun a a' e =>
    Subtype.ext (shrinkSheet_injective hO hE E (congrArg Subtype.val e))
  have hR : Truss.IsBordism ((shrink E).fibStr r) ((shrink E).fibStr s)
      (fun a b => shrinkSheet hO hE E a.1 ≤ shrinkSheet hO hE E b.1) :=
    { nonempty := let ⟨a, b, hab⟩ := hG.nonempty; ⟨a, b, shrinkSheet_mono hO hE E hab⟩
      mono := fun _ _ _ _ ha hb hab =>
        (shrinkSheet_mono hO hE E ha).trans (hab.trans (shrinkSheet_mono hO hE E hb))
      sing_exists := fun a ha =>
        let ⟨b, hb, hab⟩ := hG.sing_exists a ha; ⟨b, hb, shrinkSheet_mono hO hE E hab⟩
      sing_unique := fun a b b' hb hb' hab hab' ha => hinj' (hF.sing_unique (φ a) (φ' b) (φ' b')
        (by rw [hdim']; exact hb) (by rw [hdim']; exact hb') hab hab' (by rw [hdim]; exact ha))
      reg_exists := fun b hb =>
        let ⟨a, ha, hab⟩ := hG.reg_exists b hb; ⟨a, ha, shrinkSheet_mono hO hE E hab⟩
      reg_unique := fun a a' b ha ha' hab hab' hb => hinj (hF.reg_unique (φ a) (φ a') (φ' b)
        (by rw [hdim]; exact ha) (by rw [hdim]; exact ha') hab hab' (by rw [hdim']; exact hb))
      bimono := fun a a' b b' haa hbb hab' hab =>
        hF.bimono (a := φ a) (a' := φ a') (b := φ' b) (b' := φ' b')
          (show MeshFamily.ht (φ a) < MeshFamily.ht (φ a') by
            rw [htφ, htφ]; exact Nat.add_lt_add_right haa _)
          (show MeshFamily.ht (φ' b) < MeshFamily.ht (φ' b') by
            rw [htφ', htφ']; exact Nat.add_lt_add_right hbb _) hab' hab }
  have hs : ∀ (a : (shrink E).Fib r) (b : (shrink E).Fib s), ((shrink E).fibStr r).dim a = 0 →
      shrinkSheet hO hE E a.1 ≤ shrinkSheet hO hE E b.1 → a.1 ≤ b.1 := by
    intro a b ha hab
    obtain ⟨b₀, hb₀, hab₀⟩ := hG.sing_exists a ha
    have hbs := hF.dim_eq_zero_of_rel (a := φ a) (b := φ' b) (by rw [hdim]; exact ha) hab
    have e := hF.sing_unique (φ a) (φ' b) (φ' b₀) hbs (by rw [hdim']; exact hb₀) hab
      (shrinkSheet_mono hO hE E hab₀) (by rw [hdim]; exact ha)
    rw [hinj' e]
    exact hab₀
  exact hR.le_of_sing hG hs ⟨t, rfl⟩ ⟨t', rfl⟩ h

/-- **The entrance path poset of the shrunk open star is `Set.Iic x'`.** -/
def shrinkFPosIso (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfinσ : (range σ).Finite) :
    FPos (shrink E).tot ≃o Iic x' where
  toEquiv := Equiv.ofBijective (fun t => ⟨shrinkSheet hO hE E t, shrinkSheet_le hO hE E t⟩)
    ⟨fun _ _ e => shrinkSheet_injective hO hE E (congrArg Subtype.val e), fun e =>
      let ⟨t, ht⟩ := exists_shrinkSheet hO hE E e.2; ⟨t, Subtype.ext ht⟩⟩
  map_rel_iff' := shrinkSheet_le_iff hO hE E hB hL hfinσ

@[simp] lemma shrinkFPosIso_val (hB : F.IsBundle) (hL : F.HasSingularLimits)
    (hfinσ : (range σ).Finite) (t : FPos (shrink E).tot) :
    (shrinkFPosIso hO hE E hB hL hfinσ t).1 = shrinkSheet hO hE E t := rfl

/-- **One level of the local brace**: the entrance path bundle of the shrunk open star is the
restriction of the entrance path bundle of `F` to `Set.Iic x'`, over the entrance path poset of the
base star, `Set.Iic (fproj x')` (`starFPosIso`).  Heights shift by the even `2 a`, so frame orders
and dimensions agree. -/
theorem entrIso_shrink (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfinσ : (range σ).Finite) :
    (shrink E).EntrIso ((F.entrBundleGen hE).restrict x') (starFPosIso hfinσ (F.fproj x'))
      (shrinkFPosIso hO hE E hB hL hfinσ) where
  proj_apply _ := Subtype.ext (Subtype.ext rfl)
  frame_iff {y} a b := by
    change a.1.1.2 + 2 * (starBand hO hE x').a a.1.1.1 ≤
      b.1.1.2 + 2 * (starBand hO hE x').a b.1.1.1 ↔ a.1.1.2 ≤ b.1.1.2
    rw [Fib.fst a, Fib.fst b]
    omega
  dim_eq t := by
    change (if (t.1.2 + 2 * (starBand hO hE x').a t.1.1) % 2 = 0 then (1 : Fin 2) else 0) =
      if t.1.2 % 2 = 0 then 1 else 0
    rw [Nat.add_mul_mod_self_left]

end ShrinkPoset

end MeshFamily

end Mesh

end FCT
