module

public import FCT.ManifoldDiagram.OpenStar
public import FCT.Realization.BundleIsoOpen
public import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Fibres of open stars (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2)

The open star of a sheet `x'` of a 1-mesh family `F` (the points whose sheet lies below `x'`)
meets each fibre over the base star in an open interval between two cuts.  This file proves that
from the bordism axioms of the entrance path truss bundle (DD arXiv:2112.14700, Def 2.50, Constr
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
* **`upperSemicontinuousOn_bandLo`**, **`lowerSemicontinuousOn_bandHi`**: on the base star the
  band bounds are semicontinuous (finitely many sheets), but not continuous in general, so the
  open star itself need not be a band with continuous bounds.
* **`exists_continuous_between`**: on a normal paracompact space a continuous function fits
  strictly between an upper semicontinuous function and a pointwise larger lower semicontinuous
  one (Katětov–Tong form, via partitions of unity).  This is the shrinking step that replaces
  the band bounds by continuous ones.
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

end Star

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

end Mesh

end FCT
