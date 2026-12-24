module

public import FCT.ManifoldDiagram.StarFibre
public import FCT.ManifoldDiagram.MixedBand

/-!
# Fibres of open stars in closed families (MD arXiv:2208.13758, Lemma 2.3.1, Obs. 2.3.2, Thm. 2.3.8)

The closed analogue of `FCT/ManifoldDiagram/StarFibre.lean`.  In a closed 1-mesh family `F`
(every fibre is closed: its ends are cuts) the open star of a sheet `x'` meets each fibre over the
base star in a band between two cuts, closed at the lower end exactly when `x'` is the lowest
sheet of its fibre, and closed at the upper end exactly when `x'` is the highest sheet.  So the
end types of the band are the same over the whole base star; the shrunk star keeps the closed ends
and shrinks the open ones.

* **`MeshFamily.exists_cstarHeights`**: the sheets over `s ≤ fproj x'` below a sheet `b` are
  those of heights `2 a, …, 2 a + 2 c` (intersected with the heights `1, …, 2 ncut - 1` of the
  closed fibre), with `a + c ≤ ncut s`.
* `cstarBand x'`: the band data of the open star, and **`cstarBand_a_eq_zero_iff`**,
  **`cstarBand_hiEnd_iff`**: the band is closed below over a stratum of the base star iff `x'`
  has height `1`, and closed above iff `x'` has height `2 ncut - 1` (the lowest and highest
  sheets enter the lowest and highest sheets, `entr_loSheet`, `entr_hiSheet`, and singular sheets
  enter a unique sheet over every stratum they reach).
* **`fpos_le_iff_mband`**: a point lies in the open star iff its base point lies in the open star
  of `fproj x'` and it lies in the band `mband` of the band data.
* Semicontinuity of the band bounds and of the extreme cuts, where the ends are open
  (**`eventually_bandLo_lt'`**, **`eventually_lt_bandHi'`**, **`eventually_lt_bandIn'`**,
  **`eventually_bandTop_lt'`**).
* `CShrinkData`, **`MeshFamily.cshrink E`**: the shrunk open star, with the closed ends kept and
  the open ends between continuous bounds strictly inside the band; **`exists_cshrinkData`**.
* **`isBundle_cshrink`**, **`hasSingularLimits_cshrink`**, **`cshrinkFPosIso`** (its entrance
  path poset is `Set.Iic x'`) and **`entrIso_cshrink`**: the entrance path bundle of the shrunk
  star is `(F.entrBundleGen hE).restrict x'` over `starFPosIso`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace FCT.Mesh

namespace MeshFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]

/-! ### Sheets below a sheet in a closed family -/

section Heights

variable (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
include hC

/-- The sheet of height `k` over `x` in a closed family. -/
abbrev Fib.mkC (x : FPos σ) {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k + 1 ≤ 2 * F.ncut x.1) : F.Fib x :=
  Fib.mk (k := k) x (by rw [(minH_maxH_of_closed hC x).2.1]; omega)
    (by rw [(minH_maxH_of_closed hC x).2.2]; omega)

lemma ht_mem_closed {x : FPos σ} (e : F.Fib x) : 1 ≤ ht e ∧ ht e + 1 ≤ 2 * F.ncut x.1 := by
  have := ht_mem e
  have h := minH_maxH_of_closed hC x
  rw [h.2.1, h.2.2] at this
  omega

variable (hE : F.IsEntrBundle)
include hE

/-- In a closed family every sheet over `x` lies below some sheet over `y ≥ x`. -/
lemma exists_le_of_closed {x y : FPos σ} (hxy : x ≤ y) (a : F.Fib x) :
    ∃ b : F.Fib y, a.1 ≤ b.1 := by
  have hb := hE hxy
  have ha := ht_mem_closed hC a
  rcases Nat.even_or_odd (ht a) with he | ho
  · -- the singular lower neighbour
    let a' : F.Fib x := Fib.mkC hC x (k := ht a - 1) (by obtain ⟨m, hm⟩ := he; omega) (by omega)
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

/-- In a closed family some sheet over `x ≤ y` lies below a given sheet over `y`. -/
lemma exists_le_of_le_closed {x y : FPos σ} (hxy : x ≤ y) (b : F.Fib y) :
    ∃ a : F.Fib x, a.1 ≤ b.1 := by
  have hb := hE hxy
  have hbm := ht_mem_closed hC b
  -- a regular sheet below `b`, unless the fibre over `y` is a point
  by_cases hreg : ∃ b₀ : F.Fib y, (F.fibStr y).dim b₀ = 1 ∧ b₀ ≤ b
  · obtain ⟨b₀, hb₀, hb₀b⟩ := hreg
    obtain ⟨a, -, hab⟩ := hb.reg_exists b₀ hb₀
    exact ⟨a, le_trans hab hb₀b⟩
  · -- the fibre over `y` is the single sheet `b`
    have hodd : ht b % 2 = 1 := by
      by_contra h
      exact hreg ⟨b, fibStr_dim_eq_one (by omega), le_rfl⟩
    have h1 : ht b = 1 := by
      by_contra h
      refine hreg ⟨Fib.mkC hC y (k := ht b - 1) (by omega) (by omega), ?_, ?_⟩
      · exact fibStr_dim_eq_one (by simp only [ht_mk]; omega)
      · rw [Fib.le_iff]; simp only [ht_mk]; unfold FibRel; omega
    have h2 : 2 * F.ncut y.1 = 2 := by
      by_contra h
      refine hreg ⟨Fib.mkC hC y (k := 2) (by omega) (by omega), ?_, ?_⟩
      · exact fibStr_dim_eq_one (by simp only [ht_mk])
      · rw [Fib.le_iff]; simp only [ht_mk]; unfold FibRel; omega
    obtain ⟨a, b', hab⟩ := hb.nonempty
    have hb' := ht_mem_closed hC b'
    have : b' = b := ht_injective (by omega)
    exact ⟨a, this ▸ hab⟩

/-- **The sheets below a sheet form an interval of heights** in a closed family.  For `x ≤ y`
and a sheet `b` over `y`, the sheets over `x` below `b` are those of heights between `2 a` and
`2 a + 2 c` (among the heights `1, …, 2 ncut - 1` of the closed fibre), with `a + c ≤ ncut x`. -/
theorem exists_cstarHeights {x y : FPos σ} (hxy : x ≤ y) (b : F.Fib y) :
    ∃ a c : ℕ, a + c ≤ F.ncut x.1 ∧
      ∀ e : F.Fib x, e.1 ≤ b.1 ↔ 2 * a ≤ ht e ∧ ht e ≤ 2 * a + 2 * c := by
  classical
  have hb := hE hxy
  let N := 2 * F.ncut x.1
  let P : ℕ → Prop := fun k => ∃ e : F.Fib x, ht e = k ∧ e.1 ≤ b.1
  have hP : ∃ k, P k := by
    obtain ⟨a, ha⟩ := exists_le_of_le_closed hC hE hxy b
    exact ⟨_, a, rfl, ha⟩
  have hPN : ∀ k, P k → 1 ≤ k ∧ k + 1 ≤ N := fun k ⟨e, he, _⟩ => he ▸ ht_mem_closed hC e
  obtain ⟨m, M, hm, hM, hbd⟩ : ∃ m M, P m ∧ P M ∧ ∀ k, P k → m ≤ k ∧ k ≤ M :=
    ⟨Nat.find hP, Nat.findGreatest P N, Nat.find_spec hP,
      Nat.findGreatest_spec (by have := hPN _ (Nat.find_spec hP); omega) (Nat.find_spec hP),
      fun k hk => ⟨Nat.find_min' hP hk, Nat.le_findGreatest (by have := hPN k hk; omega) hk⟩⟩
  have hmM : m ≤ M := (hbd m hm).2
  have hm1 := (hPN m hm).1
  have hMN := (hPN M hM).2
  have hface : ∀ e e' : F.Fib x, e ≤ e' → e'.1 ≤ b.1 → e.1 ≤ b.1 := fun e e' h h' => le_trans h h'
  -- the ends are even, or the ends of the fibre
  have hmeven : m % 2 = 0 ∨ m = 1 := by
    by_contra hodd
    obtain ⟨e, he, heb⟩ := hm
    let e' : F.Fib x := Fib.mkC hC x (k := m - 1) (by omega) (by omega)
    have : P (m - 1) := ⟨e', by simp [e'], hface e' e (by
      rw [Fib.le_iff]; simp only [e', ht_mk, he]; unfold FibRel; omega) heb⟩
    have := (hbd _ this).1
    omega
  have hMeven : M % 2 = 0 ∨ M + 1 = N := by
    by_contra hodd
    obtain ⟨e, he, heb⟩ := hM
    let e' : F.Fib x := Fib.mkC hC x (k := M + 1) (by omega) (by omega)
    have : P (M + 1) := ⟨e', by simp [e'], hface e' e (by
      rw [Fib.le_iff]; simp only [e', ht_mk, he]; unfold FibRel; omega) heb⟩
    have := (hbd _ this).2
    omega
  refine ⟨m / 2, (M + 1) / 2 - m / 2, by omega, fun e => ⟨fun he => ?_, fun ⟨h₁, h₂⟩ => ?_⟩⟩
  · have := hbd _ ⟨e, rfl, he⟩
    omega
  · have he := ht_mem_closed hC e
    obtain ⟨e₁, he₁, he₁b⟩ := hm
    obtain ⟨e₂, he₂, he₂b⟩ := hM
    rcases (show ht e = m ∨ ht e = M ∨ (m < ht e ∧ ht e < M) by omega) with h | h | ⟨h₃, h₄⟩
    · rwa [show e = e₁ from ht_injective (h.trans he₁.symm)]
    · rwa [show e = e₂ from ht_injective (h.trans he₂.symm)]
    · obtain ⟨b', hb'⟩ := exists_le_of_closed hC hE hxy e
      exact hb.rel_of_between (a₁ := e₁) (a₂ := e₂) (b := b)
        (show ht e₁ < ht e by omega) (show ht e < ht e₂ by omega) he₁b he₂b ⟨b', hb'⟩

end Heights

/-! ### Sections through the ends -/

section Ends

omit [Fact (IsEntrAntisymm σ)]

/-- **Continuous sections of constant height enter each other**: if `g` is a continuous section
of the total space whose height over each stratum `r` is `h r`, then every formal entrance path
`r → r'` of the base lifts to one from `(r, h r)` to `(r', h r')`. -/
lemma entr_of_section {g : B → ℝ} (hg : Continuous g) (hmem : ∀ b, g b ∈ F.supp b) {h : S → ℕ}
    (hh : ∀ b, F.height b (g b) = h (σ b)) {r r' : S} (hrr : Entr σ r r') :
    Entr F.tot (r, h r) (r', h r') := by
  induction hrr with
  | refl => exact .refl
  | @tail r₁ r₂ _ hstep ih =>
    refine ih.tail ?_
    obtain ⟨b, hb, hb'⟩ := hstep
    have hb' : σ b = r₂ := hb'
    let q : F.total := ⟨(b, g b), hmem b⟩
    refine ⟨q, ?_, ?_⟩
    · rw [closure_subtype]
      refine map_mem_closure (f := fun x : B => (x, g x)) (continuous_id.prodMk hg) hb ?_
      intro x (hx : σ x = r₁)
      refine ⟨⟨(x, g x), hmem x⟩, ?_, rfl⟩
      change (σ x, F.height x (g x)) = (r₁, h r₁)
      rw [hh, hx]
    · change (σ b, F.height b (g b)) = (r₂, h r₂)
      rw [hh, hb']

variable (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
include hC

lemma lo_mem_supp_of_closed (b : B) : F.lo b ∈ F.supp b := ⟨Or.inr ⟨(hC b).1, rfl⟩, by
  rcases (F.lo_le_hi b).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(hC b).2, h⟩⟩

lemma hi_mem_supp_of_closed (b : B) : F.hi b ∈ F.supp b := ⟨by
  rcases (F.lo_le_hi b).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(hC b).1, h.symm⟩, Or.inr ⟨(hC b).2, rfl⟩⟩

lemma height_lo (b : B) : F.height b (F.lo b) = 1 := by
  obtain ⟨h₁, h₂⟩ := F.lo_cut b (hC b).1
  exact (F.height_eq_odd_iff (i := 0)).2 ⟨h₁, h₂.symm⟩

lemma height_hi (b : B) : F.height b (F.hi b) = 2 * F.ncut (σ b) - 1 := by
  obtain ⟨h₁, h₂⟩ := F.hi_cut b (hC b).2
  have := (F.height_eq_odd_iff (i := F.ncut (σ b) - 1)).2 ⟨by omega, h₂.symm⟩
  omega

/-- **The lowest sheets enter the lowest sheets.** -/
lemma entr_loSheet (hlo : Continuous F.lo) {r r' : S} (hrr : Entr σ r r') :
    Entr F.tot (r, 1) (r', 1) :=
  entr_of_section (h := fun _ => 1) hlo (lo_mem_supp_of_closed hC) (height_lo hC) hrr

/-- **The highest sheets enter the highest sheets.** -/
lemma entr_hiSheet (hhi : Continuous F.hi) {r r' : S} (hrr : Entr σ r r') :
    Entr F.tot (r, 2 * F.ncut r - 1) (r', 2 * F.ncut r' - 1) :=
  entr_of_section (h := fun s => 2 * F.ncut s - 1) hhi (hi_mem_supp_of_closed hC) (height_hi hC) hrr

end Ends

/-! ### The band of an open star in a closed family -/

section Star

variable (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot)

open Classical in
/-- The index of the first cut of the open star of `x'` over the base stratum `t` of a closed
family, `0` off the base star. -/
def cstarA (t : FPos σ) : ℕ :=
  if h : t ≤ F.fproj x' then
    (exists_cstarHeights hC hE h (⟨x', rfl⟩ : F.Fib (F.fproj x'))).choose else 0

open Classical in
/-- The number of cuts of the open star of `x'` over the base stratum `t` of a closed family, all
cuts off the base star. -/
def cstarC (t : FPos σ) : ℕ :=
  if h : t ≤ F.fproj x' then
    (exists_cstarHeights hC hE h (⟨x', rfl⟩ : F.Fib (F.fproj x'))).choose_spec.choose
  else F.ncut t.1

lemma cstarA_add_cstarC_le (t : FPos σ) : cstarA hC hE x' t + cstarC hC hE x' t ≤ F.ncut t.1 := by
  unfold cstarA cstarC
  split_ifs with h
  · exact (exists_cstarHeights hC hE h _).choose_spec.choose_spec.1
  · omega

lemma le_iff_cstarHeights {t : FPos σ} (ht : t ≤ F.fproj x') (e : F.Fib t) :
    e.1 ≤ x' ↔ 2 * cstarA hC hE x' t ≤ MeshFamily.ht e ∧
      MeshFamily.ht e ≤ 2 * cstarA hC hE x' t + 2 * cstarC hC hE x' t := by
  unfold cstarA cstarC
  split_ifs
  exact (exists_cstarHeights hC hE ht (⟨x', rfl⟩ : F.Fib (F.fproj x'))).choose_spec.choose_spec.2 e

/-- Some sheet over `t` lies in the open star. -/
lemma exists_cstarHeight {t : FPos σ} (ht : t ≤ F.fproj x') :
    ∃ k, 1 ≤ k ∧ k + 1 ≤ 2 * F.ncut t.1 ∧ 2 * cstarA hC hE x' t ≤ k ∧
      k ≤ 2 * cstarA hC hE x' t + 2 * cstarC hC hE x' t := by
  obtain ⟨e, he⟩ := exists_le_of_le_closed hC hE ht (⟨x', rfl⟩ : F.Fib (F.fproj x'))
  exact ⟨_, (ht_mem_closed hC e).1, (ht_mem_closed hC e).2, (le_iff_cstarHeights hC hE x' ht e).1 he⟩

variable (hB : F.IsBundle)

include hB in
/-- **The open star reaches the lowest sheet only for the lowest sheet**: over a stratum `t` of
the base star, the band of the open star of `x'` starts at the first cut iff `x'` has height `1`.
The lowest sheet over `t` enters the lowest sheet over `fproj x'` (`entr_loSheet`), and it is
singular, so it enters no other sheet over `fproj x'`. -/
theorem cstarA_eq_zero_iff {t : FPos σ} (ht : t ≤ F.fproj x') :
    cstarA hC hE x' t = 0 ↔ x'.1.2 = 1 := by
  have hn := (minH_maxH_of_closed hC t).1
  let e : F.Fib t := Fib.mkC hC t (k := 1) le_rfl (by omega)
  have hel : Entr F.tot e.1.1 ((F.fproj x').1, 1) := entr_loSheet hC hB.continuous_lo ht
  have hx : x'.1 = ((F.fproj x').1, x'.1.2) := rfl
  constructor
  · intro ha
    obtain ⟨k, hk₁, -, -, hk₂⟩ := exists_cstarHeight hC hE x' ht
    have hex : e.1 ≤ x' := (le_iff_cstarHeights hC hE x' ht e).2 (by simp only [e, ht_mk]; omega)
    obtain ⟨p, hp⟩ := e.1.2
    have hp : F.tot p = (t.1, 1) := hp
    obtain ⟨U, -, hU⟩ := hB.constructible t.1 (F.fproj x').1 ht p (congrArg Prod.fst hp)
      (by rw [hp]; exact ⟨0, hn, rfl⟩)
    have h₁ := hU ((F.fproj x').1, 1) rfl (by rw [hp]; exact hel)
    have h₂ := hU x'.1 rfl (by rw [hp]; exact hex)
    exact congrArg Prod.snd (h₂.trans h₁.symm)
  · intro h1
    have hex : e.1 ≤ x' := by
      change Entr F.tot e.1.1 x'.1
      rw [hx, h1]
      exact hel
    have := ((le_iff_cstarHeights hC hE x' ht e).1 hex).1
    simp only [e, ht_mk] at this
    omega

include hB in
/-- **The open star reaches the highest sheet only for the highest sheet**: over a stratum `t` of
the base star, the band of the open star of `x'` stops at the last cut iff `x'` has height
`2 ncut - 1`. -/
theorem cstarA_add_cstarC_eq_iff {t : FPos σ} (ht : t ≤ F.fproj x') :
    cstarA hC hE x' t + cstarC hC hE x' t = F.ncut t.1 ↔
      x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 := by
  have hn := (minH_maxH_of_closed hC t).1
  have hn' := (minH_maxH_of_closed hC (F.fproj x')).1
  let e : F.Fib t := Fib.mkC hC t (k := 2 * F.ncut t.1 - 1) (by omega) (by omega)
  have hel : Entr F.tot e.1.1 ((F.fproj x').1, 2 * F.ncut (F.fproj x').1 - 1) :=
    entr_hiSheet hC hB.continuous_hi ht
  have hx : x'.1 = ((F.fproj x').1, x'.1.2) := rfl
  have hle := cstarA_add_cstarC_le hC hE x' t
  constructor
  · intro ha
    obtain ⟨k, hk₁, hk₃, hk₂, hk₄⟩ := exists_cstarHeight hC hE x' ht
    have hex : e.1 ≤ x' := (le_iff_cstarHeights hC hE x' ht e).2
      ⟨by change _ ≤ 2 * F.ncut t.1 - 1; omega, by change 2 * F.ncut t.1 - 1 ≤ _; omega⟩
    obtain ⟨p, hp⟩ := e.1.2
    have hp : F.tot p = (t.1, 2 * F.ncut t.1 - 1) := hp
    obtain ⟨U, -, hU⟩ := hB.constructible t.1 (F.fproj x').1 ht p (congrArg Prod.fst hp)
      (by rw [hp]; exact ⟨F.ncut t.1 - 1, by dsimp only; omega, by dsimp only; omega⟩)
    have h₁ := hU ((F.fproj x').1, 2 * F.ncut (F.fproj x').1 - 1) rfl (by rw [hp]; exact hel)
    have h₂ := hU x'.1 rfl (by rw [hp]; exact hex)
    have : x'.1.2 = 2 * F.ncut (F.fproj x').1 - 1 := congrArg Prod.snd (h₂.trans h₁.symm)
    omega
  · intro h1
    have hex : e.1 ≤ x' := by
      change Entr F.tot e.1.1 x'.1
      rw [hx, show x'.1.2 = 2 * F.ncut (F.fproj x').1 - 1 by omega]
      exact hel
    have : 2 * F.ncut t.1 - 1 ≤ _ := ((le_iff_cstarHeights hC hE x' ht e).1 hex).2
    omega

open Classical in
/-- **The band data of the open star of `x'`** in a closed family: over each base stratum below
`fproj x'`, the first cut and the number of cuts whose sheets lie below `x'` (all cuts off the base
star). -/
def cstarBand : F.BandData where
  a s := if h : (σ ⁻¹' {s}).Nonempty then cstarA hC hE x' ⟨s, h⟩ else 0
  c s := if h : (σ ⁻¹' {s}).Nonempty then cstarC hC hE x' ⟨s, h⟩ else 0
  le s := by
    split_ifs with h
    · exact cstarA_add_cstarC_le hC hE x' ⟨s, h⟩
    · omega

lemma cstarBand_a_eq (t : FPos σ) : (cstarBand hC hE x').a t.1 = cstarA hC hE x' t := by
  simp only [cstarBand]
  split_ifs with h
  · rfl
  · exact absurd t.2 h

lemma cstarBand_c_eq (t : FPos σ) : (cstarBand hC hE x').c t.1 = cstarC hC hE x' t := by
  simp only [cstarBand]
  split_ifs with h
  · rfl
  · exact absurd t.2 h

lemma cstarBand_a (b : B) : (cstarBand hC hE x').a (σ b) = cstarA hC hE x' (FPos.of σ b) :=
  cstarBand_a_eq hC hE x' (FPos.of σ b)

lemma cstarBand_c (b : B) : (cstarBand hC hE x').c (σ b) = cstarC hC hE x' (FPos.of σ b) :=
  cstarBand_c_eq hC hE x' (FPos.of σ b)

/-- **The band of the open star is proper**: it keeps a cut where it reaches an end. -/
lemma cstarBand_proper : (cstarBand hC hE x').Proper := by
  intro b
  rw [BandData.LoClosed, BandData.HiClosed, cstarBand_a, cstarBand_c]
  have hn := (minH_maxH_of_closed hC (FPos.of σ b)).1
  have hle := cstarA_add_cstarC_le hC hE x' (FPos.of σ b)
  by_cases ht : FPos.of σ b ≤ F.fproj x'
  · obtain ⟨k, hk₁, hk₃, hk₂, hk₄⟩ := exists_cstarHeight hC hE x' ht
    exact ⟨fun h => by have := h.2; omega, fun h => by
      have : _ = F.ncut (FPos.of σ b).1 := h.2; omega⟩
  · have hc : cstarC hC hE x' (FPos.of σ b) = F.ncut (σ b) := by
      unfold cstarC; simp only [ht, ↓reduceDIte]; rfl
    exact ⟨fun _ => by rw [hc]; exact hn, fun _ => by rw [hc]; exact hn⟩

/-- **The open star in heights** (closed families). -/
theorem fpos_le_iff_cheight (p : F.total) :
    FPos.of F.tot p ≤ x' ↔ FPos.of σ p.1.1 ≤ F.fproj x' ∧
      2 * (cstarBand hC hE x').a (σ p.1.1) ≤ F.height p.1.1 p.1.2 ∧
      F.height p.1.1 p.1.2 ≤ 2 * (cstarBand hC hE x').a (σ p.1.1) +
        2 * (cstarBand hC hE x').c (σ p.1.1) := by
  rw [cstarBand_a, cstarBand_c]
  constructor
  · intro h
    have hb : FPos.of σ p.1.1 ≤ F.fproj x' := (fproj_of p).symm.trans_le (F.fproj.monotone h)
    exact ⟨hb, (le_iff_cstarHeights hC hE x' hb (⟨FPos.of F.tot p, rfl⟩ : F.Fib _)).1 h⟩
  · rintro ⟨hb, h⟩
    exact (le_iff_cstarHeights hC hE x' hb (⟨FPos.of F.tot p, rfl⟩ : F.Fib _)).2 h

end Star

/-! ### Band membership in heights, for closed families -/

section BandHeights

omit [Fact (IsEntrAntisymm σ)]

variable (D : F.BandData) (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b))
include hC

lemma bandLo_mem_iff {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (bandLo D b < y ∨ (D.LoClosed (σ b) ∧ y = bandLo D b)) ↔
      2 * D.a (σ b) ≤ F.height b y := by
  have hle := D.le (σ b)
  by_cases h : D.a (σ b) = 0
  · have e : bandLo D b = F.lo b := by simp [bandLo, h]
    rw [e, h]
    refine ⟨fun _ => Nat.zero_le _, fun _ => ?_⟩
    rcases hy.1 with h' | ⟨-, h'⟩
    · exact .inl h'
    · exact .inr ⟨⟨(hC b).1, h⟩, h'⟩
  · have e : bandLo D b = F.cut (σ b) (D.a (σ b) - 1) b := by simp [bandLo, h]
    have hn : ¬ D.LoClosed (σ b) := fun h' => h h'.2
    simp only [hn, false_and, or_false, e]
    rw [← not_le, le_cut_iff_height (by omega)]
    omega

lemma mem_bandHi_iff {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    (y < bandHi D b ∨ (D.HiClosed (σ b) ∧ y = bandHi D b)) ↔
      F.height b y ≤ 2 * D.a (σ b) + 2 * D.c (σ b) := by
  have hle := D.le (σ b)
  by_cases h : D.a (σ b) + D.c (σ b) = F.ncut (σ b)
  · have e : bandHi D b = F.hi b := by simp [bandHi, h]
    rw [e]
    have := height_le_two_ncut (F := F) b y
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    rcases hy.2 with h' | ⟨-, h'⟩
    · exact .inl h'
    · exact .inr ⟨⟨(hC b).2, h⟩, h'⟩
  · have e : bandHi D b = F.cut (σ b) (D.a (σ b) + D.c (σ b)) b := by simp [bandHi, h]
    have hn : ¬ D.HiClosed (σ b) := fun h' => h h'.2
    simp only [hn, false_and, or_false, e]
    rw [← not_le, cut_le_iff_height (by omega)]
    omega

/-- In a closed family a point of the fibre lies in the band `mband` iff its height lies
between `2 a` and `2 a + 2 c`. -/
lemma mem_mband_iff (hD : D.Proper) {b : B} {y : ℝ} (hy : y ∈ F.supp b) :
    y ∈ (mband D hD).supp b ↔ 2 * D.a (σ b) ≤ F.height b y ∧
      F.height b y ≤ 2 * D.a (σ b) + 2 * D.c (σ b) := by
  rw [← bandLo_mem_iff D hC hy, ← mem_bandHi_iff D hC hy]
  rfl

end BandHeights

section StarBand

variable (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot)

/-- **The open star is the band `mband` over the open star of the base** (closed families). -/
theorem fpos_le_iff_mband (p : F.total) :
    FPos.of F.tot p ≤ x' ↔ FPos.of σ p.1.1 ≤ F.fproj x' ∧
      p.1.2 ∈ (mband (cstarBand hC hE x') (cstarBand_proper hC hE x')).supp p.1.1 := by
  rw [fpos_le_iff_cheight, mem_mband_iff _ hC _ p.2]

end StarBand

/-! ### Semicontinuity of the band bounds where the ends are open -/

section Semicontinuity

omit [Fact (IsEntrAntisymm σ)] in
lemma bandLo_eq_lo_of_loClosed (D : F.BandData) {b : B} (h : D.LoClosed (σ b)) :
    bandLo D b = F.lo b := by
  simp [bandLo, h.2]

omit [Fact (IsEntrAntisymm σ)] in
lemma bandHi_eq_hi_of_hiClosed (D : F.BandData) {b : B} (h : D.HiClosed (σ b)) :
    bandHi D b = F.hi b := by
  simp [bandHi, h.2]

omit [Fact (IsEntrAntisymm σ)] in
lemma bandIn_le_bandHi' (D : F.BandData) (b : B) : bandIn D b ≤ bandHi D b := by
  unfold bandIn
  split_ifs with h
  · exact le_rfl
  · exact cut_le_bandHi D (by omega)

omit [Fact (IsEntrAntisymm σ)] in
lemma bandLo_le_bandTop' (D : F.BandData) (b : B) : bandLo D b ≤ bandTop D b := by
  have := D.le (σ b)
  unfold bandTop
  split_ifs with h
  · exact le_rfl
  · exact bandLo_le_cut D (by omega) (by omega)

omit [Fact (IsEntrAntisymm σ)] in
/-- A proper band whose ends are not both closed has distinct bounds. -/
lemma bandLo_lt_bandHi' (D : F.BandData) (hD : D.Proper) {b : B}
    (h : ¬ (D.LoClosed (σ b) ∧ D.HiClosed (σ b))) : bandLo D b < bandHi D b :=
  (bandLo_le_bandHi D b).lt_of_ne fun e => h (closed_of_eq_band D hD b e)

omit [Fact (IsEntrAntisymm σ)] in
/-- Below an open end the lowest cut lies strictly above the lower bound. -/
lemma bandLo_lt_bandIn' (D : F.BandData) (hD : D.Proper) {b : B} (h : ¬ D.LoClosed (σ b)) :
    bandLo D b < bandIn D b := by
  have := D.le (σ b)
  unfold bandIn
  split_ifs with hc
  · exact bandLo_lt_bandHi' D hD fun h' => h h'.1
  · rcases bandLo_cut_mem D (b := b) le_rfl (by omega) with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' h

omit [Fact (IsEntrAntisymm σ)] in
/-- Above an open end the highest cut lies strictly below the upper bound. -/
lemma bandTop_lt_bandHi' (D : F.BandData) (hD : D.Proper) {b : B} (h : ¬ D.HiClosed (σ b)) :
    bandTop D b < bandHi D b := by
  have := D.le (σ b)
  unfold bandTop
  split_ifs with hc
  · exact bandLo_lt_bandHi' D hD fun h' => h h'.2
  · rcases cut_bandHi_mem D (b := b) (j := D.a (σ b) + D.c (σ b) - 1) (by omega) with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' h

variable (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hfin : (range F.tot).Finite) (hlo : Continuous F.lo) (hhi : Continuous F.hi)

include hfin hlo hhi in
/-- **Band membership is locally constant from the base** (closed families): a height strictly
inside the band over a point of the base star stays strictly inside the band nearby. -/
theorem eventually_mem_band' {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {y : ℝ}
    (hy : y ∈ Ioo (bandLo (cstarBand hC hE x') b₀) (bandHi (cstarBand hC hE x') b₀)) :
    ∀ᶠ b in 𝓝 b₀, y ∈ Ioo (bandLo (cstarBand hC hE x') b) (bandHi (cstarBand hC hE x') b) := by
  set D := cstarBand hC hE x'
  have hD := cstarBand_proper hC hE x'
  have hyl : F.lo b₀ < y := (lo_le_bandLo' D b₀).trans_lt hy.1
  have hyh : y < F.hi b₀ := hy.2.trans_le (bandHi_le_hi' D b₀)
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_starSet hfin x')
  let p₀ : F.total := ⟨(b₀, y), Or.inl hyl, Or.inl hyh⟩
  have hp₀ : p₀ ∈ starSet x' := (fpos_le_iff_mband hC hE x' p₀).2 ⟨hb₀, Or.inl hy.1, Or.inl hy.2⟩
  have hW : IsOpen (O ∩ {q : B × ℝ | F.lo q.1 < q.2 ∧ q.2 < F.hi q.1}) :=
    hO.inter ((isOpen_lt (hlo.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hhi.comp continuous_fst)))
  have hmem : (b₀, y) ∈ O ∩ {q : B × ℝ | F.lo q.1 < q.2 ∧ q.2 < F.hi q.1} :=
    ⟨by rw [← hOe] at hp₀; exact hp₀, hyl, hyh⟩
  have hc : Continuous fun b : B => (b, y) := continuous_id.prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with b hb
  obtain ⟨hbO, hb₁, hb₂⟩ := hb
  let q : F.total := ⟨(b, y), Or.inl hb₁, Or.inl hb₂⟩
  have hq : q ∈ starSet x' := by rw [← hOe]; exact hbO
  obtain ⟨-, h₁, h₂⟩ := (fpos_le_iff_mband hC hE x' q).1 hq
  refine ⟨h₁.resolve_right fun h => ?_, h₂.resolve_right fun h => ?_⟩
  · have := bandLo_eq_lo_of_loClosed D h.1
    have h' : y = bandLo D b := h.2
    linarith
  · have := bandHi_eq_hi_of_hiClosed D h.1
    have h' : y = bandHi D b := h.2
    linarith

include hfin hlo hhi in
/-- **The lower band bound is upper semicontinuous** at points of the base star where the ends of
the band are not both closed. -/
theorem eventually_bandLo_lt' {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x')
    (hlt : bandLo (cstarBand hC hE x') b₀ < bandHi (cstarBand hC hE x') b₀) {y : ℝ}
    (hy : bandLo (cstarBand hC hE x') b₀ < y) :
    ∀ᶠ b in 𝓝 b₀, bandLo (cstarBand hC hE x') b < y := by
  set D := cstarBand hC hE x'
  set y' := (bandLo D b₀ + min y (bandHi D b₀)) / 2
  have h₁ : bandLo D b₀ < y' := by simp only [y']; linarith [lt_min hy hlt]
  have h₂ : y' < min y (bandHi D b₀) := by simp only [y']; linarith [lt_min hy hlt]
  filter_upwards [eventually_mem_band' hC hE x' hfin hlo hhi hb₀
    ⟨h₁, h₂.trans_le (min_le_right _ _)⟩] with b hb
  exact hb.1.trans (h₂.trans_le (min_le_left _ _))

include hfin hlo hhi in
/-- **The upper band bound is lower semicontinuous** at points of the base star where the ends of
the band are not both closed. -/
theorem eventually_lt_bandHi' {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x')
    (hlt : bandLo (cstarBand hC hE x') b₀ < bandHi (cstarBand hC hE x') b₀) {y : ℝ}
    (hy : y < bandHi (cstarBand hC hE x') b₀) :
    ∀ᶠ b in 𝓝 b₀, y < bandHi (cstarBand hC hE x') b := by
  set D := cstarBand hC hE x'
  set y' := (max y (bandLo D b₀) + bandHi D b₀) / 2
  have h₁ : max y (bandLo D b₀) < y' := by simp only [y']; linarith [max_lt hy hlt]
  have h₂ : y' < bandHi D b₀ := by simp only [y']; linarith [max_lt hy hlt]
  filter_upwards [eventually_mem_band' hC hE x' hfin hlo hhi hb₀
    ⟨(le_max_right _ _).trans_lt h₁, h₂⟩] with b hb
  exact ((le_max_left _ _).trans_lt h₁).trans hb.2

variable (hB : F.IsBundle) (hL : F.HasSingularLimits)

include hB in
/-- **Limits of cuts of the band are cuts of the band** (closed families). -/
theorem limit_mem_cstarHeights {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x') {s : S}
    (hcl : b₀ ∈ closure (σ ⁻¹' {s})) {i : ℕ} (hi : i < F.ncut s)
    (hin : 2 * (cstarBand hC hE x').a s ≤ 2 * i + 1 ∧
      2 * i + 1 ≤ 2 * (cstarBand hC hE x').a s + 2 * (cstarBand hC hE x').c s)
    {j : ℕ} (hj : j < F.ncut (σ b₀))
    (hlim : Tendsto (F.cut s i) (𝓝[σ ⁻¹' {s}] b₀) (𝓝 (F.cut (σ b₀) j b₀))) :
    2 * (cstarBand hC hE x').a (σ b₀) ≤ 2 * j + 1 ∧
      2 * j + 1 ≤ 2 * (cstarBand hC hE x').a (σ b₀) + 2 * (cstarBand hC hE x').c (σ b₀) := by
  have hne : (σ ⁻¹' {s}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  let t : FPos σ := ⟨s, hne⟩
  have ht : t ≤ FPos.of σ b₀ := Relation.ReflTransGen.single ⟨b₀, hcl, rfl⟩
  have htx := ht.trans hb₀
  let u : F.Fib t := Fib.mkC hC t (k := 2 * i + 1) (by omega) (by change _ ≤ 2 * F.ncut s; omega)
  let w : F.Fib (FPos.of σ b₀) := Fib.mkC hC (FPos.of σ b₀) (k := 2 * j + 1) (by omega)
    (by change _ ≤ 2 * F.ncut (σ b₀); omega)
  have hux : u.1 ≤ x' := by
    rw [le_iff_cstarHeights hC hE x' htx, ← cstarBand_c_eq hC hE x' t,
      ← cstarBand_a_eq hC hE x' t]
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
  have := (le_iff_cstarHeights hC hE x' hb₀ w).1 hwx
  rw [cstarBand_a, cstarBand_c]
  exact this

variable (hfinσ : (range σ).Finite)

include hB hL hfin hfinσ hlo hhi in
/-- **The lowest cut of the open star is lower semicontinuous** where the lower end is open. -/
theorem eventually_lt_bandIn' {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x')
    (hlt : bandLo (cstarBand hC hE x') b₀ < bandHi (cstarBand hC hE x') b₀) {y : ℝ}
    (hy : y < bandIn (cstarBand hC hE x') b₀) :
    ∀ᶠ b in 𝓝 b₀, y < bandIn (cstarBand hC hE x') b := by
  set D := cstarBand hC hE x' with hD
  have key : ∀ s ∈ range σ, ∀ᶠ b in 𝓝 b₀, b ∈ σ ⁻¹' {s} → y < bandIn D b := by
    intro s _
    rw [← eventually_nhdsWithin_iff]
    by_cases hcl : b₀ ∈ closure (σ ⁻¹' {s})
    · by_cases hc : D.c s = 0
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_bandHi' hC hE x' hfin hlo hhi hb₀ hlt
          (hy.trans_le (bandIn_le_bandHi' D b₀))), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandIn, hbs, hc, ↓reduceIte]
        exact hb
      · have hle := D.le s
        have hi : D.a s < F.ncut s := by omega
        obtain ⟨j, hj, hlim⟩ := hL s _ hi b₀ hcl
        have hin := limit_mem_cstarHeights hC hE x' hB hb₀ hcl hi (by rw [← hD]; omega) hj hlim
        rw [← hD] at hin
        have hlt' : y < F.cut (σ b₀) j b₀ :=
          hy.trans_le (bandIn_le_cut D (by omega) (by omega))
        filter_upwards [hlim (Ioi_mem_nhds hlt'), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandIn, hbs, hc, ↓reduceIte]
        exact hb
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact eventually_bot
  filter_upwards [(eventually_all_finite hfinσ).2 key] with b hb
  exact hb (σ b) ⟨b, rfl⟩ rfl

include hB hL hfin hfinσ hlo hhi in
/-- **The highest cut of the open star is upper semicontinuous** where the upper end is open. -/
theorem eventually_bandTop_lt' {b₀ : B} (hb₀ : FPos.of σ b₀ ≤ F.fproj x')
    (hlt : bandLo (cstarBand hC hE x') b₀ < bandHi (cstarBand hC hE x') b₀) {y : ℝ}
    (hy : bandTop (cstarBand hC hE x') b₀ < y) :
    ∀ᶠ b in 𝓝 b₀, bandTop (cstarBand hC hE x') b < y := by
  set D := cstarBand hC hE x' with hD
  have key : ∀ s ∈ range σ, ∀ᶠ b in 𝓝 b₀, b ∈ σ ⁻¹' {s} → bandTop D b < y := by
    intro s _
    rw [← eventually_nhdsWithin_iff]
    by_cases hcl : b₀ ∈ closure (σ ⁻¹' {s})
    · by_cases hc : D.c s = 0
      · filter_upwards [nhdsWithin_le_nhds (eventually_bandLo_lt' hC hE x' hfin hlo hhi hb₀ hlt
          ((bandLo_le_bandTop' D b₀).trans_lt hy)), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandTop, hbs, hc, ↓reduceIte]
        exact hb
      · have hle := D.le s
        have hi : D.a s + D.c s - 1 < F.ncut s := by omega
        obtain ⟨j, hj, hlim⟩ := hL s _ hi b₀ hcl
        have hin := limit_mem_cstarHeights hC hE x' hB hb₀ hcl hi (by rw [← hD]; omega) hj hlim
        rw [← hD] at hin
        have hlt' : F.cut (σ b₀) j b₀ < y :=
          (cut_le_bandTop D (by omega) (by omega)).trans_lt hy
        filter_upwards [hlim (Iio_mem_nhds hlt'), self_mem_nhdsWithin] with b hb (hbs : σ b = s)
        simp only [bandTop, hbs, hc, ↓reduceIte]
        exact hb
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact eventually_bot
  filter_upwards [(eventually_all_finite hfinσ).2 key] with b hb
  exact hb (σ b) ⟨b, rfl⟩ rfl

end Semicontinuity

end MeshFamily

namespace MeshFamily

/-! ### The shrunk band of a closed family -/

section CShrinkFamily

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}

/-- **Shrinking data** for a band of a closed family over a subset `U` of the base: continuous
bounds which are the band bounds at closed ends, and strictly between the band bounds and its
extreme cuts at open ends. -/
structure CShrinkData (D : F.BandData) (U : Set B) where
  /-- The new lower bound. -/
  lo : C(U, ℝ)
  /-- The new upper bound. -/
  hi : C(U, ℝ)
  proper : D.Proper
  lo_spec : ∀ b : U, (D.LoClosed (σ b) ∧ lo b = bandLo D b) ∨
    (¬ D.LoClosed (σ b) ∧ bandLo D b < lo b ∧ lo b < bandIn D b)
  hi_spec : ∀ b : U, (D.HiClosed (σ b) ∧ hi b = bandHi D b) ∨
    (¬ D.HiClosed (σ b) ∧ bandTop D b < hi b ∧ hi b < bandHi D b)
  lo_le_hi : ∀ b : U, lo b ≤ hi b
  closed_of_eq : ∀ b : U, lo b = hi b → D.LoClosed (σ b) ∧ D.HiClosed (σ b)

variable {D : F.BandData} {U : Set B} (E : CShrinkData D U)

lemma CShrinkData.lo_le_cut (b : U) {j : ℕ} (h₁ : D.a (σ b) ≤ j)
    (h₂ : j < D.a (σ b) + D.c (σ b)) :
    E.lo b < F.cut (σ b) j b ∨ (D.LoClosed (σ b) ∧ F.cut (σ b) j b = E.lo b) := by
  have := D.le (σ b.1)
  rcases E.lo_spec b with ⟨hc, he⟩ | ⟨-, -, hlt⟩
  · rw [he]
    exact bandLo_cut_mem D h₁ (by omega)
  · exact .inl (hlt.trans_le (bandIn_le_cut D h₁ h₂))

lemma CShrinkData.cut_le_hi (b : U) {j : ℕ} (h₁ : D.a (σ b) ≤ j)
    (h₂ : j < D.a (σ b) + D.c (σ b)) :
    F.cut (σ b) j b < E.hi b ∨ (D.HiClosed (σ b) ∧ F.cut (σ b) j b = E.hi b) := by
  rcases E.hi_spec b with ⟨hc, he⟩ | ⟨-, hlt, -⟩
  · rw [he]
    exact cut_bandHi_mem D h₂
  · exact .inl ((cut_le_bandTop D h₁ h₂).trans_lt hlt)

/-- **The shrunk band** of a closed family: over `U`, the family between the bounds of `E`, closed
where the band is, with the cuts of the band. -/
def cshrink : MeshFamily (restrStrat σ U) where
  lo := E.lo
  hi := E.hi
  loClosed := D.LoClosed
  hiClosed := D.HiClosed
  ncut := D.c
  cut s i b := F.cut s (D.a s + i) b.1
  lo_le_hi := E.lo_le_hi
  closed_of_eq := E.closed_of_eq
  cut_lt b i j hij hj := F.cut_lt b.1 (by omega) (by have := D.le (σ b.1); exact
    (show D.a (σ b.1) + j < F.ncut (σ b.1) by change j < D.c (σ b.1) at hj; omega))
  cut_mem b i hi := by
    change i < D.c (σ b.1) at hi
    have h₁ := E.lo_le_cut b (j := D.a (σ b.1) + i) (Nat.le_add_right _ _) (by omega)
    have h₂ := E.cut_le_hi b (j := D.a (σ b.1) + i) (Nat.le_add_right _ _) (by omega)
    exact ⟨h₁, h₂⟩
  lo_cut b h := by
    have h : D.LoClosed (σ b.1) := h
    refine ⟨(E.proper b.1).1 h, ?_⟩
    rcases E.lo_spec b with ⟨-, he⟩ | ⟨hn, -⟩
    · change F.cut (σ b.1) (D.a (σ b.1) + 0) b.1 = E.lo b
      rw [he, bandLo_eq_lo_of_loClosed D h, h.2]
      exact (F.lo_cut b.1 h.1).2
    · exact absurd h hn
  hi_cut b h := by
    have h : D.HiClosed (σ b.1) := h
    have hc := (E.proper b.1).2 h
    refine ⟨hc, ?_⟩
    rcases E.hi_spec b with ⟨-, he⟩ | ⟨hn, -⟩
    · change F.cut (σ b.1) (D.a (σ b.1) + (D.c (σ b.1) - 1)) b.1 = E.hi b
      rw [he, bandHi_eq_hi_of_hiClosed D h, show D.a (σ b.1) + (D.c (σ b.1) - 1) =
        F.ncut (σ b.1) - 1 by have := h.2; omega]
      exact (F.hi_cut b.1 h.1).2
    · exact absurd h hn
  continuousOn_lo _ := E.lo.continuous.continuousOn
  continuousOn_hi _ := E.hi.continuous.continuousOn
  continuousOn_cut s i hi := by
    have hlt : D.a s + i < F.ncut s := by have := D.le s; change i < D.c s at hi; omega
    refine ((F.continuousOn_cut s _ hlt).comp continuous_subtypeVal.continuousOn ?_)
    intro b hb
    exact hb

lemma continuous_cshrink_lo : Continuous (cshrink E).lo := E.lo.continuous

lemma continuous_cshrink_hi : Continuous (cshrink E).hi := E.hi.continuous

/-- The heights in the shrunk band are those of the band. -/
lemma height_cshrink (b : U) (y : ℝ) :
    (cshrink E).height b y = (mband D E.proper).height b.1 y := rfl

/-- **The shrunk band lies in the band.** -/
lemma cshrink_supp_subset (b : U) : (cshrink E).supp b ⊆ (mband D E.proper).supp b.1 :=
  fun y hy => by
    obtain ⟨h₁, h₂⟩ := hy
    refine ⟨?_, ?_⟩
    · rcases E.lo_spec b with ⟨-, he⟩ | ⟨hn, hlt, -⟩
      · change E.lo b < y ∨ (D.LoClosed (σ b.1) ∧ y = E.lo b) at h₁
        rw [he] at h₁
        exact h₁
      · exact .inl (hlt.trans (h₁.resolve_right fun h => hn h.1))
    · rcases E.hi_spec b with ⟨-, he⟩ | ⟨hn, -, hlt⟩
      · change y < E.hi b ∨ (D.HiClosed (σ b.1) ∧ y = E.hi b) at h₂
        rw [he] at h₂
        exact h₂
      · exact .inl ((h₂.resolve_right fun h => hn h.1).trans hlt)

/-- **Heights in the shrunk band are heights in the family shifted by `2 a`.** -/
theorem height_cshrink_add {b : U} {y : ℝ} (hy : y ∈ (cshrink E).supp b) :
    F.height b.1 y = (cshrink E).height b y + 2 * D.a (σ b.1) := by
  rw [height_cshrink E]
  exact height_mband D E.proper (cshrink_supp_subset E b hy)

/-- The inclusion of the shrunk band into the family. -/
def cshrinkIncl (p : (cshrink E).total) : F.total :=
  ⟨(p.1.1.1, p.1.2), mband_supp_subset D E.proper _ (cshrink_supp_subset E p.1.1 p.2)⟩

lemma isEmbedding_cshrinkIncl : IsEmbedding (cshrinkIncl E) := by
  refine IsEmbedding.of_comp ?_ continuous_subtypeVal ?_
  · exact (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtypeVal).subtype_mk _
  · change IsEmbedding (fun p : (cshrink E).total => (p.1.1.1, p.1.2))
    exact ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal)

/-- **The inclusion of the shrunk band respects strata**, with the height shift `2 a`. -/
theorem tot_cshrinkIncl (p : (cshrink E).total) :
    F.tot (cshrinkIncl E p) =
      (((cshrink E).tot p).1, ((cshrink E).tot p).2 + 2 * D.a ((cshrink E).tot p).1) :=
  Prod.ext rfl (height_cshrink_add E p.2)

end CShrinkFamily

/-! ### The shrunk open star of a closed family is a 1-mesh bundle -/

section CShrinkBundle

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle) (hL : F.HasSingularLimits)
  (E : CShrinkData (cstarBand hC hE x') (starSet (F.fproj x')))

include hB hL in
/-- **The shrunk open star has singular limits.** -/
theorem hasSingularLimits_cshrink : (cshrink E).HasSingularLimits := by
  set D := cstarBand hC hE x' with hD
  intro r i hi b hb
  change i < D.c r at hi
  have hb' : b.1 ∈ closure (σ ⁻¹' {r}) :=
    map_mem_closure continuous_subtypeVal hb fun y hy => hy
  have hle := D.le r
  have hlt : D.a r + i < F.ncut r := by omega
  obtain ⟨j, hj, hlim⟩ := hL r _ hlt b.1 hb'
  have hin := limit_mem_cstarHeights hC hE x' hB b.2 hb' hlt (by rw [← hD]; omega) hj hlim
  rw [← hD] at hin
  refine ⟨j - D.a (σ b.1), by change _ < D.c (σ b.1); omega, ?_⟩
  have e : D.a (σ b.1) + (j - D.a (σ b.1)) = j := by omega
  change Tendsto (fun b' : starSet (F.fproj x') => F.cut r (D.a r + i) b'.1) _
    (𝓝 (F.cut (σ b.1) (D.a (σ b.1) + (j - D.a (σ b.1))) b.1))
  rw [e]
  exact hlim.comp (continuous_subtypeVal.continuousWithinAt.tendsto_nhdsWithin fun y hy => hy)

include hB hL in
/-- **The shrunk open star is a 1-mesh bundle.** -/
theorem isBundle_cshrink : (cshrink E).IsBundle := by
  refine ⟨continuous_cshrink_lo E, continuous_cshrink_hi E, ?_⟩
  intro r s hrs p hpr hsing
  obtain ⟨j, hj, hentr⟩ := (hasSingularLimits_cshrink hC hE x' hB hL E).exists_sing_lift hrs p hpr
    hsing
  refine ⟨(s, 2 * j + 1), ⟨rfl, hentr, ⟨j, hj, rfl⟩⟩, fun v hv hpv => ?_⟩
  let ψ : S × ℕ → S × ℕ := fun t => (t.1, t.2 + 2 * (cstarBand hC hE x').a t.1)
  have hcont : Continuous (cshrinkIncl E) := (isEmbedding_cshrinkIncl E).continuous
  have hc : ∀ q, F.tot (cshrinkIncl E q) = ψ ((cshrink E).tot q) := tot_cshrinkIncl E
  have hrs' : Entr σ r s := hrs.of_restrStrat
  obtain ⟨i, hi, hpi⟩ := hsing
  have hi' : i < (cstarBand hC hE x').c r := by rw [← hpr]; exact hi
  have hle := (cstarBand hC hE x').le r
  have hsing' : F.IsSing (F.tot (cshrinkIncl E p)) := by
    rw [hc]
    refine ⟨(cstarBand hC hE x').a r + i, ?_, ?_⟩
    · change (cstarBand hC hE x').a r + i < F.ncut ((cshrink E).tot p).1
      rw [show ((cshrink E).tot p).1 = r from hpr]
      omega
    · change ((cshrink E).tot p).2 + 2 * (cstarBand hC hE x').a ((cshrink E).tot p).1 = _
      rw [hpi, show ((cshrink E).tot p).1 = r from hpr]
      ring
  obtain ⟨U', -, hU'⟩ := hB.constructible r s hrs' (cshrinkIncl E p) hpr hsing'
  have h₁ := hU' (ψ v) hv (by rw [hc]; exact Entr.map hcont hc hpv)
  have h₂ := hU' (ψ (s, 2 * j + 1)) rfl (by rw [hc]; exact Entr.map hcont hc hentr)
  have h := h₁.trans h₂.symm
  simp only [ψ, Prod.mk.injEq, hv] at h
  exact Prod.ext hv (by omega)

include hB hL in
theorem isEntrBundle_cshrink : (cshrink E).IsEntrBundle :=
  isEntrBundle_of_isBundle (isBundle_cshrink hC hE x' hB hL E)
    (hasSingularLimits_cshrink hC hE x' hB hL E)

end CShrinkBundle

/-! ### Existence of shrinking data -/

section CShrinkExists

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  (x' : FPos F.tot) (hB : F.IsBundle) (hL : F.HasSingularLimits)

include hB in
/-- **The band of the open star is closed below everywhere or nowhere**: over the base star it is
closed below iff `x'` is the lowest sheet of its fibre. -/
lemma cstarBand_loClosed_iff {b : B} (hb : FPos.of σ b ≤ F.fproj x') :
    (cstarBand hC hE x').LoClosed (σ b) ↔ x'.1.2 = 1 := by
  rw [BandData.LoClosed, cstarBand_a, cstarA_eq_zero_iff hC hE x' hB hb]
  exact ⟨fun h => h.2, fun h => ⟨(hC b).1, h⟩⟩

include hB in
/-- **The band of the open star is closed above everywhere or nowhere**: over the base star it is
closed above iff `x'` is the highest sheet of its fibre. -/
lemma cstarBand_hiClosed_iff {b : B} (hb : FPos.of σ b ≤ F.fproj x') :
    (cstarBand hC hE x').HiClosed (σ b) ↔ x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1 := by
  rw [BandData.HiClosed, cstarBand_a, cstarBand_c]
  rw [← cstarA_add_cstarC_eq_iff hC hE x' hB hb]
  exact ⟨fun h => h.2, fun h => ⟨(hC b).2, h⟩⟩

omit [Fact (IsEntrAntisymm σ)] in
lemma le_bandHi_of_lo_spec {D : F.BandData} {lo : ℝ} {b : B}
    (h : (D.LoClosed (σ b) ∧ lo = bandLo D b) ∨
      (¬ D.LoClosed (σ b) ∧ bandLo D b < lo ∧ lo < bandIn D b)) :
    lo < bandHi D b ∨ (lo = bandHi D b ∧ D.LoClosed (σ b)) := by
  rcases h with ⟨hc, he⟩ | ⟨-, -, hlt⟩
  · rcases (bandLo_le_bandHi D b).lt_or_eq with h' | h'
    · exact .inl (he ▸ h')
    · exact .inr ⟨he.trans h', hc⟩
  · exact .inl (hlt.trans_le (bandIn_le_bandHi' D b))

variable (hfin : (range F.tot).Finite) (hfinσ : (range σ).Finite)
  [NormalSpace (starSet (F.fproj x'))] [ParacompactSpace (starSet (F.fproj x'))]
  [T1Space (starSet (F.fproj x'))] (z : starSet (F.fproj x')) {y : ℝ}
  (hy : y ∈ (mband (cstarBand hC hE x') (cstarBand_proper hC hE x')).supp z)

include hB hL hfin hfinσ hy in
/-- **A lower bound for the shrunk star**: the lower end of the family if the band is closed
below, else a continuous function strictly between the lower band bound and the lowest cut, below
a given point of the open star. -/
theorem exists_cshrinkLo :
    ∃ lo' : C(starSet (F.fproj x'), ℝ),
      (∀ b : starSet (F.fproj x'), ((cstarBand hC hE x').LoClosed (σ b) ∧
          lo' b = bandLo (cstarBand hC hE x') b) ∨
        (¬ (cstarBand hC hE x').LoClosed (σ b) ∧ bandLo (cstarBand hC hE x') b < lo' b ∧
          lo' b < bandIn (cstarBand hC hE x') b)) ∧
      (lo' z < y ∨ ((cstarBand hC hE x').LoClosed (σ z) ∧ y = lo' z)) := by
  classical
  set D := cstarBand hC hE x'
  have hD := cstarBand_proper hC hE x'
  by_cases h1 : x'.1.2 = 1
  · refine ⟨⟨fun b => F.lo b.1, hB.continuous_lo.comp continuous_subtypeVal⟩, fun b => .inl
      ⟨(cstarBand_loClosed_iff hC hE x' hB b.2).2 h1,
        (bandLo_eq_lo_of_loClosed D ((cstarBand_loClosed_iff hC hE x' hB b.2).2 h1)).symm⟩, ?_⟩
    have e := bandLo_eq_lo_of_loClosed D ((cstarBand_loClosed_iff hC hE x' hB z.2).2 h1)
    have h := hy.1
    change bandLo D z < y ∨ (D.LoClosed (σ z) ∧ y = bandLo D z) at h
    rw [e] at h
    exact h
  · have hn : ∀ b : starSet (F.fproj x'), ¬ D.LoClosed (σ b) := fun b h =>
      h1 ((cstarBand_loClosed_iff hC hE x' hB b.2).1 h)
    have hlt : ∀ b : starSet (F.fproj x'), bandLo D b < bandHi D b := fun b =>
      bandLo_lt_bandHi' D hD fun h => hn b h.1
    have hzy : bandLo D z < y := hy.1.resolve_right fun h => hn z h.1
    have hval : Continuous ((↑) : starSet (F.fproj x') → B) := continuous_subtypeVal
    set f₁ : starSet (F.fproj x') → ℝ := fun b => bandLo D b
    set g₁ : starSet (F.fproj x') → ℝ :=
      Function.update (fun b => bandIn D b) z (min (bandIn D z) y)
    have hf₁ : ∀ b t, f₁ b < t → ∀ᶠ b' in 𝓝 b, f₁ b' < t := fun b t h =>
      hval.continuousAt.eventually (eventually_bandLo_lt' hC hE x' hfin hB.continuous_lo
        hB.continuous_hi b.2 (hlt b) h)
    have hg₁ := lsc_update (f := fun b : starSet (F.fproj x') => bandIn D b)
      (fun b t h => hval.continuousAt.eventually
        (eventually_lt_bandIn' hC hE x' hfin hB.continuous_lo hB.continuous_hi hB hL hfinσ b.2
          (hlt b) h)) z (min_le_left (bandIn D z) y)
    have hfg₁ : ∀ b, f₁ b < g₁ b := by
      intro b
      by_cases hb : b = z
      · subst hb
        simp only [f₁, g₁, Function.update_self]
        exact lt_min (bandLo_lt_bandIn' D hD (hn _)) hzy
      · simp only [f₁, g₁, Function.update_of_ne hb]
        exact bandLo_lt_bandIn' D hD (hn _)
    obtain ⟨lo', hlo'⟩ := exists_continuous_between hf₁ hg₁ hfg₁
    have hg₁le : ∀ b : starSet (F.fproj x'), g₁ b ≤ bandIn D b := fun b => by
      by_cases hb : b = z
      · subst hb; simp only [g₁, Function.update_self]; exact min_le_left _ _
      · simp only [g₁, Function.update_of_ne hb]; exact le_rfl
    refine ⟨lo', fun b => .inr ⟨hn b, (hlo' b).1, (hlo' b).2.trans_le (hg₁le b)⟩, .inl ?_⟩
    have h := (hlo' z).2
    simp only [Function.update_self] at h
    exact h.trans_le (min_le_right _ _)

include hB hL hfin hfinσ hy in
/-- **Shrinking data exist** around any point of the open star of a closed family (normal
paracompact T1 base star, finitely many strata). -/
theorem exists_cshrinkData :
    ∃ E : CShrinkData (cstarBand hC hE x') (starSet (F.fproj x')), y ∈ (cshrink E).supp z := by
  classical
  set D := cstarBand hC hE x'
  have hD := cstarBand_proper hC hE x'
  obtain ⟨lo', hlo, hloz⟩ := exists_cshrinkLo hC hE x' hB hL hfin hfinσ z hy
  have hloHi := fun b => le_bandHi_of_lo_spec (hlo b)
  by_cases h2 : x'.1.2 + 1 = 2 * F.ncut (F.fproj x').1
  · have hc : ∀ b : starSet (F.fproj x'), D.HiClosed (σ b) := fun b =>
      (cstarBand_hiClosed_iff hC hE x' hB b.2).2 h2
    let hi' : C(starSet (F.fproj x'), ℝ) := ⟨fun b => F.hi b.1,
      hB.continuous_hi.comp continuous_subtypeVal⟩
    have hhi : ∀ b : starSet (F.fproj x'), hi' b = bandHi D b := fun b =>
      (bandHi_eq_hi_of_hiClosed D (hc b)).symm
    refine ⟨⟨lo', hi', hD, hlo, fun b => .inl ⟨hc b, hhi b⟩, fun b => ?_, fun b h => ?_⟩, hloz, ?_⟩
    · rw [hhi]
      rcases hloHi b with h | ⟨h, -⟩
      exacts [h.le, h.le]
    · rw [hhi] at h
      rcases hloHi b with h' | ⟨-, h'⟩
      · exact absurd h h'.ne
      · exact ⟨h', hc b⟩
    · have h := hy.2
      change y < bandHi D z ∨ (D.HiClosed (σ z) ∧ y = bandHi D z) at h
      rw [← hhi] at h
      exact h
  · have hn : ∀ b : starSet (F.fproj x'), ¬ D.HiClosed (σ b) := fun b h =>
      h2 ((cstarBand_hiClosed_iff hC hE x' hB b.2).1 h)
    have hlt : ∀ b : starSet (F.fproj x'), bandLo D b < bandHi D b := fun b =>
      bandLo_lt_bandHi' D hD fun h => hn b h.2
    have hzy : y < bandHi D z := hy.2.resolve_right fun h => hn z h.1
    have hlo'Hi : ∀ b : starSet (F.fproj x'), lo' b < bandHi D b := fun b => by
      rcases hloHi b with h | ⟨h, -⟩
      · exact h
      · rcases hlo b with ⟨-, he⟩ | ⟨-, -, h'⟩
        · exact absurd (he.symm.trans h) (hlt b).ne
        · exact absurd h (h'.trans_le (bandIn_le_bandHi' D b)).ne
    have hval : Continuous ((↑) : starSet (F.fproj x') → B) := continuous_subtypeVal
    set f₂ : starSet (F.fproj x') → ℝ :=
      Function.update (fun b => max (bandTop D b) (lo' b)) z (max (max (bandTop D z) (lo' z)) y)
    set g₂ : starSet (F.fproj x') → ℝ := fun b => bandHi D b
    have hf₂ := usc_update (f := fun b : starSet (F.fproj x') => max (bandTop D b) (lo' b))
      (fun b t h => by
        rw [max_lt_iff] at h
        filter_upwards [hval.continuousAt.eventually
          (eventually_bandTop_lt' hC hE x' hfin hB.continuous_lo hB.continuous_hi hB hL hfinσ
            b.2 (hlt b) h.1),
          lo'.continuous.continuousAt (Iio_mem_nhds h.2)] with b' h₁ h₂
        exact max_lt h₁ h₂) z (le_max_left (max (bandTop D z) (lo' z)) y)
    have hg₂ : ∀ b t, t < g₂ b → ∀ᶠ b' in 𝓝 b, t < g₂ b' := fun b t h =>
      hval.continuousAt.eventually (eventually_lt_bandHi' hC hE x' hfin hB.continuous_lo
        hB.continuous_hi b.2 (hlt b) h)
    have hfg₂ : ∀ b, f₂ b < g₂ b := by
      intro b
      by_cases hb : b = z
      · subst hb
        simp only [f₂, g₂, Function.update_self]
        exact max_lt (max_lt (bandTop_lt_bandHi' D hD (hn _)) (hlo'Hi _)) hzy
      · simp only [f₂, g₂, Function.update_of_ne hb]
        exact max_lt (bandTop_lt_bandHi' D hD (hn _)) (hlo'Hi _)
    obtain ⟨hi', hhi'⟩ := exists_continuous_between hf₂ hg₂ hfg₂
    have hf₂ge : ∀ b : starSet (F.fproj x'), max (bandTop D b) (lo' b) ≤ f₂ b := fun b => by
      by_cases hb : b = z
      · subst hb; simp only [f₂, Function.update_self]; exact le_max_left _ _
      · simp only [f₂, Function.update_of_ne hb]; exact le_rfl
    have hlh : ∀ b : starSet (F.fproj x'), lo' b < hi' b := fun b =>
      (le_max_right _ _).trans_lt ((hf₂ge b).trans_lt (hhi' b).1)
    refine ⟨⟨lo', hi', hD, hlo, fun b => .inr ⟨hn b,
      (le_max_left _ _).trans_lt ((hf₂ge b).trans_lt (hhi' b).1), (hhi' b).2⟩,
      fun b => (hlh b).le, fun b h => absurd h (hlh b).ne⟩, hloz, .inl ?_⟩
    have h := (hhi' z).1
    simp only [Function.update_self] at h
    exact (le_max_right _ _).trans_lt h

end CShrinkExists

/-! ### The entrance path poset of the shrunk open star -/

section CShrinkPoset

variable {B : Type*} [TopologicalSpace B] {S : Type*} {σ : B → S} {F : MeshFamily σ}
  [Fact (IsEntrAntisymm σ)]
  (hC : ∀ b, F.loClosed (σ b) ∧ F.hiClosed (σ b)) (hE : F.IsEntrBundle)
  {x' : FPos F.tot} (E : CShrinkData (cstarBand hC hE x') (starSet (F.fproj x')))

/-- The sheet of `F` containing a sheet of the shrunk open star (heights shifted by `2 a`). -/
def cshrinkSheet (t : FPos (cshrink E).tot) : FPos F.tot :=
  ⟨(t.1.1, t.1.2 + 2 * (cstarBand hC hE x').a t.1.1), by
    obtain ⟨p, hp⟩ := t.2
    have hp : (cshrink E).tot p = t.1 := hp
    refine ⟨cshrinkIncl E p, ?_⟩
    change F.tot (cshrinkIncl E p) = _
    rw [tot_cshrinkIncl, hp]⟩

@[simp] lemma cshrinkSheet_val (t : FPos (cshrink E).tot) :
    (cshrinkSheet hC hE E t).1 = (t.1.1, t.1.2 + 2 * (cstarBand hC hE x').a t.1.1) := rfl

lemma cshrinkSheet_of (p : (cshrink E).total) :
    cshrinkSheet hC hE E (FPos.of _ p) = FPos.of F.tot (cshrinkIncl E p) :=
  Subtype.ext (tot_cshrinkIncl E p).symm

lemma cshrinkSheet_mono : Monotone (cshrinkSheet hC hE E) := fun _ _ h =>
  Entr.map (ψ := fun u : S × ℕ => (u.1, u.2 + 2 * (cstarBand hC hE x').a u.1))
    (isEmbedding_cshrinkIncl E).continuous (tot_cshrinkIncl E) h

lemma cshrinkSheet_injective : Function.Injective (cshrinkSheet hC hE E) := fun t t' h => by
  have h := congrArg Subtype.val h
  simp only [cshrinkSheet_val, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₁] at h₂
  exact Subtype.ext (Prod.ext h₁ (by omega))

/-- **Sheets of the shrunk open star lie in the open star.** -/
lemma cshrinkSheet_le (t : FPos (cshrink E).tot) : cshrinkSheet hC hE E t ≤ x' := by
  rw [← FPos.of_rep t, cshrinkSheet_of]
  set p := t.rep
  exact (fpos_le_iff_mband hC hE x' _).2 ⟨p.1.1.2, cshrink_supp_subset E p.1.1 p.2⟩

/-- **Every sheet of the open star is a sheet of the shrunk open star.** -/
lemma exists_cshrinkSheet {e : FPos F.tot} (he : e ≤ x') : ∃ t, cshrinkSheet hC hE E t = e := by
  set q := e.rep
  have hq : FPos.of F.tot q = e := FPos.of_rep e
  rw [← hq] at he
  obtain ⟨hb, h₁, h₂⟩ := (fpos_le_iff_cheight hC hE x' q).1 he
  let b : starSet (F.fproj x') := ⟨q.1.1, hb⟩
  have hm₁ := minH_le_height (F := F) q.2
  have hm₂ := height_le_maxH (F := F) q.2
  have hmm := minH_maxH_of_closed hC (FPos.of σ q.1.1)
  change 1 ≤ F.ncut (σ q.1.1) ∧ F.minH (σ q.1.1) = 1 ∧
    F.maxH (σ q.1.1) = 2 * F.ncut (σ q.1.1) - 1 at hmm
  rw [hmm.2.1] at hm₁
  rw [hmm.2.2] at hm₂
  have hle := (cstarBand hC hE x').le (σ q.1.1)
  have hne : ((cshrink E).tot ⁻¹' {(σ q.1.1,
      F.height q.1.1 q.1.2 - 2 * (cstarBand hC hE x').a (σ q.1.1))}).Nonempty := by
    refine tot_nonempty_iff.2 ⟨⟨b, rfl⟩, ?_, ?_⟩
    · by_cases h : (cstarBand hC hE x').LoClosed (σ q.1.1)
      · simp only [minH, cshrink, h, ↓reduceIte]
        have := h.2; omega
      · simp only [minH, cshrink, h, ↓reduceIte]
        omega
    · by_cases h : (cstarBand hC hE x').HiClosed (σ q.1.1)
      · simp only [maxH, cshrink, h, ↓reduceIte]
        have := h.2; omega
      · simp only [maxH, cshrink, h, ↓reduceIte]
        omega
  refine ⟨⟨_, hne⟩, ?_⟩
  rw [← hq]
  refine Subtype.ext (Prod.ext rfl ?_)
  change F.height q.1.1 q.1.2 - 2 * (cstarBand hC hE x').a (σ q.1.1) +
    2 * (cstarBand hC hE x').a (σ q.1.1) = F.height q.1.1 q.1.2
  omega

/-- **The shrunk open star has the entrance path order of the open star**, by singular
determination of bordisms (DD Lemma 2.51), as in the open case (`shrinkSheet_le_iff`). -/
theorem cshrinkSheet_le_iff (hB : F.IsBundle) (hL : F.HasSingularLimits)
    (hfinσ : (range σ).Finite) {t t' : FPos (cshrink E).tot} :
    cshrinkSheet hC hE E t ≤ cshrinkSheet hC hE E t' ↔ t ≤ t' := by
  refine ⟨fun h => ?_, fun h => cshrinkSheet_mono hC hE E h⟩
  let r := (cshrink E).fproj t
  let s := (cshrink E).fproj t'
  have hψ' := cshrinkSheet_le hC hE E t'
  have hrs : r ≤ s := by
    change Entr (restrStrat σ (starSet (F.fproj x'))) t.1.1 t'.1.1
    exact (entr_starStrat_iff hfinσ (F.fproj x') (r := t.1.1)
      (t := F.fproj (cshrinkSheet hC hE E t')) (F.fproj.monotone hψ')).2 (F.fproj.monotone h)
  have hG := isEntrBundle_cshrink hC hE x' hB hL E hrs
  let rF := F.fproj (cshrinkSheet hC hE E t)
  let sF := F.fproj (cshrinkSheet hC hE E t')
  have hF := hE (F.fproj.monotone h)
  let φ : (cshrink E).Fib r → F.Fib rF := fun a =>
    ⟨cshrinkSheet hC hE E a.1, Subtype.ext (Fib.fst a)⟩
  let φ' : (cshrink E).Fib s → F.Fib sF := fun a =>
    ⟨cshrinkSheet hC hE E a.1, Subtype.ext (Fib.fst a)⟩
  have htφ : ∀ a, MeshFamily.ht (φ a) = MeshFamily.ht a + 2 * (cstarBand hC hE x').a r.1 :=
    fun a => by
      change a.1.1.2 + 2 * (cstarBand hC hE x').a a.1.1.1 = a.1.1.2 + _
      rw [Fib.fst a]
  have htφ' : ∀ a, MeshFamily.ht (φ' a) = MeshFamily.ht a + 2 * (cstarBand hC hE x').a s.1 :=
    fun a => by
      change a.1.1.2 + 2 * (cstarBand hC hE x').a a.1.1.1 = a.1.1.2 + _
      rw [Fib.fst a]
  have hdim : ∀ a, (F.fibStr rF).dim (φ a) = ((cshrink E).fibStr r).dim a := fun a => by
    simp only [fibStr_dim, htφ, Nat.add_mul_mod_self_left]
  have hdim' : ∀ a, (F.fibStr sF).dim (φ' a) = ((cshrink E).fibStr s).dim a := fun a => by
    simp only [fibStr_dim, htφ', Nat.add_mul_mod_self_left]
  have hinj : Function.Injective φ := fun a a' e =>
    Subtype.ext (cshrinkSheet_injective hC hE E (congrArg Subtype.val e))
  have hinj' : Function.Injective φ' := fun a a' e =>
    Subtype.ext (cshrinkSheet_injective hC hE E (congrArg Subtype.val e))
  have hR : Truss.IsBordism ((cshrink E).fibStr r) ((cshrink E).fibStr s)
      (fun a b => cshrinkSheet hC hE E a.1 ≤ cshrinkSheet hC hE E b.1) :=
    { nonempty := let ⟨a, b, hab⟩ := hG.nonempty; ⟨a, b, cshrinkSheet_mono hC hE E hab⟩
      mono := fun _ _ _ _ ha hb hab =>
        (cshrinkSheet_mono hC hE E ha).trans (hab.trans (cshrinkSheet_mono hC hE E hb))
      sing_exists := fun a ha =>
        let ⟨b, hb, hab⟩ := hG.sing_exists a ha; ⟨b, hb, cshrinkSheet_mono hC hE E hab⟩
      sing_unique := fun a b b' hb hb' hab hab' ha => hinj' (hF.sing_unique (φ a) (φ' b) (φ' b')
        (by rw [hdim']; exact hb) (by rw [hdim']; exact hb') hab hab' (by rw [hdim]; exact ha))
      reg_exists := fun b hb =>
        let ⟨a, ha, hab⟩ := hG.reg_exists b hb; ⟨a, ha, cshrinkSheet_mono hC hE E hab⟩
      reg_unique := fun a a' b ha ha' hab hab' hb => hinj (hF.reg_unique (φ a) (φ a') (φ' b)
        (by rw [hdim]; exact ha) (by rw [hdim]; exact ha') hab hab' (by rw [hdim']; exact hb))
      bimono := fun a a' b b' haa hbb hab' hab =>
        hF.bimono (a := φ a) (a' := φ a') (b := φ' b) (b' := φ' b')
          (show MeshFamily.ht (φ a) < MeshFamily.ht (φ a') by
            rw [htφ, htφ]; exact Nat.add_lt_add_right haa _)
          (show MeshFamily.ht (φ' b) < MeshFamily.ht (φ' b') by
            rw [htφ', htφ']; exact Nat.add_lt_add_right hbb _) hab' hab }
  have hs : ∀ (a : (cshrink E).Fib r) (b : (cshrink E).Fib s), ((cshrink E).fibStr r).dim a = 0 →
      cshrinkSheet hC hE E a.1 ≤ cshrinkSheet hC hE E b.1 → a.1 ≤ b.1 := by
    intro a b ha hab
    obtain ⟨b₀, hb₀, hab₀⟩ := hG.sing_exists a ha
    have hbs := hF.dim_eq_zero_of_rel (a := φ a) (b := φ' b) (by rw [hdim]; exact ha) hab
    have e := hF.sing_unique (φ a) (φ' b) (φ' b₀) hbs (by rw [hdim']; exact hb₀) hab
      (cshrinkSheet_mono hC hE E hab₀) (by rw [hdim]; exact ha)
    rw [hinj' e]
    exact hab₀
  exact hR.le_of_sing hG hs ⟨t, rfl⟩ ⟨t', rfl⟩ h

/-- **The entrance path poset of the shrunk open star is `Set.Iic x'`.** -/
def cshrinkFPosIso (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfinσ : (range σ).Finite) :
    FPos (cshrink E).tot ≃o Iic x' where
  toEquiv := Equiv.ofBijective (fun t => ⟨cshrinkSheet hC hE E t, cshrinkSheet_le hC hE E t⟩)
    ⟨fun _ _ e => cshrinkSheet_injective hC hE E (congrArg Subtype.val e), fun e =>
      let ⟨t, ht⟩ := exists_cshrinkSheet hC hE E e.2; ⟨t, Subtype.ext ht⟩⟩
  map_rel_iff' := cshrinkSheet_le_iff hC hE E hB hL hfinσ

@[simp] lemma cshrinkFPosIso_val (hB : F.IsBundle) (hL : F.HasSingularLimits)
    (hfinσ : (range σ).Finite) (t : FPos (cshrink E).tot) :
    (cshrinkFPosIso hC hE E hB hL hfinσ t).1 = cshrinkSheet hC hE E t := rfl

/-- **One level of the local brace** (closed families): the entrance path bundle of the shrunk
open star is the restriction of the entrance path bundle of `F` to `Set.Iic x'`. -/
theorem entrIso_cshrink (hB : F.IsBundle) (hL : F.HasSingularLimits) (hfinσ : (range σ).Finite) :
    (cshrink E).EntrIso ((F.entrBundleGen hE).restrict x') (starFPosIso hfinσ (F.fproj x'))
      (cshrinkFPosIso hC hE E hB hL hfinσ) where
  proj_apply _ := Subtype.ext (Subtype.ext rfl)
  frame_iff {y} a b := by
    change a.1.1.2 + 2 * (cstarBand hC hE x').a a.1.1.1 ≤
      b.1.1.2 + 2 * (cstarBand hC hE x').a b.1.1.1 ↔ a.1.1.2 ≤ b.1.1.2
    rw [Fib.fst a, Fib.fst b]
    omega
  dim_eq t := by
    change (if (t.1.2 + 2 * (cstarBand hC hE x').a t.1.1) % 2 = 0 then (1 : Fin 2) else 0) =
      if t.1.2 % 2 = 0 then 1 else 0
    rw [Nat.add_mul_mod_self_left]

end CShrinkPoset

end MeshFamily

end FCT.Mesh
