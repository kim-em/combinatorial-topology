module

public import FCT.Realization.SubdivFlat

/-!
# Towards DD Lemma 4.133: the refined stages

Dorn–Douglas, *Framed combinatorial topology* (DD arXiv:2112.14700), Lemma 4.133 (framed
subdivisions are flat), stated as `FramedSubdivFlat` in `FCT.Realization.CellSubdiv`. DD's outline
refines each stage of `cellMsh X` along the cellwise maps of meshes `cellMsh (Y^{≥ y}) → cellMsh X`.
`FCT.Realization.SubdivFlat` shows that the images of the strata of these pieces partition every
level. This file builds the refined stages as families of 1-meshes: same framing bounds, hence the
same total spaces, and as cuts the images of the cuts of the pieces.

* `sortedAt C j` (the `j`-th element of a finite set of reals), `card_image_eq_of_eq_iff` and
  `sortedAt_image_of_lt_iff` (sorting is transported along a common order pattern).
* **`continuousOn_sortedAt_of_graphs`** (with `card_eq_of_graphs`): if over a set `A` the finite
  sets `C b` are the values of finitely many functions continuous on `A`, any two of which agree
  on all of `A` once they agree at one point, then `C b` has constant size over `A` and its sorted
  elements are continuous on `A`.
* `ClosedCutData ρ` and **`ClosedCutData.toFamily`**: a closed family of 1-meshes over `(B, ρ)`
  given by framing bounds and cut sets of constant size with continuous sorted elements;
  `cutSet_toFamily`, `mem_supp_toFamily`.
* For pieces `c i : F i → F'` (maps of closed 1-mesh families, injective, over injective base
  maps): `MeshFamily.imgCuts c b` (the images of the cuts of the pieces over `b`),
  `finite_imgCuts`, `Hom.lt_of_not_isSing` (images of non-cut points lie strictly inside the
  fibre), `lo_hi_mem_imgCuts` (the framing bounds of `F'` are image cuts, when the pieces cover)
  and **`exists_graphs_imgCuts`**: if a stratification `ρ` of the base of `F'` puts the `ρ`-stratum
  of each `β i v` inside the image of the stratum of `v`, and the images of the total strata of
  the pieces partition the total space of `F'` (`IsImgPartition`), then over each `ρ`-stratum the
  image cuts are continuous graphs in the above sense.
* **`MeshFamily.refineData`** (the refined stage, as `ClosedCutData ρ`), `total_refineData` (its
  total space is that of `F'`) and `cutSet_refineData` (its cuts are the image cuts).

**Not yet done.** Constructibility of the refined stage (lifting inside one piece), the
identification of its total strata with the images of the total strata of the pieces (this needs
preconnected strata), the recursive assembly of the refined tower over the point, and the
identification of its mesh complex with `Y` and its framing.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace FCT.Mesh

/-! ### Sorted finite sets of reals -/

/-- The `j`-th element, from below, of a finite set of reals (`0` past the last). -/
def sortedAt (C : Finset ℝ) (j : ℕ) : ℝ :=
  if h : j < C.card then C.orderEmbOfFin rfl ⟨j, h⟩ else 0

lemma sortedAt_mem {C : Finset ℝ} {j : ℕ} (hj : j < C.card) : sortedAt C j ∈ C := by
  simp only [sortedAt, hj, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem _ _ _

lemma sortedAt_lt {C : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < C.card) :
    sortedAt C i < sortedAt C j := by
  simp only [sortedAt, hij.trans hj, hj, ↓reduceDIte]
  exact (C.orderEmbOfFin rfl).strictMono (show (⟨i, _⟩ : Fin _) < ⟨j, hj⟩ from hij)

lemma sortedAt_eq {C : Finset ℝ} {m : ℕ} (h : C.card = m) {j : ℕ} (hj : j < m) :
    sortedAt C j = C.orderEmbOfFin h ⟨j, hj⟩ := by
  subst h; simp [sortedAt, hj]

lemma sortedAt_zero {C : Finset ℝ} (hC : C.Nonempty) : sortedAt C 0 = C.min' hC := by
  rw [sortedAt_eq rfl hC.card_pos, Finset.orderEmbOfFin_zero rfl hC.card_pos]

lemma sortedAt_last {C : Finset ℝ} (hC : C.Nonempty) :
    sortedAt C (C.card - 1) = C.max' hC := by
  rw [sortedAt_eq rfl (Nat.sub_lt hC.card_pos one_pos),
    Finset.orderEmbOfFin_last rfl hC.card_pos]

/-- **Images of finite families with the same equality pattern have the same size.** -/
lemma card_image_eq_of_eq_iff {κ : Type*} [Fintype κ] {g g' : κ → ℝ}
    (h : ∀ k k', g k = g k' ↔ g' k = g' k') :
    (Finset.univ.image g').card = (Finset.univ.image g).card := by
  classical
  have key : ∀ {g g' : κ → ℝ}, (∀ k k', g k = g k' ↔ g' k = g' k') →
      (Finset.univ.image g').card ≤ (Finset.univ.image g).card := fun {g g'} h => by
    refine Finset.card_le_card_of_surjOn
      (fun y => if hy : ∃ k, g k = y then g' hy.choose else 0) ?_
    rintro _ hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨g k, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    have hk : ∃ k', g k' = g k := ⟨k, rfl⟩
    simp only [hk, ↓reduceDIte]
    exact (h _ _).1 hk.choose_spec
  exact le_antisymm (key h) (key fun k k' => (h k k').symm)

/-- **Sorting is transported along a common order pattern**: if `g` and `g'` order their indices
the same way, the `j`-th element of the image of `g'` is `g' k` whenever the `j`-th element of
the image of `g` is `g k`. -/
lemma sortedAt_image_of_lt_iff {κ : Type*} [Fintype κ] {g g' : κ → ℝ}
    (h : ∀ k k', g k < g k' ↔ g' k < g' k') {j : ℕ} {k : κ}
    (hk : sortedAt (Finset.univ.image g) j = g k) (hj : j < (Finset.univ.image g).card) :
    sortedAt (Finset.univ.image g') j = g' k := by
  classical
  have heq : ∀ k k', g k = g k' ↔ g' k = g' k' := fun k k' => by
    rw [← not_iff_not, ← Ne, ← Ne, ne_iff_lt_or_gt, ne_iff_lt_or_gt, h, h]
  set s := Finset.univ.image g
  set m := s.card
  have hc : (Finset.univ.image g').card = m := card_image_eq_of_eq_iff heq
  have hsk : ∀ i : Fin m, ∃ k, g k = s.orderEmbOfFin rfl i := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem rfl i)
    exact ⟨k, hk⟩
  choose e he using hsk
  have hmono : StrictMono fun i => g' (e i) := fun i i' hii' => by
    refine (h _ _).1 ?_
    rw [he, he]
    exact (s.orderEmbOfFin rfl).strictMono hii'
  have hu := Finset.orderEmbOfFin_unique hc
    (f := fun i => g' (e i)) (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hmono
  rw [sortedAt_eq hc hj, ← hu]
  refine ((heq _ _).1 ?_)
  rw [he, ← hk, sortedAt_eq rfl hj]

universe u v

variable {B : Type u} [TopologicalSpace B]

omit [TopologicalSpace B] in
lemma card_eq_of_graphs {A : Set B} {C : B → Finset ℝ} {κ : Type*} [Fintype κ] {f : κ → B → ℝ}
    (hC : ∀ b ∈ A, C b = Finset.univ.image (f · b))
    (hag : ∀ k k', ∀ b ∈ A, ∀ b' ∈ A, f k b = f k' b → f k b' = f k' b') {b b' : B}
    (hb : b ∈ A) (hb' : b' ∈ A) : (C b).card = (C b').card := by
  rw [hC b hb, hC b' hb']
  exact (card_image_eq_of_eq_iff fun k k' => ⟨hag k k' b hb b' hb', hag k k' b' hb' b hb⟩).symm

/-- **Sorted cuts of continuous graphs are continuous**: if over `A` the finite sets `C b` are the
values at `b` of finitely many functions continuous on `A`, any two of which agree everywhere on
`A` once they agree at one point, then the `j`-th element of `C b` is continuous on `A`. Near a
point the order pattern of the functions is constant, so the `j`-th element is one of them. -/
theorem continuousOn_sortedAt_of_graphs {A : Set B} {C : B → Finset ℝ} {κ : Type*} [Fintype κ]
    {f : κ → B → ℝ} (hf : ∀ k, ContinuousOn (f k) A)
    (hC : ∀ b ∈ A, C b = Finset.univ.image (f · b))
    (hag : ∀ k k', ∀ b ∈ A, ∀ b' ∈ A, f k b = f k' b → f k b' = f k' b') (j : ℕ) :
    ContinuousOn (fun b => sortedAt (C b) j) A := by
  intro b₀ hb₀
  by_cases hj : j < (C b₀).card
  · have hmem : sortedAt (C b₀) j ∈ Finset.univ.image (f · b₀) := hC b₀ hb₀ ▸ sortedAt_mem hj
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
    have hk' : sortedAt (C b₀) j = f k b₀ := hk.symm
    have hpat : ∀ᶠ b in 𝓝[A] b₀, b ∈ A ∧ ∀ kk : κ × κ,
        (f kk.1 b₀ < f kk.2 b₀ ↔ f kk.1 b < f kk.2 b) := by
      refine eventually_mem_nhdsWithin.and (Filter.eventually_all.2 fun kk => ?_)
      rcases lt_trichotomy (f kk.1 b₀) (f kk.2 b₀) with hlt | heq | hgt
      · filter_upwards [Filter.Tendsto.eventually_lt (hf kk.1 b₀ hb₀) (hf kk.2 b₀ hb₀) hlt]
          with b hb
        exact iff_of_true hlt hb
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [heq, hag kk.1 kk.2 b₀ hb₀ b hb heq]
        exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · filter_upwards [Filter.Tendsto.eventually_lt (hf kk.2 b₀ hb₀) (hf kk.1 b₀ hb₀) hgt]
          with b hb
        exact iff_of_false (not_lt.2 hgt.le) (not_lt.2 hb.le)
    refine (hf k b₀ hb₀).congr_of_eventuallyEq ?_ hk'
    filter_upwards [hpat] with b ⟨hb, hpb⟩
    change sortedAt (C b) j = f k b
    rw [hC b hb]
    rw [hC b₀ hb₀] at hj hk'
    exact sortedAt_image_of_lt_iff (fun k k' => hpb (k, k')) hk' hj
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) continuousWithinAt_const ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hj' : ¬ j < (C b).card := by rwa [card_eq_of_graphs hC hag hb hb₀]
      simp only [sortedAt, hj', ↓reduceDIte]
    · simp only [sortedAt, hj, ↓reduceDIte]

variable {R : Type v}

/-- **Data of a closed family of 1-meshes given by its cut sets** over `(B, ρ)`: framing bounds
`lo ≤ hi`, and finite cut sets `C b ⊆ [lo b, hi b]` containing both bounds, of constant size over
each stratum, whose sorted elements are continuous on each stratum. -/
structure ClosedCutData (ρ : B → R) where
  /-- The lower framing bound. -/
  lo : B → ℝ
  /-- The upper framing bound. -/
  hi : B → ℝ
  /-- The cut set of the fibre over a point. -/
  C : B → Finset ℝ
  lo_mem : ∀ b, lo b ∈ C b
  hi_mem : ∀ b, hi b ∈ C b
  mem_Icc : ∀ b, ∀ y ∈ C b, lo b ≤ y ∧ y ≤ hi b
  card_eq : ∀ b b', ρ b = ρ b' → (C b).card = (C b').card
  continuousOn_lo : ∀ r, ContinuousOn lo (ρ ⁻¹' {r})
  continuousOn_hi : ∀ r, ContinuousOn hi (ρ ⁻¹' {r})
  continuousOn_cut : ∀ r j, ContinuousOn (fun b => sortedAt (C b) j) (ρ ⁻¹' {r})

namespace ClosedCutData

variable {ρ : B → R} (D : ClosedCutData ρ)

open Classical in
/-- The number of cuts over a stratum. -/
def ncut (r : R) : ℕ := if h : ∃ b, ρ b = r then (D.C h.choose).card else 0

lemma ncut_eq (b : B) : D.ncut (ρ b) = (D.C b).card := by
  have h : ∃ b', ρ b' = ρ b := ⟨b, rfl⟩
  rw [ncut, dite_eq_left_of_eq_true (eq_true h)]
  exact D.card_eq _ _ h.choose_spec

/-- **The closed family of 1-meshes with cut sets `C`.** -/
def toFamily : MeshFamily ρ where
  lo := D.lo
  hi := D.hi
  loClosed _ := True
  hiClosed _ := True
  ncut := D.ncut
  cut _ j b := sortedAt (D.C b) j
  lo_le_hi b := (D.mem_Icc b _ (D.lo_mem b)).2
  closed_of_eq _ _ := ⟨trivial, trivial⟩
  cut_lt b _ _ hij hj := sortedAt_lt hij (by rwa [D.ncut_eq] at hj)
  cut_mem b _ hi := by
    rw [D.ncut_eq] at hi
    obtain ⟨h₁, h₂⟩ := D.mem_Icc b _ (sortedAt_mem hi)
    exact ⟨h₁.lt_or_eq.imp id fun h => ⟨trivial, h.symm⟩,
      h₂.lt_or_eq.imp id fun h => ⟨trivial, h⟩⟩
  lo_cut b _ := by
    rw [D.ncut_eq]
    refine ⟨Finset.card_pos.2 ⟨_, D.lo_mem b⟩, ?_⟩
    rw [sortedAt_zero ⟨_, D.lo_mem b⟩]
    exact le_antisymm (Finset.min'_le _ _ (D.lo_mem b))
      (Finset.le_min' _ _ _ fun y hy => (D.mem_Icc b y hy).1)
  hi_cut b _ := by
    rw [D.ncut_eq]
    refine ⟨Finset.card_pos.2 ⟨_, D.lo_mem b⟩, ?_⟩
    rw [sortedAt_last ⟨_, D.lo_mem b⟩]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy => (D.mem_Icc b y hy).2)
      (Finset.le_max' _ _ (D.hi_mem b))
  continuousOn_lo := D.continuousOn_lo
  continuousOn_hi := D.continuousOn_hi
  continuousOn_cut r j _ := D.continuousOn_cut r j

@[simp] lemma toFamily_lo : D.toFamily.lo = D.lo := rfl

@[simp] lemma toFamily_hi : D.toFamily.hi = D.hi := rfl

/-- The cut set of the fibre over `b` is `C b`. -/
theorem cutSet_toFamily (b : B) : D.toFamily.cutSet b = D.C b := by
  ext y
  rw [MeshFamily.mem_cutSet]
  change (∃ i < D.ncut (ρ b), sortedAt (D.C b) i = y) ↔ _
  rw [D.ncut_eq]
  refine ⟨fun ⟨i, hi, hy⟩ => hy ▸ sortedAt_mem hi, fun hy => ?_⟩
  have : y ∈ Set.range ((D.C b).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨i, rfl⟩ := this
  exact ⟨i, i.2, by rw [sortedAt_eq rfl i.2]⟩

/-- The fibres are the closed intervals `[lo b, hi b]`. -/
lemma mem_supp_toFamily {b : B} {y : ℝ} : y ∈ D.toFamily.supp b ↔ D.lo b ≤ y ∧ y ≤ D.hi b :=
  ⟨fun h => ⟨D.toFamily.lo_le_of_mem h, D.toFamily.le_hi_of_mem h⟩, fun h =>
    ⟨h.1.lt_or_eq.imp id fun h => ⟨trivial, h.symm⟩, h.2.lt_or_eq.imp id fun h => ⟨trivial, h⟩⟩⟩

end ClosedCutData

/-! ### The cuts of a stage refined by images of pieces -/

universe w

namespace MeshFamily

variable {ι : Type w} {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {F' : MeshFamily σ'} {B : ι → Type u} [∀ i, TopologicalSpace (B i)] {S : ι → Type v}
  {σ : ∀ i, B i → S i} {F : ∀ i, MeshFamily (σ i)} {β : ∀ i, StratMap (σ i) σ'}

/-- **The image cuts over `b`**: the heights over `b` of the images of the cuts of the pieces
`c i : F i → F'`. -/
def imgCuts (c : ∀ i, Hom (F i) F' (β i)) (b : B') : Set ℝ :=
  {y | ∃ i, ∃ p : (F i).total, (F i).IsSing ((F i).tot p) ∧ ((c i).toFun p).1 = (b, y)}

/-- Two points of one singular sheet over one base point are equal. -/
lemma eq_of_isSing {X : Type*} [TopologicalSpace X] {I : Type*} {τ : X → I} {G : MeshFamily τ} {p p' : G.total}
    (hs : G.IsSing (G.tot p)) (ht : G.tot p = G.tot p') (hb : p.1.1 = p'.1.1) : p = p' := by
  obtain ⟨m, -, hm⟩ := hs
  have h₁ := (G.tot_eq_sing_iff (p := p)).1 (Prod.ext rfl hm)
  have h₂ := (G.tot_eq_sing_iff (p := p')).1 (by rw [← ht]; exact Prod.ext rfl hm)
  exact Subtype.ext (Prod.ext hb (by rw [h₁.2.2, h₂.2.2, hb]))

variable (c : ∀ i, Hom (F i) F' (β i))

/-- **An image of a singular sheet meets each fibre at most once.** -/
lemma Hom.eq_of_isSing (hβ : ∀ i, Function.Injective (β i).toFun) {i : ι} {p p' : (F i).total}
    (hs : (F i).IsSing ((F i).tot p)) (ht : (F i).tot p = (F i).tot p')
    (hb : ((c i).toFun p).1.1 = ((c i).toFun p').1.1) : (c i).toFun p = (c i).toFun p' := by
  rw [(c i).fst, (c i).fst] at hb
  rw [MeshFamily.eq_of_isSing hs ht (hβ i hb)]

theorem finite_imgCuts [Finite ι] (hβ : ∀ i, Function.Injective (β i).toFun) (b : B') :
    (imgCuts c b).Finite := by
  have hsub : imgCuts c b ⊆ ⋃ i, (fun p : (F i).total => ((c i).toFun p).1.2) ''
      {p | (F i).IsSing ((F i).tot p) ∧ (β i).toFun p.1.1 = b} := by
    rintro y ⟨i, p, hp, hpy⟩
    refine mem_iUnion.2 ⟨i, p, ⟨hp, ?_⟩, congrArg Prod.snd hpy⟩
    rw [← (c i).fst, hpy]
  refine (finite_iUnion fun i => Set.Finite.image _ ?_).subset hsub
  refine Set.Finite.of_finite_image (f := fun p : (F i).total => p.1) ?_
    Subtype.val_injective.injOn
  refine ((Set.Subsingleton.finite (s := (β i).toFun ⁻¹' {b})
    fun v hv v' hv' => hβ i (hv.trans hv'.symm)).biUnion fun v _ =>
      (Set.finite_singleton v).prod ((F i).cutSet v).finite_toSet).subset ?_
  rintro _ ⟨p, ⟨hs, hb⟩, rfl⟩
  exact mem_iUnion₂.2 ⟨p.1.1, hb, rfl, Finset.mem_coe.2 ((F i).isSing_tot_iff p |>.1 hs)⟩

/-- **Images of non-cut points lie strictly inside the fibre**: a levelwise injective map of a
closed family sends a point that is not a cut strictly between the framing bounds of the target,
since the images of the bottom and top cut of its fibre lie below and above it. -/
theorem Hom.lt_of_not_isSing {i : ι} (hFi : (F i).IsClosedBundle)
    (hc : Function.Injective (c i).toFun) {p : (F i).total} (hs : ¬ (F i).IsSing ((F i).tot p)) :
    F'.lo ((c i).toFun p).1.1 < ((c i).toFun p).1.2 ∧
      ((c i).toFun p).1.2 < F'.hi ((c i).toFun p).1.1 := by
  set v := p.1.1
  have hcut : ∀ y ∈ (F i).cutSet v, y ≠ p.1.2 := fun y hy he =>
    hs (((F i).isSing_tot_iff p).2 (he ▸ hy))
  have hfst : ∀ q : (F i).total, q.1.1 = v → ((c i).toFun q).1.1 = ((c i).toFun p).1.1 :=
    fun q hq => by rw [(c i).fst, (c i).fst, hq]
  have hne : ∀ q : (F i).total, q.1.1 = v → q.1.2 ≠ p.1.2 →
      ((c i).toFun q).1.2 ≠ ((c i).toFun p).1.2 := fun q hq hqp h =>
    hqp (congrArg (fun z : (F i).total => z.1.2)
      (hc (Subtype.ext (Prod.ext (hfst q hq) h))))
  obtain ⟨hl₀, hl⟩ := (F i).lo_cut v (hFi.2 v).1
  obtain ⟨hh₀, hh⟩ := (F i).hi_cut v (hFi.2 v).2
  let ql : (F i).total := ⟨(v, (F i).lo v), lo_mem_supp hFi.2 v⟩
  let qh : (F i).total := ⟨(v, (F i).hi v), hi_mem_supp hFi.2 v⟩
  have hlc : (F i).lo v ≠ p.1.2 := hcut _ ((F i).mem_cutSet.2 ⟨0, hl₀, hl⟩)
  have hhc : (F i).hi v ≠ p.1.2 := hcut _ ((F i).mem_cutSet.2 ⟨_, Nat.sub_lt hh₀ one_pos, hh⟩)
  have h₁ := (c i).mono ql p rfl ((F i).lo_le_of_mem p.2)
  have h₂ := (c i).mono p qh rfl ((F i).le_hi_of_mem p.2)
  have hl' := F'.lo_le_of_mem ((c i).toFun ql).2
  have hh' := F'.le_hi_of_mem ((c i).toFun qh).2
  rw [hfst ql rfl] at hl'
  rw [hfst qh rfl] at hh'
  exact ⟨hl'.trans_lt (lt_of_le_of_ne h₁ (hne ql rfl hlc)),
    (lt_of_le_of_ne h₂ (hne qh rfl hhc).symm).trans_le hh'⟩

theorem lo_hi_mem_imgCuts (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
    (hc : ∀ i, Function.Injective (c i).toFun) (hcov : ∀ z : F'.total, ∃ i p, (c i).toFun p = z)
    (b : B') : F'.lo b ∈ imgCuts c b ∧ F'.hi b ∈ imgCuts c b := by
  obtain ⟨i, p, hp⟩ := hcov ⟨(b, F'.lo b), lo_mem_supp hF'.2 b⟩
  obtain ⟨j, q, hq⟩ := hcov ⟨(b, F'.hi b), hi_mem_supp hF'.2 b⟩
  refine ⟨⟨i, p, by_contra fun hs => ?_, congrArg Subtype.val hp⟩,
    ⟨j, q, by_contra fun hs => ?_, congrArg Subtype.val hq⟩⟩
  · have := (Hom.lt_of_not_isSing c (hF i) (hc i) hs).1
    rw [hp] at this
    exact lt_irrefl _ this
  · have := (Hom.lt_of_not_isSing c (hF j) (hc j) hs).2
    rw [hq] at this
    exact lt_irrefl _ this

theorem mem_Icc_of_mem_imgCuts {b : B'} {y : ℝ} (hy : y ∈ imgCuts c b) :
    F'.lo b ≤ y ∧ y ≤ F'.hi b := by
  obtain ⟨i, p, -, hp⟩ := hy
  have h := ((c i).toFun p).2
  change ((c i).toFun p).1.2 ∈ F'.supp ((c i).toFun p).1.1 at h
  rw [hp] at h
  exact ⟨F'.lo_le_of_mem h, F'.le_hi_of_mem h⟩

/-- **The image cuts over a refined stratum are continuous graphs.** Let `ρ` be a stratification
of the base of `F'` such that the `ρ`-stratum of a point `β i v` lies in the image of the stratum
of `v`, and let the images of the total strata of the pieces partition the total space of `F'`.
Then over the `ρ`-stratum `A` of `b₀` the image cuts are the values of finitely many functions
continuous on `A` (one for each image cut over `b₀`: follow its image stratum), any two of which
agree everywhere on `A` once they agree at one point. -/
theorem exists_graphs_imgCuts [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B']
    (hβ : ∀ i, Function.Injective (β i).toFun) {R : Type*} (ρ : B' → R)
    (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) (b₀ : B') :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → B' → ℝ), (∀ k, ContinuousOn (g k) (ρ ⁻¹' {ρ b₀})) ∧
      (∀ b ∈ ρ ⁻¹' {ρ b₀}, (finite_imgCuts c hβ b).toFinset = Finset.univ.image (g · b)) ∧
      ∀ k k', ∀ b ∈ ρ ⁻¹' {ρ b₀}, ∀ b' ∈ ρ ⁻¹' {ρ b₀}, g k b = g k' b → g k b' = g k' b' := by
  classical
  set A := ρ ⁻¹' {ρ b₀}
  have hex : ∀ i (p : (F i).total), ((c i).toFun p).1.1 = b₀ → ∀ b ∈ A,
      ∃ q : (F i).total, ((c i).toFun q).1.1 = b ∧ (F i).tot q = (F i).tot p := by
    intro i p hp b hb
    have : ρ b = ρ ((β i).toFun p.1.1) := by rw [← (c i).fst, hp]; exact hb
    obtain ⟨v', hv', hbv'⟩ := hρ i p.1.1 b this
    obtain ⟨q, hq, hqt⟩ := (F i).exists_tot_eq p (b := v') hv'
    exact ⟨q, by rw [(c i).fst, hq, hbv'], hqt⟩
  have hy : ∀ y : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset}, ∃ i, ∃ p : (F i).total,
      (F i).IsSing ((F i).tot p) ∧ ((c i).toFun p).1 = (b₀, y.1) := fun y =>
    (finite_imgCuts c hβ b₀).mem_toFinset.1 y.2
  choose I P hPs hPb using hy
  have hP₀ : ∀ y, ((c (I y)).toFun (P y)).1.1 = b₀ := fun y => congrArg Prod.fst (hPb y)
  let g : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset} → B' → ℝ := fun y b =>
    if h : ∃ q : (F (I y)).total, ((c (I y)).toFun q).1.1 = b ∧ (F (I y)).tot q = (F (I y)).tot (P y)
    then ((c (I y)).toFun h.choose).1.2 else 0
  have hval : ∀ y (q : (F (I y)).total), (F (I y)).tot q = (F (I y)).tot (P y) →
      g y ((c (I y)).toFun q).1.1 = ((c (I y)).toFun q).1.2 := by
    intro y q hq
    have h : ∃ q' : (F (I y)).total, ((c (I y)).toFun q').1.1 = ((c (I y)).toFun q).1.1 ∧
        (F (I y)).tot q' = (F (I y)).tot (P y) := ⟨q, rfl, hq⟩
    simp only [g, h, ↓reduceDIte]
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    rw [Hom.eq_of_isSing c hβ (by rw [h₂]; exact hPs y) (h₂.trans hq.symm) h₁]
  refine ⟨_, inferInstance, g, fun y => ?_, fun b hb => ?_, fun y y' b hb b' hb' hbb => ?_⟩
  · -- continuity: follow the cut through the inverse of the closed embedding `β i`
    obtain ⟨m, hm, hm2⟩ := hPs y
    set i := I y
    set s := ((F i).tot (P y)).1
    have emb := (β i).continuous.isClosedEmbedding (hβ i)
    let H := emb.isEmbedding.toHomeomorph
    have hrange : ∀ b ∈ A, b ∈ range (β i).toFun := fun b hb => by
      obtain ⟨q, hq, -⟩ := hex i (P y) (hP₀ y) b hb
      exact ⟨q.1.1, by rw [← (c i).fst, hq]⟩
    let v : A → B i := fun a => H.symm ⟨a.1, hrange a.1 a.2⟩
    have hβv : ∀ a, (β i).toFun (v a) = a.1 := fun a =>
      congrArg Subtype.val (H.apply_symm_apply ⟨a.1, hrange a.1 a.2⟩)
    have hσv : ∀ a, σ i (v a) = s := fun a => by
      obtain ⟨q, hq, hqt⟩ := hex i (P y) (hP₀ y) a.1 a.2
      have : v a = q.1.1 := hβ i (by rw [hβv, ← (c i).fst, hq])
      rw [this]
      exact congrArg Prod.fst hqt
    have hcv : Continuous v :=
      H.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
    let pt : A → (F i).total := fun a => ⟨(v a, (F i).cut s m (v a)), by
      have h := (F i).cut_mem (v a) (i := m) (by rw [hσv]; exact hm)
      rw [hσv] at h
      show (F i).cut s m (v a) ∈ (F i).supp (v a)
      simp only [MeshFamily.supp, Set.mem_ofPred_eq, hσv]
      exact h⟩
    have hpt : Continuous pt := (hcv.prodMk (((F i).continuousOn_cut s m hm).comp_continuous hcv
      fun a => hσv a)).subtype_mk _
    have hpts : ∀ a, (F i).tot (pt a) = (F i).tot (P y) := fun a =>
      ((F i).tot_eq_sing_iff.2 ⟨hσv a, hm, rfl⟩).trans (Prod.ext rfl hm2.symm)
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict (g y) = fun a => ((c i).toFun (pt a)).1.2 := by
      funext a
      have h := hval y (pt a) (hpts a)
      have h' : ((c i).toFun (pt a)).1.1 = a.1 := by rw [(c i).fst]; exact hβv a
      rw [h'] at h
      exact h
    rw [this]
    exact continuous_snd.comp (continuous_subtypeVal.comp ((c i).continuous.comp hpt))
  · ext z
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨j, q, hqs, hqz⟩
      have hqb : ((c j).toFun q).1.1 = b := congrArg Prod.fst hqz
      have : ρ b₀ = ρ ((β j).toFun q.1.1) := by rw [← (c j).fst, hqb]; exact hb.symm
      obtain ⟨v'', hv'', hbv''⟩ := hρ j q.1.1 b₀ this
      obtain ⟨q'', hq'', hq''t⟩ := (F j).exists_tot_eq q (b := v'') hv''
      have hq''b : ((c j).toFun q'').1.1 = b₀ := by rw [(c j).fst, hq'', hbv'']
      have hmem : ((c j).toFun q'').1.2 ∈ (finite_imgCuts c hβ b₀).toFinset :=
        (finite_imgCuts c hβ b₀).mem_toFinset.2
          ⟨j, q'', by rw [hq''t]; exact hqs, Prod.ext hq''b rfl⟩
      set y : {y // y ∈ (finite_imgCuts c hβ b₀).toFinset} := ⟨_, hmem⟩
      refine ⟨y, Finset.mem_univ _, ?_⟩
      have hPq : (c (I y)).toFun (P y) = (c j).toFun q'' :=
        Subtype.ext ((hPb y).trans (Prod.ext hq''b.symm rfl))
      obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
      obtain ⟨x₂, hx₂t, hx₂⟩ := hT.2 (I y) j (P y) q'' hPq q₁ hq₁t
      beta_reduce at hx₂t hx₂
      have hx₂q : (c j).toFun x₂ = (c j).toFun q :=
        Hom.eq_of_isSing c hβ (by rw [hx₂t, hq''t]; exact hqs) (hx₂t.trans hq''t)
          (by rw [← hx₂, hq₁, hqb])
      have h := hval y q₁ hq₁t
      rw [hq₁] at h
      rw [h, hx₂, hx₂q]
      exact congrArg Prod.snd hqz
    · rintro ⟨y, -, rfl⟩
      obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
      have h := hval y q₁ hq₁t
      rw [hq₁] at h
      exact ⟨I y, q₁, by rw [hq₁t]; exact hPs y, Prod.ext hq₁ h.symm⟩
  · obtain ⟨q₁, hq₁, hq₁t⟩ := hex (I y) (P y) (hP₀ y) b hb
    obtain ⟨q₂, hq₂, hq₂t⟩ := hex (I y') (P y') (hP₀ y') b hb
    obtain ⟨q₁', hq₁', hq₁'t⟩ := hex (I y) (P y) (hP₀ y) b' hb'
    have h₁ := hval y q₁ hq₁t
    have h₂ := hval y' q₂ hq₂t
    rw [hq₁] at h₁
    rw [hq₂] at h₂
    have h₁₂ : (c (I y)).toFun q₁ = (c (I y')).toFun q₂ :=
      Subtype.ext (Prod.ext (hq₁.trans hq₂.symm) (h₁.symm.trans (hbb.trans h₂)))
    obtain ⟨x, hxt, hx⟩ := hT.2 (I y) (I y') q₁ q₂ h₁₂ q₁' (hq₁'t.trans hq₁t.symm)
    beta_reduce at hxt hx
    have h₃ := hval y q₁' hq₁'t
    have h₄ := hval y' x (hxt.trans hq₂t)
    rw [hq₁'] at h₃
    rw [← hx, hq₁'] at h₄
    rw [h₃, h₄, hx]

variable [Finite ι] [∀ i, CompactSpace (B i)] [T2Space B'] {R : Type*} {ρ : B' → R}

/-- **The refined cut data of a stage** (step L2 of DD's outline for Lemma 4.133): the closed
family over `(B', ρ)` with the framing bounds of `F'` and with the image cuts of the pieces
`c i : F i → F'` as cuts. Over each `ρ`-stratum the image cuts are continuous graphs
(`exists_graphs_imgCuts`), so their number is constant and their sorted values are continuous. -/
def refineData (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
    (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
    (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
    (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot)) : ClosedCutData ρ where
  lo := F'.lo
  hi := F'.hi
  C b := (finite_imgCuts c hβ b).toFinset
  lo_mem b := (Set.Finite.mem_toFinset _).2 (lo_hi_mem_imgCuts c hF' hF hc hT.1 b).1
  hi_mem b := (Set.Finite.mem_toFinset _).2 (lo_hi_mem_imgCuts c hF' hF hc hT.1 b).2
  mem_Icc b _ hy := mem_Icc_of_mem_imgCuts c ((Set.Finite.mem_toFinset _).1 hy)
  card_eq b b' h := by
    obtain ⟨κ, _, g, -, hC, hag⟩ := exists_graphs_imgCuts c hβ ρ hρ hT b
    exact card_eq_of_graphs hC hag rfl h.symm
  continuousOn_lo _ := hF'.1.continuous_lo.continuousOn
  continuousOn_hi _ := hF'.1.continuous_hi.continuousOn
  continuousOn_cut r j := by
    by_cases h : ∃ b₀, ρ b₀ = r
    · obtain ⟨b₀, rfl⟩ := h
      obtain ⟨κ, _, g, hg, hC, hag⟩ := exists_graphs_imgCuts c hβ ρ hρ hT b₀
      exact continuousOn_sortedAt_of_graphs hg hC hag j
    · have : ρ ⁻¹' {r} = ∅ := eq_empty_of_forall_notMem fun b hb => h ⟨b, hb⟩
      rw [this]
      exact continuousOn_empty _

variable (hF' : F'.IsClosedBundle) (hF : ∀ i, (F i).IsClosedBundle)
  (hβ : ∀ i, Function.Injective (β i).toFun) (hc : ∀ i, Function.Injective (c i).toFun)
  (hρ : ∀ i v b', ρ b' = ρ ((β i).toFun v) → ∃ v', σ i v' = σ i v ∧ (β i).toFun v' = b')
  (hT : IsImgPartition (fun i => (c i).toFun) (fun i => (F i).tot))

/-- The refined stage has the same total space as `F'`. -/
theorem total_refineData : (refineData c hF' hF hβ hc hρ hT).toFamily.total = F'.total := by
  ext q
  exact (ClosedCutData.mem_supp_toFamily _).trans (mem_supp_iff_of_closed hF'.2).symm

/-- The cuts of the refined stage over `b` are the image cuts over `b`. -/
theorem cutSet_refineData (b : B') :
    ((refineData c hF' hF hβ hc hρ hT).toFamily.cutSet b : Set ℝ) = imgCuts c b := by
  rw [ClosedCutData.cutSet_toFamily]
  exact Set.Finite.coe_toFinset _

end MeshFamily

end FCT.Mesh
