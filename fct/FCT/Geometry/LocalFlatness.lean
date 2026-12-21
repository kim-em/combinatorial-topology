module

public import FCT.Geometry.ClosedCells
public import FCT.Geometry.DualCellFlat
public import FCT.Geometry.StarChart
public import FCT.Geometry.Tangle

/-!
# Realised marked sets are flat exactly at standard links (Wei Prop 3.12)

Let `T` be a fibrewise open tower over a one-point base, `c` its cubical completion and `Q` an
upper set of old cells.  At an old cell `x ∈ Q` of dimension `d` (the total dimension of its
dimension signature) the upper link `spanned (Ioi (i x))` is a PL `(d-1)`-sphere by the sphere
clause of Prop 3.7 (`STower.completion_standardSpherePair`).  If moreover `d ≤ m` and the lower
link pair `(spanned (Iio (i x)), spanned (i Q ∩ Iio (i x)))` is a standard `(n − d, m − d)` sphere
pair, then the marked image of `Q` is locally flat in dimensions `(n, m)` in the old part at every
point of the stratum image of `x` (`STower.locallyFlatAt_stratumImage_of_link`), by the join chart
of the open star (`FCT.Geometry.locallyFlatAt_cellsOf_of_links`).

So standard lower links at every marked cell make the marked set flat
(`STower.isFlatMarked_of_links`), and make an `(m, n)`-CMD a tangle
(`LSTower.isTangle_of_links`).  This is the sufficiency half of Wei's Prop 3.12
(`chapterTwo_local_flatness_iff`, statement only), read in the order-complex realisation of the
completion, with the lower links taken in the completion (where `Iio (i x)` is the image of
`Iio x`, since `range i` is a lower set).

Conversely, flatness at the vertex of `i x` forces `d ≤ m` and a standard lower link pair
(`STower.link_of_locallyFlatAt_stratumImage`), by the link of a flat vertex and desuspension
(`FCT.Geometry.links_of_locallyFlatAt`).  Flatness at any one point of the stratum image already
does (`STower.link_of_locallyFlatAt_mem_stratumImage`), since the push map of the open star moves
that point to the vertex (`FCT.Geometry.links_of_locallyFlatAt_mem_dualCell`); so flatness at one
point of a stratum is flatness along it (`STower.locallyFlatAt_stratumImage_of_mem`).  So
Prop 3.12 holds as an equivalence, stratum by stratum
(`STower.locallyFlatAt_stratumImage_iff_link`), for the whole marked set
(`STower.isFlatMarked_iff_links`) and for tangles (`LSTower.isTangle_iff_links`).
-/

@[expose] public section

open Set CategoryTheory FCT.Geometry

namespace FCT.Truss

/-- The total dimension of a signature of length `n` is at most `n`. -/
lemma totalDim_le {n : ℕ} (s : Fin n → Fin 2) : totalDim s ≤ n := by
  unfold totalDim
  calc ∑ i, (s i : ℕ) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (s i).2
    _ = n := by simp

namespace STower

open STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}

/-- **Standard lower links give flat charts** (Wei Prop 3.12, sufficiency, at one cell).  In the
cubical completion of a fibrewise open tower over a one-point base, let `x` be a cell of an upper
set `Q` with dimension `d ≤ m`.  If the lower link of `i x` with the cells of `i Q` is a standard
`(n − d, m − d)` sphere pair, then the marked image of `Q` is locally flat in the old part in
dimensions `(n, m)` at every point of the stratum image of `x`. -/
theorem locallyFlatAt_stratumImage_of_link (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {x : F} (hx : x ∈ Q) {m : ℕ}
    (hd : totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m)
    (hlink : StandardSpherePair (spanned (Iio (T.completion.incl x)))
      (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
      (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
      (m - totalDim (T.completion.tower.dimSig (T.completion.incl x))))
    {p : T.completion.space} (hp : p ∈ T.completion.stratumImage x) :
    LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p n m := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  set c := T.completion
  have hL := T.isLowerSet_range_completion_incl hT
  have hK : ∀ y y', y ≤ y' → y' < c.incl x → y ∈ c.incl '' Q → y' ∈ c.incl '' Q := by
    rintro _ y' hyy' hy'z ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hL hy'z.le (mem_range_self x)
    exact ⟨w, hQ (c.incl_le_iff.1 hyy') hv, rfl⟩
  have hdn := totalDim_le (c.tower.dimSig (c.incl x))
  have h := locallyFlatAt_cellsOf_of_links hL (mem_range_self x) (mem_image_of_mem _ hx) hK
    (completion_standardSpherePair T (c.incl x)) hlink hp
  rwa [Nat.add_sub_cancel' hdn, Nat.add_sub_cancel' hd] at h

/-- **Flatness along a stratum gives a standard lower link** (Wei Prop 3.12, necessity, at one
cell).  If the marked image of an upper set `Q` is locally flat in the old part in dimensions
`(n, m)` at the points of the stratum image of `x ∈ Q` (already at the vertex of `i x` suffices),
then `d ≤ m` and the lower link pair of `i x` is a standard `(n − d, m − d)` sphere pair. -/
theorem link_of_locallyFlatAt_stratumImage (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {x : F} (hx : x ∈ Q) {m : ℕ}
    (h : ∀ p ∈ T.completion.stratumImage x,
      LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p n m) :
    totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
        (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
        (m - totalDim (T.completion.tower.dimSig (T.completion.incl x))) := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  set c := T.completion
  have hL := T.isLowerSet_range_completion_incl hT
  have hK : ∀ y y', y ≤ y' → y' < c.incl x → y ∈ c.incl '' Q → y' ∈ c.incl '' Q := by
    rintro _ y' hyy' hy'z ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hL hy'z.le (mem_range_self x)
    exact ⟨w, hQ (c.incl_le_iff.1 hyy') hv, rfl⟩
  exact links_of_locallyFlatAt (openStar_subset_cellsOf hL (mem_range_self x)) (fun _ _ => Iff.rfl)
    (mem_image_of_mem _ hx) hK (completion_standardSpherePair T (c.incl x))
    (h _ (vertex_mem_dualCell _))

/-- **Flatness at one point of a stratum gives a standard lower link.**  As
`link_of_locallyFlatAt_stratumImage`, from flatness at a single point of the stratum image of `x`:
the upper link of `i x` is a PL sphere, so flatness at one point of its dual cell is flatness at
its vertex (`FCT.Geometry.links_of_locallyFlatAt_mem_dualCell`). -/
theorem link_of_locallyFlatAt_mem_stratumImage (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {x : F} (hx : x ∈ Q) {m : ℕ} {p : T.completion.space}
    (hp : p ∈ T.completion.stratumImage x)
    (h : LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p n m) :
    totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
        (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
        (m - totalDim (T.completion.tower.dimSig (T.completion.incl x))) := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  set c := T.completion
  have hL := T.isLowerSet_range_completion_incl hT
  have hK : ∀ y y', y ≤ y' → y' < c.incl x → y ∈ c.incl '' Q → y' ∈ c.incl '' Q := by
    rintro _ y' hyy' hy'z ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hL hy'z.le (mem_range_self x)
    exact ⟨w, hQ (c.incl_le_iff.1 hyy') hv, rfl⟩
  exact links_of_locallyFlatAt_mem_dualCell (openStar_subset_cellsOf hL (mem_range_self x))
    (fun _ _ => Iff.rfl) (mem_image_of_mem _ hx) hK (completion_standardSpherePair T (c.incl x))
    hp h

/-- **Flatness at one point of a stratum is flatness along it.** -/
theorem locallyFlatAt_stratumImage_of_mem (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {x : F} (hx : x ∈ Q) {m : ℕ} {p : T.completion.space}
    (hp : p ∈ T.completion.stratumImage x)
    (h : LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p n m) :
    ∀ p' ∈ T.completion.stratumImage x,
      LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p' n m := by
  obtain ⟨hd, hl⟩ := link_of_locallyFlatAt_mem_stratumImage T hT hQ hx hp h
  exact fun p' hp' => locallyFlatAt_stratumImage_of_link T hT hQ hx hd hl hp'

/-- **Wei Prop 3.12, one stratum at a time**: the marked image of `Q` is locally flat in
dimensions `(n, m)` along the stratum image of `x ∈ Q` exactly when `d ≤ m` and the lower link pair
of `i x` is a standard `(n − d, m − d)` sphere pair. -/
theorem locallyFlatAt_stratumImage_iff_link (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {x : F} (hx : x ∈ Q) {m : ℕ} :
    (∀ p ∈ T.completion.stratumImage x,
      LocallyFlatAt T.completion.oldPart (T.completion.markedImage Q) p n m) ↔
    totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
        (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
        (m - totalDim (T.completion.tower.dimSig (T.completion.incl x))) :=
  ⟨link_of_locallyFlatAt_stratumImage T hT hQ hx,
    fun h _ hp => locallyFlatAt_stratumImage_of_link T hT hQ hx h.1 h.2 hp⟩

/-- **Standard lower links make the marked set flat** (Wei Prop 3.12, sufficiency). -/
theorem isFlatMarked_of_links (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {m : ℕ}
    (h : ∀ x ∈ Q, totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (T.completion.incl x)))
        (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
        (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
        (m - totalDim (T.completion.tower.dimSig (T.completion.incl x)))) :
    T.completion.IsFlatMarked Q n m := by
  intro p hp
  obtain ⟨x, hx, hpx⟩ := hp
  exact locallyFlatAt_stratumImage_of_link T hT hQ hx (h x hx).1 (h x hx).2 hpx.symm

/-- **Wei Prop 3.12** (`chapterTwo_local_flatness_iff`): the marked image of an upper set `Q` is
flat in dimensions `(n, m)` exactly when every `x ∈ Q` has `d ≤ m` and a standard
`(n − d, m − d)` lower link pair. -/
theorem isFlatMarked_iff_links (T : STower B n F) (hT : T.IsFibOpen) {Q : Set F}
    (hQ : IsUpperSet Q) {m : ℕ} :
    T.completion.IsFlatMarked Q n m ↔
      ∀ x ∈ Q, totalDim (T.completion.tower.dimSig (T.completion.incl x)) ≤ m ∧
        StandardSpherePair (spanned (Iio (T.completion.incl x)))
          (spanned (T.completion.incl '' Q ∩ Iio (T.completion.incl x)))
          (n - totalDim (T.completion.tower.dimSig (T.completion.incl x)))
          (m - totalDim (T.completion.tower.dimSig (T.completion.incl x))) := by
  refine ⟨fun h x hx => link_of_locallyFlatAt_stratumImage T hT hQ hx fun p hp => h p ?_,
    isFlatMarked_of_links T hT hQ⟩
  exact ⟨x, hx, hp.symm⟩

end STower

namespace LSTower

open STower.Completion

universe u

variable {B : PartOrd.{u}} [Finite B] [Subsingleton B] {n : ℕ}

/-- **A CMD with standard lower links at its marked cells is a tangle** (Wei Prop 3.12,
sufficiency, in the form used by Def 3.26). -/
theorem isTangle_of_links (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m)
    (h : ∀ x ∈ marked A.label,
      totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (A.tower.completion.incl x)))
        (spanned (A.tower.completion.incl '' marked A.label ∩ Iio (A.tower.completion.incl x)))
        (n - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)))
        (m - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)))) :
    A.IsTangle m :=
  ⟨hcmd, STower.isFlatMarked_of_links A.tower hA (isUpperSet_marked A.label) h⟩

/-- **A CMD is a tangle exactly when its marked cells have standard lower links** (Wei
Prop 3.12, in the form used by Def 3.26). -/
theorem isTangle_iff_links (A : LSTower B n Bool) (hA : A.tower.IsFibOpen) {m : ℕ}
    (hcmd : A.IsCMDmn m) :
    A.IsTangle m ↔ ∀ x ∈ marked A.label,
      totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)) ≤ m ∧
      StandardSpherePair (spanned (Iio (A.tower.completion.incl x)))
        (spanned (A.tower.completion.incl '' marked A.label ∩ Iio (A.tower.completion.incl x)))
        (n - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x)))
        (m - totalDim (A.tower.completion.tower.dimSig (A.tower.completion.incl x))) :=
  ⟨fun h => (STower.isFlatMarked_iff_links A.tower hA (isUpperSet_marked A.label)).1 h.2,
    isTangle_of_links A hA hcmd⟩

end LSTower

end FCT.Truss
