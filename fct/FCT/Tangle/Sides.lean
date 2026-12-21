module

public import FCT.Truss.ClassifierBaseChange
public import FCT.Truss.NormalTower
public import FCT.Truss.StratifiedNormalForm
public import FCT.Geometry.IntervalCompletion

/-!
# Sides of towers (Wei Def 4.1–4.3)

The **sides** of a tower in direction `n + 1` are the towers that sit over the two frame ends of
the fibres of level `n + 1` (Wei's thesis, Def 4.2, TT `CategoricalSides.lean` `side`,
`sideTower`, `sideTotal`; statements only).  For a tower over a point the sides in direction `1`
are the source and the target (Def 4.3).

## Main declarations

* `IsBordism.rel_fmin`, `IsBordism.rel_fmax`: a bordism of open 1-trusses relates the frame-first
  elements, and the frame-last elements.  So a bundle with open fibres has two **end sections**
  `Bundle.endSec p ho e : B →o E` (`FrameEnd.lower`, `FrameEnd.upper`), sections of the projection
  that reflect the order (`Bundle.endSec_le_endSec_iff`).
* Surgery on snoc towers.  `STower.append S U : STower B (n + k) F` stacks a tower `U` over the top
  total poset of `S`; `STower.lowerPart k T`, `STower.upperPart k T` split a tower of height `n + k`
  at level `n`, and `append_lowerPart_upperPart` puts it back together.
* Base change.  `STower.pull U G : STower E' k (pullTop U G)` pulls a tower over `E` back along
  `G : E' →o E`, with the map of top total posets `pullMap U G`.  Fibres are those of `U`
  (`IsFibOpen.pull`).  If `G` reflects the order, so does `pullMap U G`
  (`pullMap_le_pullMap_iff`), and its range is the preimage of the range of `G` under the
  projection (`range_pullMap`).
* **`STower.side e n k T hT : STower B (n + k) (sideTop e n k T hT)`** for a fibrewise open
  tower of height `n + 1 + k`: keep the lower `n` levels and pull the upper `k` levels back along
  the end section `e` of level `n + 1`.  The **side inclusion** `sideIncl` reflects the order
  (`sideIncl_le_sideIncl_iff`, Wei `sideTotal_le_iff`) and its range is the set of cells whose
  image in level `n + 1` is the `e`-end of its fibre (`range_sideIncl`, Wei `sideTotal_range`).
  Sides are fibrewise open (`isFibOpen_side`).
* `LSTower.side`, with the label restricted along `sideIncl` (Wei `side`); `LSTower.source` and
  `LSTower.target` are the sides in direction `1` (Def 4.3).
* Refinements (Def 4.1).  **`LSTower.IsTop.of_coarsening`**: if `c : A → D` is a labelled
  coarsening and `R` is a normal form of `D`, then `c` followed by `R` is a normal form of `A`; so
  a tower and its refinements have the same normal form up to unique isomorphism
  (`LSTower.exists_isIso_of_coarsening`, Wei `refinement_normal_form`).

Heights are written `n + 1 + k`, as in Wei, so that the recursion over the `k` upper levels is
structural and no cast is needed.  W's tower is over a point; here the base is any poset.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

/-! ### End sections -/

/-- The two frame ends of a 1-truss. -/
inductive FrameEnd : Type
  /-- The frame-first end. -/
  | lower
  /-- The frame-last end. -/
  | upper
  deriving DecidableEq

namespace OneTrussStr

variable {T : Type*} [PartialOrder T] (X : OneTrussStr T)

/-- The frame end `e` of a 1-truss. -/
noncomputable def frameEnd : FrameEnd → T
  | .lower => X.fmin
  | .upper => X.fmax

@[simp] lemma frameEnd_lower : X.frameEnd .lower = X.fmin := rfl
@[simp] lemma frameEnd_upper : X.frameEnd .upper = X.fmax := rfl

/-- The ends of an open 1-truss are regular. -/
lemma dim_frameEnd {X : OneTrussStr T} (hX : X.IsOpen) (e : FrameEnd) : X.dim (X.frameEnd e) = 1 := by
  cases e
  · exact (lOpen_iff_dim_fmin X).1 ((isOpen_iff X).1 hX).1
  · exact (rOpen_iff_dim_fmax X).1 ((isOpen_iff X).1 hX).2

end OneTrussStr

namespace IsBordism

variable {T : Type*} [PartialOrder T] {S : Type*} [PartialOrder S] {X : OneTrussStr T}
  {Y : OneTrussStr S} {R : T → S → Prop}

open OneTrussStr

/-- **A bordism of open 1-trusses relates the frame-first elements.**  The regular end of `Y` has
a regular partner `a`; if `a` were not the end of `X`, the singular successor of the end of `X`
would meet a singular element of `Y` after the end of `Y`, against bimonotonicity. -/
theorem rel_fmin (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) : R X.fmin Y.fmin := by
  have hXa : X.dim X.fmin = 1 := X.dim_frameEnd hX .lower
  have hYb : Y.dim Y.fmin = 1 := Y.dim_frameEnd hY .lower
  obtain ⟨a', -, hRa'⟩ := hR.reg_exists Y.fmin hYb
  by_cases h : a' = X.fmin
  · exact h ▸ hRa'
  exfalso
  have hlt : X.FLT X.fmin a' := X.fLT_of_fLE_of_ne (X.fmin_fLE a') (Ne.symm h)
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT hlt
  have hc0 : X.dim c = 0 := by
    rcases X.dim_eq_zero_or_one c with h0 | h1
    · exact h0
    · exact absurd (h1.trans hXa.symm) (X.dim_ne_of_fAdj (Or.inl hc)).symm
  have hfc : X.fmin ≤ c := (X.le_iff).2 (Or.inr ⟨Or.inl hc, hXa⟩)
  obtain ⟨d, hd, hRd⟩ := hR.sing_exists c hc0
  have hYlt : Y.FLT Y.fmin d :=
    Y.fLT_of_fLE_of_ne (Y.fmin_fLE d) (Y.ne_of_dim_eq_zero_of_dim_eq_one hd hYb).symm
  exact hR.bimono hlt hYlt (hR.mono hfc le_rfl hRd) hRa'

/-- **A bordism of open 1-trusses relates the frame-last elements.** -/
theorem rel_fmax (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) : R X.fmax Y.fmax := by
  have hXa : X.dim X.fmax = 1 := X.dim_frameEnd hX .upper
  have hYb : Y.dim Y.fmax = 1 := Y.dim_frameEnd hY .upper
  obtain ⟨a', -, hRa'⟩ := hR.reg_exists Y.fmax hYb
  by_cases h : a' = X.fmax
  · exact h ▸ hRa'
  exfalso
  have hlt : X.FLT a' X.fmax := X.fLT_of_fLE_of_ne (X.fLE_fmax a') h
  obtain ⟨c, hc, -⟩ := X.exists_fCov_of_fLT' hlt
  have hc0 : X.dim c = 0 := by
    rcases X.dim_eq_zero_or_one c with h0 | h1
    · exact h0
    · exact absurd (h1.trans hXa.symm) (X.dim_ne_of_fAdj (Or.inl hc))
  have hfc : X.fmax ≤ c := (X.le_iff).2 (Or.inr ⟨Or.inr hc, hXa⟩)
  obtain ⟨d, hd, hRd⟩ := hR.sing_exists c hc0
  have hYlt : Y.FLT d Y.fmax :=
    Y.fLT_of_fLE_of_ne (Y.fLE_fmax d) (Y.ne_of_dim_eq_zero_of_dim_eq_one hd hYb)
  exact hR.bimono hlt hYlt hRa' (hR.mono hfc le_rfl hRd)

/-- A bordism of open 1-trusses relates the frame ends `e`. -/
theorem rel_frameEnd (hR : IsBordism X Y R) (hX : X.IsOpen) (hY : Y.IsOpen) (e : FrameEnd) :
    R (X.frameEnd e) (Y.frameEnd e) := by
  cases e
  · exact hR.rel_fmin hX hY
  · exact hR.rel_fmax hX hY

end IsBordism

namespace Bundle

variable {B : Type*} [PartialOrder B] {E : Type*} [PartialOrder E] (p : Bundle B E)

/-- The **end section** `e` of a bundle with open fibres: every point goes to the `e`-end of its
fibre.  It is monotone since arrow bordisms of open fibres relate ends (`IsBordism.rel_frameEnd`). -/
noncomputable def endSec (ho : ∀ x, (p.fibre x).IsOpen) (e : FrameEnd) : B →o E where
  toFun x := ((p.fibre x).frameEnd e).1
  monotone' _ _ h := (p.arrow h).rel_frameEnd (ho _) (ho _) e

variable {p} {ho : ∀ x, (p.fibre x).IsOpen} {e : FrameEnd}

@[simp] lemma proj_endSec (x : B) : p.proj (p.endSec ho e x) = x := ((p.fibre x).frameEnd e).2

/-- End sections reflect the order. -/
lemma endSec_le_endSec_iff {x y : B} : p.endSec ho e x ≤ p.endSec ho e y ↔ x ≤ y :=
  ⟨fun h => by simpa using p.proj.monotone h, fun h => (p.endSec ho e).monotone h⟩

/-- The range of an end section is the set of `e`-ends of fibres. -/
lemma mem_range_endSec {f : E} :
    f ∈ Set.range (p.endSec ho e) ↔ f = ((p.fibre (p.proj f)).frameEnd e).1 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h : p.proj (p.endSec ho e x) = x := proj_endSec x
    change ((p.fibre x).frameEnd e).1 = ((p.fibre (p.proj (p.endSec ho e x))).frameEnd e).1
    rw [h]
  · intro h
    exact ⟨p.proj f, h.symm⟩

end Bundle

/-! ### Surgery on snoc towers -/

namespace STower

variable {B : PartOrd.{u}}

/-- **Stacking**: a tower `U` over the top total poset of `S`, on top of `S`. -/
def append {n : ℕ} {E : PartOrd.{u}} (S : STower B n E) :
    {k : ℕ} → {F : PartOrd.{u}} → STower E k F → STower B (n + k) F
  | 0, _, base => S
  | _ + 1, _, snoc U q => snoc (append S U) q

@[simp] lemma append_base {n : ℕ} {E : PartOrd.{u}} (S : STower B n E) : S.append base = S := rfl

@[simp] lemma append_snoc {n k : ℕ} {E E' F : PartOrd.{u}} (S : STower B n E) (U : STower E k E')
    (q : Bundle E' F) : S.append (snoc U q) = snoc (S.append U) q := rfl

/-- The total poset of level `n` of a tower of height `n + k`. -/
def midTop : {n : ℕ} → (k : ℕ) → {F : PartOrd.{u}} → STower B (n + k) F → PartOrd.{u}
  | _, 0, F, _ => F
  | _, k + 1, _, T => midTop k T.lower

/-- The lower `n` levels of a tower of height `n + k`. -/
def lowerPart : {n : ℕ} → (k : ℕ) → {F : PartOrd.{u}} → (T : STower B (n + k) F) →
    STower B n (midTop k T)
  | _, 0, _, T => T
  | _, k + 1, _, T => lowerPart k T.lower

/-- The upper `k` levels of a tower of height `n + k`, as a tower over the total poset of
level `n`. -/
def upperPart : {n : ℕ} → (k : ℕ) → {F : PartOrd.{u}} → (T : STower B (n + k) F) →
    STower (midTop k T) k F
  | _, 0, _, _ => base
  | _, k + 1, _, T => snoc (upperPart k T.lower) T.topBundle

/-- **Splitting and stacking are inverse.** -/
theorem append_lowerPart_upperPart {n : ℕ} :
    ∀ (k : ℕ) {F : PartOrd.{u}} (T : STower B (n + k) F),
      (lowerPart k T).append (upperPart k T) = T
  | 0, _, _ => rfl
  | k + 1, _, T => by
    change snoc ((lowerPart k T.lower).append (upperPart k T.lower)) T.topBundle = T
    rw [append_lowerPart_upperPart k T.lower, snoc_unsnoc]

/-- The projection of a stacked tower is the composite projection. -/
lemma proj_append {n : ℕ} {E : PartOrd.{u}} (S : STower B n E) :
    ∀ {k : ℕ} {F : PartOrd.{u}} (U : STower E k F), (S.append U).proj = S.proj.comp U.proj
  | 0, _, base => rfl
  | _ + 1, _, snoc U q => by
    simp only [append_snoc, proj_snoc, proj_append S U]
    rfl

/-- The projection of a positive-height tower through its lower tower. -/
lemma proj_eq_lower {n : ℕ} {F : PartOrd.{u}} (T : STower B (n + 1) F) :
    T.proj = T.lower.proj.comp T.topBundle.proj := by
  cases T; rfl

/-- The projection factors through level `n`. -/
lemma proj_eq_lowerPart_upperPart {n : ℕ} :
    ∀ (k : ℕ) {F : PartOrd.{u}} (T : STower B (n + k) F),
      T.proj = (lowerPart k T).proj.comp (upperPart k T).proj
  | 0, _, _ => rfl
  | k + 1, _, T => by
    rw [proj_eq_lower T, proj_eq_lowerPart_upperPart k T.lower]
    rfl

/-- A stacked tower is fibrewise open iff both pieces are. -/
lemma isFibOpen_append {n : ℕ} {E : PartOrd.{u}} (S : STower B n E) :
    ∀ {k : ℕ} {F : PartOrd.{u}} (U : STower E k F),
      (S.append U).IsFibOpen ↔ S.IsFibOpen ∧ U.IsFibOpen
  | 0, _, base => by simp [IsFibOpen]
  | _ + 1, _, snoc U q => by
    simp only [append_snoc, IsFibOpen, isFibOpen_append S U, and_assoc]

lemma IsFibOpen.lowerPart {n k : ℕ} {F : PartOrd.{u}} {T : STower B (n + k) F}
    (hT : T.IsFibOpen) : (STower.lowerPart k T).IsFibOpen := by
  rw [← append_lowerPart_upperPart k T, isFibOpen_append] at hT
  exact hT.1

lemma IsFibOpen.upperPart {n k : ℕ} {F : PartOrd.{u}} {T : STower B (n + k) F}
    (hT : T.IsFibOpen) : (STower.upperPart k T).IsFibOpen := by
  rw [← append_lowerPart_upperPart k T, isFibOpen_append] at hT
  exact hT.2

/-! ### Base change -/

/-- The top total poset and the top map of a pulled-back tower. -/
def pullData : {k : ℕ} → {E F : PartOrd.{u}} → STower E k F → {E' : PartOrd.{u}} → (E' →o E) →
    Σ F' : PartOrd.{u}, F' →o F
  | 0, _, _, base, E', G => ⟨E', G⟩
  | _ + 1, _, _, snoc U q, _, G =>
    ⟨PartOrd.of (Bundle.PullTotal q (pullData U G).2), q.pullSnd (pullData U G).2⟩

variable {k : ℕ} {E F E' : PartOrd.{u}}

/-- The top total poset of the pullback of `U` along `G`. -/
abbrev pullTop (U : STower E k F) (G : E' →o E) : PartOrd.{u} := (pullData U G).1

/-- The map of top total posets of the pullback of `U` along `G`. -/
abbrev pullMap (U : STower E k F) (G : E' →o E) : pullTop U G →o F := (pullData U G).2

/-- **The pullback of a snoc tower** along a monotone map of bases: level by level, each bundle
along the top map of the pullback below it. -/
def pull : {k : ℕ} → {E F : PartOrd.{u}} → (U : STower E k F) → {E' : PartOrd.{u}} →
    (G : E' →o E) → STower E' k (pullTop U G)
  | 0, _, _, base, _, _ => base
  | _ + 1, _, _, snoc U q, _, G => snoc (pull U G) (q.pullback (pullMap U G))

@[simp] lemma pull_snoc {E'' : PartOrd.{u}} (U : STower E k E'') (q : Bundle E'' F) (G : E' →o E) :
    (snoc U q).pull G = snoc (U.pull G) (q.pullback (U.pullMap G)) := rfl

/-- The pullback lies over the base map. -/
lemma proj_pullMap : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    (G : E' →o E) (z : pullTop U G), U.proj (pullMap U G z) = G ((U.pull G).proj z)
  | 0, _, _, base, _, _, _ => rfl
  | _ + 1, _, _, snoc U q, _, G, z => by
    change U.proj (q.proj z.1.2) = G ((U.pull G).proj z.1.1)
    rw [← z.2]
    exact proj_pullMap U G z.1.1

/-- If the base map reflects the order, so does the top map of the pullback. -/
lemma pullMap_le_pullMap_iff : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F)
    {E' : PartOrd.{u}} (G : E' →o E), (∀ a b, G a ≤ G b ↔ a ≤ b) →
    ∀ z w : pullTop U G, pullMap U G z ≤ pullMap U G w ↔ z ≤ w
  | 0, _, _, base, _, _, hG, z, w => hG z w
  | _ + 1, _, _, snoc U q, _, G, hG, z, w => by
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have := q.proj.monotone h
    change q.proj z.1.2 ≤ q.proj w.1.2 at this
    rw [← z.2, ← w.2] at this
    exact (pullMap_le_pullMap_iff U G hG _ _).1 this

/-- The range of the top map of a pullback is the preimage of the range of the base map. -/
lemma range_pullMap : ∀ {k : ℕ} {E F : PartOrd.{u}} (U : STower E k F) {E' : PartOrd.{u}}
    (G : E' →o E), Set.range (pullMap U G) = U.proj ⁻¹' Set.range G
  | 0, _, _, base, _, _ => rfl
  | _ + 1, _, _, snoc U q, _, G => by
    ext f
    constructor
    · rintro ⟨z, rfl⟩
      change U.proj (q.proj z.1.2) ∈ Set.range G
      rw [← z.2, proj_pullMap]
      exact ⟨_, rfl⟩
    · intro hf
      change U.proj (q.proj f) ∈ Set.range G at hf
      have : q.proj f ∈ Set.range (pullMap U G) := by rw [range_pullMap U G]; exact hf
      obtain ⟨z, hz⟩ := this
      exact ⟨⟨(z, f), hz⟩, rfl⟩

/-- Pullbacks of fibrewise open towers are fibrewise open: the fibres are the same. -/
lemma IsFibOpen.pull : ∀ {k : ℕ} {E F : PartOrd.{u}} {U : STower E k F} {E' : PartOrd.{u}}
    (G : E' →o E), U.IsFibOpen → (U.pull G).IsFibOpen
  | 0, _, _, base, _, _, _ => trivial
  | _ + 1, _, _, snoc U q, _, G, h =>
    ⟨IsFibOpen.pull G h.1, fun x => (h.2 _).of_iso (q.pullFibreTrussIso (pullMap U G) x)⟩

/-! ### Sides -/

variable (e : FrameEnd) (n k : ℕ)

/-- The end section of level `n + 1`, along which a side pulls back the upper levels. -/
noncomputable def sideSec (T : STower B (n + 1 + k) F) (hT : T.IsFibOpen) :
    (lowerPart k T).lowerTop →o midTop k T :=
  (lowerPart k T).topBundle.endSec (by
    have h := hT.lowerPart (k := k)
    rw [← snoc_unsnoc (lowerPart k T)] at h
    exact h.2) e

/-- The top total poset of the side `e` in direction `n + 1`. -/
noncomputable abbrev sideTop (T : STower B (n + 1 + k) F) (hT : T.IsFibOpen) : PartOrd.{u} :=
  pullTop (upperPart k T) (sideSec e n k T hT)

/-- **The side** `e` of `T` in direction `n + 1` (Wei Def 4.2): the lower `n` levels, with the
upper `k` levels pulled back along the end section `e` of level `n + 1`. -/
noncomputable def side (T : STower B (n + 1 + k) F) (hT : T.IsFibOpen) :
    STower B (n + k) (sideTop e n k T hT) :=
  (lowerPart k T).lower.append ((upperPart k T).pull (sideSec e n k T hT))

/-- **The side inclusion**, the map of top total posets from the side into the tower. -/
noncomputable abbrev sideIncl (T : STower B (n + 1 + k) F) (hT : T.IsFibOpen) :
    sideTop e n k T hT →o F :=
  pullMap (upperPart k T) (sideSec e n k T hT)

variable {e n k}

/-- **The side inclusion reflects the order** (Wei `sideTotal_le_iff`). -/
theorem sideIncl_le_sideIncl_iff {T : STower B (n + 1 + k) F} {hT : T.IsFibOpen}
    (z w : sideTop e n k T hT) : sideIncl e n k T hT z ≤ sideIncl e n k T hT w ↔ z ≤ w :=
  pullMap_le_pullMap_iff _ _ (fun _ _ => Bundle.endSec_le_endSec_iff) z w

lemma sideIncl_injective {T : STower B (n + 1 + k) F} {hT : T.IsFibOpen} :
    Function.Injective (sideIncl e n k T hT) := fun z w h =>
  le_antisymm ((sideIncl_le_sideIncl_iff z w).1 h.le) ((sideIncl_le_sideIncl_iff w z).1 h.ge)

/-- **The cells of the side** (Wei `sideTotal_range`): the cells of `T` whose image in level
`n + 1` is the `e`-end of its fibre. -/
theorem range_sideIncl {T : STower B (n + 1 + k) F} {hT : T.IsFibOpen} (f : F) :
    f ∈ Set.range (sideIncl e n k T hT) ↔
      (upperPart k T).proj f = (((lowerPart k T).topBundle.fibre
        ((lowerPart k T).topBundle.proj ((upperPart k T).proj f))).frameEnd e).1 := by
  rw [range_pullMap, Set.mem_preimage]
  exact Bundle.mem_range_endSec

/-- Sides of fibrewise open towers are fibrewise open. -/
theorem isFibOpen_side {T : STower B (n + 1 + k) F} (hT : T.IsFibOpen) :
    (side e n k T hT).IsFibOpen := by
  have hl := hT.lowerPart (k := k)
  rw [← snoc_unsnoc (lowerPart k T)] at hl
  exact (isFibOpen_append _ _).2 ⟨hl.1, hT.upperPart.pull _⟩

/-- The side lies over the same base: projecting a side cell to the base is projecting its
image in `T`. -/
theorem proj_sideIncl {T : STower B (n + 1 + k) F} {hT : T.IsFibOpen} (z : sideTop e n k T hT) :
    T.proj (sideIncl e n k T hT z) = (side e n k T hT).proj z := by
  rw [proj_eq_lowerPart_upperPart k T, side, proj_append]
  change (lowerPart k T).proj ((upperPart k T).proj (pullMap _ _ z)) = _
  rw [proj_pullMap, proj_eq_lower (lowerPart k T)]
  change (lowerPart k T).lower.proj ((lowerPart k T).topBundle.proj (sideSec e n k T hT _)) = _
  unfold sideSec
  rw [Bundle.proj_endSec]
  rfl

end STower

/-! ### Labelled sides, source and target -/

namespace LSTower

variable {B : PartOrd.{u}} {C : Type u₁} [Category.{v₁} C]

/-- **The labelled side** `e` of `A` in direction `n + 1` (Wei `side`): the side tower with the
labels of its cells in `A`. -/
noncomputable def side (e : FrameEnd) (n k : ℕ) (A : LSTower B (n + 1 + k) C)
    (hA : A.tower.IsFibOpen) : LSTower B (n + k) C where
  top := STower.sideTop e n k A.tower hA
  tower := STower.side e n k A.tower hA
  label := (STower.sideIncl e n k A.tower hA).monotone.functor ⋙ A.label

/-- The **source** of a tower of height `1 + k`: its side `lower` in direction `1` (Wei Def 4.3).
Over a point base this is the tower over the frame-first point of the bottom fibre. -/
noncomputable abbrev source {k : ℕ} (A : LSTower B (0 + 1 + k) C) (hA : A.tower.IsFibOpen) :
    LSTower B (0 + k) C :=
  side .lower 0 k A hA

/-- The **target** of a tower of height `1 + k`: its side `upper` in direction `1`. -/
noncomputable abbrev target {k : ℕ} (A : LSTower B (0 + 1 + k) C) (hA : A.tower.IsFibOpen) :
    LSTower B (0 + k) C :=
  side .upper 0 k A hA

/-! ### Refinements (Def 4.1) -/

variable {n : ℕ} {A D : LSTower B n C}

/-- **A refinement has the normal form of its coarsening**: if `c : A → D` is a labelled coarsening
and `R` is a terminal outgoing coarsening of `D`, then `c` followed by `R` is terminal for `A`. -/
theorem IsTop.of_coarsening (c : Coarsening A D) {R : Out D} (hR : IsTop R) :
    IsTop (⟨R.tgt, c.comp R.map⟩ : Out A) := by
  intro Q
  obtain ⟨N, hN⟩ := LSTower.exists_isTop' A
  obtain ⟨h, eh⟩ := hN ⟨R.tgt, c.comp R.map⟩
  obtain ⟨g, hhg, -⟩ := (isNormal_tgt_of_isTop hR).isIso ⟨N.tgt, h⟩
  obtain ⟨k, ek⟩ := hN Q
  refine ⟨k.comp g, Coarsening.ext fun a => ?_⟩
  have e1 := congrArg (fun d : Coarsening A N.tgt => d.toFun a) ek
  have e2 := congrArg (fun d : Coarsening A N.tgt => d.toFun a) eh
  have e3 := congrArg (fun d : Coarsening R.tgt R.tgt => d.toFun (R.map.toFun (c.toFun a))) hhg
  simp only [Coarsening.comp_toFun, Coarsening.id_toFun] at e1 e2 e3 ⊢
  rw [e1, ← e2, e3]

/-- **Refinements have isomorphic normal forms** (Wei `refinement_normal_form`): for a labelled
coarsening `A → D` and normal forms `R` of `A` and `R'` of `D`, there is a unique isomorphism
`R.tgt → R'.tgt` compatible with the coarsenings. -/
theorem exists_isIso_of_coarsening (c : Coarsening A D) {R : Out A} (hR : IsTop R) {R' : Out D}
    (hR' : IsTop R') :
    ∃! h : Coarsening R.tgt R'.tgt, R.map.comp h = c.comp R'.map ∧ h.IsIso :=
  existsUnique_iso_of_isTop (R' := ⟨R'.tgt, c.comp R'.map⟩) hR (IsTop.of_coarsening c hR')

end LSTower

end FCT.Truss
