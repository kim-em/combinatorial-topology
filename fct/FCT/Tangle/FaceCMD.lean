module

public import FCT.Tangle.ReducedGeneration
public import FCT.Tangle.LowerCover
public import FCT.Tangle.Penultimate

/-!
# The faces of a CMD over a point are CMDs of one dimension less (Wei's thesis Thm 4.31)

The source and target of a tower over a one-point base are the upper levels pulled back along an
end section of the bottom bundle.  The end of a fibre is regular, and so face-minimal, so the
pullback, with a unit bundle underneath, is a lower embedding into the tower
(`STower.isLowerEmbOver_sideUnit`).  Lower embeddings keep transverse signatures, and a unit
bundle underneath adds a regular entry, so the transverse signature of a face cell in the tower
is that in the face with a `1` in front (`LSTower.tdimSig_sideIncl`, W
`RegularFibre.transverse_signature` with one regular layer).

* `LSTower.face e k A hA`: the side `e` in direction `1` of `A` of height `0 + 1 + k`, read in
  height `k` (W `Problem.face`, `CategoricalSides.bottomFibre`); `face_eq` compares it with
  `side e 0 k`.
* **`LSTower.isCMDmn_face`** (W `RegularFibre.cmd_fibre`, `Problem.face_cmd`): the faces of an
  `(m + 1, k + 2)`-CMD over a one-point base are `(m, k + 1)`-CMDs.
* **`LSTower.label_face_eq_false`** and `generated_face_of_zero` (W `zero_face_empty`): the
  faces of an `(0, k + 2)`-CMD are unmarked, and over `pointPoset` they are generated.
* `LSTower.isCMDmn_castHeight_iff`.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

/-! ### Reading signatures through a cast of lengths -/

lemma isTransversal_comp_cast {n m : ℕ} (h : n = m) (s : Fin m → Fin 2) :
    IsTransversal (s ∘ Fin.cast h) ↔ IsTransversal s := by
  subst h; rfl

lemma totalDim_comp_cast {n m : ℕ} (h : n = m) (s : Fin m → Fin 2) :
    totalDim (s ∘ Fin.cast h) = totalDim s := by
  subst h; rfl

namespace Bundle

variable {B X : Type u} [PartialOrder B] [PartialOrder X]

/-- An end section, as a map over the identity from the unit bundle. -/
noncomputable def endSecHom (q : Bundle B X) (ho : ∀ x, (q.fibre x).IsOpen) (e : FrameEnd) :
    HomOver (unit B) q OrderHom.id where
  toFun := q.endSec ho e
  proj_toFun _ := proj_endSec _
  frame_mono x s t _ := by
    obtain rfl : s = t := Subtype.ext (s.2.trans t.2.symm)
    exact (q.fibre _).fLE_refl _

lemma dim_endSec (q : Bundle B X) (ho : ∀ x, (q.fibre x).IsOpen) (e : FrameEnd) (b : B) :
    q.dim (q.endSec ho e b) = 1 := by
  change q.dim ((q.fibre b).frameEnd e).1 = 1
  rw [← q.dim_eq_fibre ((q.fibre b).frameEnd e)]
  exact OneTrussStr.dim_frameEnd (ho b) e

variable {E F : Type u} [PartialOrder E] [PartialOrder F]

/-- **Pulling back along a lower embedding of bases gives a lower embedding.** -/
lemma isLowerEmb_pullbackFst (p : Bundle E F) (a : B →o E) (ha : ∀ x y, a x ≤ a y → x ≤ y)
    (hl : IsLowerSet (Set.range a)) : (pullbackFst p a).IsLowerEmb where
  le_of_le z w h := by
    refine ⟨ha _ _ ?_, h⟩
    rw [z.2, w.2]
    exact p.proj.monotone h
  isLowerSet f g hgf hf := by
    obtain ⟨z, rfl⟩ := hf
    have : p.proj g ∈ Set.range a := hl (p.proj.monotone hgf) ⟨z.1.1, z.2⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨⟨(x, g), hx⟩, rfl⟩
  dim_eq z := by
    obtain ⟨⟨x, f⟩, hz⟩ := z
    change p.dim f = (p.fibre (a x)).dim ⟨f, hz.symm⟩
    exact (p.dim_eq_fibre ⟨f, hz.symm⟩).symm

end Bundle

namespace STower

variable {B X : PartOrd.{u}}

/-- **Over a one-point base, an end section is a lower embedding**: the end of a fibre is
regular, so nothing lies strictly below it. -/
lemma _root_.FCT.Truss.Bundle.isLowerEmb_endSecHom [Subsingleton B] (q : Bundle B X) (ho : ∀ x, (q.fibre x).IsOpen)
    (e : FrameEnd) : (q.endSecHom ho e).IsLowerEmb where
  le_of_le _ _ h := (Bundle.endSec_le_endSec_iff (ho := ho) (e := e)).1 h
  isLowerSet f g hgf hf := by
    obtain ⟨b, rfl⟩ := hf
    refine ⟨b, (STower.eq_of_le_of_dimSig (STower.snoc STower.base q) (z := g)
      (w := q.endSec ho e b) hgf fun i => ?_).symm⟩
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    exact Bundle.dim_endSec q ho e b
  dim_eq b := Bundle.dim_endSec q ho e b

/-- **Pullbacks along lower embeddings are lower embeddings.** -/
theorem isLowerEmbOver_pull (s : B →o X) (hs : ∀ x y, s x ≤ s y → x ≤ y)
    (hl : IsLowerSet (Set.range s)) : ∀ {k : ℕ} {F : PartOrd.{u}} (U : STower X k F),
    (U.pull s).IsLowerEmbOver U s (pullMap U s)
  | 0, _, .base => ⟨rfl, hs, hl⟩
  | _ + 1, _, .snoc U q =>
    ⟨pullMap U s, isLowerEmbOver_pull s hs hl U, Bundle.pullbackFst q (pullMap U s), rfl,
      Bundle.isLowerEmb_pullbackFst q _ (fun x y h => (U.isLowerEmbOver_pull s hs hl).le_iff x y |>.1 h)
        (U.isLowerEmbOver_pull s hs hl).isLowerSet_range⟩

/-- The unit bundle maps into a height-one tower over a one-point base by an end section. -/
theorem isLowerEmbOver_unit_endSec [Subsingleton B] (S : STower B (0 + 1) X)
    (ho : ∀ x, (S.topBundle.fibre x).IsOpen) (e : FrameEnd) :
    (STower.snoc S.lower (Bundle.unit S.lowerTop)).IsLowerEmbOver S OrderHom.id
      (S.topBundle.endSec ho e) := by
  cases S with
  | snoc S q =>
    cases S
    exact ⟨OrderHom.id, ⟨rfl, fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩⟩, q.endSecHom ho e, rfl,
      q.isLowerEmb_endSecHom ho e⟩

lemma snoc_heq {a b : ℕ} (hab : a = b) {E F : PartOrd.{u}} (q : Bundle E F) {T₁ : STower B a E}
    {T₂ : STower B b E} (hT : HEq T₁ T₂) : HEq (STower.snoc T₁ q) (STower.snoc T₂ q) := by
  subst hab; cases hT; rfl

/-- A one-level tower stacked under a tower is that tower with the bundle underneath. -/
theorem cons_heq_append {E : PartOrd.{u}} (p : Bundle B E) : ∀ {k : ℕ} {F : PartOrd.{u}}
    (W : STower E k F), HEq (STower.cons p W) ((STower.snoc .base p).append W)
  | 0, _, .base => HEq.rfl
  | _ + 1, _, .snoc W q => snoc_heq (by simp only [Nat.add_eq]; omega) q (cons_heq_append p W)

/-- A unit bundle at the bottom makes the bottom entry of every signature regular. -/
theorem dimSig_snoc_unit_append_zero {L : PartOrd.{u}} (S₀ : STower B 0 L) :
    ∀ {k : ℕ} {F : PartOrd.{u}} (W : STower L k F) (y : F),
      ((STower.snoc S₀ (Bundle.unit L)).append W).dimSig y ⟨0, by omega⟩ = 1
  | 0, _, .base, _ => by simp [Fin.snoc]
  | k + 1, _, .snoc W q, y => by
    rw [STower.append_snoc, STower.dimSig_snoc]
    simp only [Fin.snoc, show (0 : ℕ) < 0 + 1 + k from by omega, dite_true]
    exact dimSig_snoc_unit_append_zero S₀ W (q.proj y)

lemma cast_eq_of_heq {n m : ℕ} (h : n = m) {F : PartOrd.{u}} {T : STower B n F}
    {T' : STower B m F} (hT : HEq T T') : h ▸ T = T' := by
  subst h; exact eq_of_heq hT

end STower

namespace LSTower

variable {B : PartOrd.{u}} {C : Type*} [Category C]

/-- Transverse signatures through a reading of heights. -/
lemma tdimSig_of_heq {n m : ℕ} (h : n = m) {F : PartOrd.{u}} {T₁ : STower B n F}
    {T₂ : STower B m F} (hT : HEq T₁ T₂) (L : F ⥤ C) (y : F) :
    (⟨F, T₁, L⟩ : LSTower B n C).tdimSig y = (⟨F, T₂, L⟩ : LSTower B m C).tdimSig y ∘ Fin.cast h := by
  subst h; cases hT; rfl

lemma tdimSig_castHeight {n m : ℕ} (h : n = m) (A : LSTower B n C) (y : A.top) :
    (A.castHeight h).tdimSig y = A.tdimSig y ∘ Fin.cast h.symm := by
  subst h; rfl

theorem isCMDmn_castHeight_iff {n m k : ℕ} (h : n = m) (A : LSTower B n Bool) :
    (A.castHeight h).IsCMDmn k ↔ A.IsCMDmn k := by
  subst h; rfl

/-- **The face** `e` of a tower of height `0 + 1 + k` (W `Problem.face`): its side `e` in
direction `1`, the upper `k` levels pulled back along the end section `e` of the bottom bundle,
read in height `k`. -/
noncomputable abbrev face (e : FrameEnd) (k : ℕ) (A : LSTower B (0 + 1 + k) C)
    (hA : A.tower.IsFibOpen) : LSTower B k C :=
  (side e 0 k A hA).castHeight (Nat.zero_add k)

theorem isFibOpen_face (e : FrameEnd) (k : ℕ) (A : LSTower B (0 + 1 + k) C)
    (hA : A.tower.IsFibOpen) : (face e k A hA).tower.IsFibOpen :=
  IsFibOpen.castHeight _ (STower.isFibOpen_side hA)

end LSTower

namespace LSTower

variable {B : PartOrd.{0}} {C : Type*} [Category C]

/-- A unit bundle underneath adds a regular entry in front of every transverse signature, read
through the stacking on a height-zero tower. -/
theorem tdimSig_snoc_unit_append {L F : PartOrd.{0}} (S₀ : STower B 0 L) {k : ℕ}
    (W : STower L (k + 1) F) (lab : F ⥤ C) (y : F) :
    (⟨F, (STower.snoc S₀ (Bundle.unit L)).append W, lab⟩ : LSTower B (0 + 1 + (k + 1)) C).tdimSig y =
      Fin.cons (α := fun _ => Fin 2) 1
        (((⟨F, S₀.append W, lab⟩ : LSTower B (0 + (k + 1)) C).castHeight
          (Nat.zero_add _)).tdimSig y) ∘ Fin.cast (by omega) := by
  cases S₀
  have h1 : (⟨F, (STower.snoc STower.base (Bundle.unit B)).append W, lab⟩ :
      LSTower B (0 + 1 + (k + 1)) C).tdimSig y =
        Fin.cons (α := fun _ => Fin 2) 1 ((⟨F, W, lab⟩ : LSTower B (k + 1) C).tdimSig y) ∘
          Fin.cast (by omega) := by
    rw [tdimSig_of_heq (by omega) (STower.cons_heq_append _ W).symm]
    exact congrArg (· ∘ _) (tdimSig_cons (Bundle.isPointRegular_unit B) ⟨F, W, lab⟩ y)
  have h2 : ((⟨F, STower.base.append W, lab⟩ : LSTower B (0 + (k + 1)) C).castHeight
      (Nat.zero_add _)).tdimSig y = (⟨F, W, lab⟩ : LSTower B (k + 1) C).tdimSig y := by
    rw [tdimSig_castHeight, tdimSig_of_heq (by omega) (STower.base_append_heq W)]
    rfl
  exact h1.trans (congrArg (fun t => Fin.cons (α := fun _ => Fin 2) 1 t ∘ Fin.cast _) h2.symm)

variable [Subsingleton B]

/-- **The face with a unit bundle underneath is a lower embedding into the tower.** -/
theorem _root_.FCT.Truss.STower.isLowerEmbOver_sideUnit (e : FrameEnd) (k : ℕ)
    {F : PartOrd.{0}} (T : STower B (0 + 1 + k) F) (hT : T.IsFibOpen) :
    ((STower.snoc (STower.lowerPart k T).lower (Bundle.unit (STower.lowerPart k T).lowerTop)).append
      ((STower.upperPart k T).pull (STower.sideSec e 0 k T hT))).IsLowerEmbOver T OrderHom.id
      (STower.sideIncl e 0 k T hT) := by
  have ho : ∀ x, ((STower.lowerPart k T).topBundle.fibre x).IsOpen := by
    have h := hT.lowerPart (k := k)
    rw [← STower.snoc_unsnoc (STower.lowerPart k T)] at h
    exact h.2
  have hs := STower.isLowerEmbOver_unit_endSec (STower.lowerPart k T) ho e
  have hU := STower.isLowerEmbOver_pull (STower.sideSec e 0 k T hT)
    (fun x y h => (hs.le_iff x y).1 h) hs.isLowerSet_range (STower.upperPart k T)
  have key : ∀ T' : STower B (0 + 1 + k) F, T' = T → ∀ {X : PartOrd.{0}}
      (S : STower B (0 + 1 + k) X) (f : X →o F), S.IsLowerEmbOver T' OrderHom.id f →
        S.IsLowerEmbOver T OrderHom.id f := by
    rintro _ rfl _ _ _ h; exact h
  exact key _ (STower.append_lowerPart_upperPart k T) _ _ (hs.append hU)

/-- **Transverse signatures of face cells** (W `RegularFibre.transverse_signature` with one
regular layer): a `1` in front of the signature in the face. -/
theorem tdimSig_sideIncl (e : FrameEnd) (k : ℕ) (A : LSTower B (0 + 1 + (k + 1)) C)
    (hA : A.tower.IsFibOpen) (y : (face e (k + 1) A hA).top) :
    A.tdimSig (STower.sideIncl e 0 (k + 1) A.tower hA y) =
      Fin.cons (α := fun _ => Fin 2) 1 ((face e (k + 1) A hA).tdimSig y) ∘
        Fin.cast (by omega) := by
  let q : LowerEmb (⟨_, (STower.snoc (STower.lowerPart (k + 1) A.tower).lower
      (Bundle.unit (STower.lowerPart (k + 1) A.tower).lowerTop)).append
        ((STower.upperPart (k + 1) A.tower).pull (STower.sideSec e 0 (k + 1) A.tower hA)),
      (STower.sideIncl e 0 (k + 1) A.tower hA).monotone.functor ⋙ A.label⟩ :
      LSTower B (0 + 1 + (k + 1)) C) A :=
    ⟨STower.sideIncl e 0 (k + 1) A.tower hA, STower.isLowerEmbOver_sideUnit e (k + 1) A.tower hA,
      rfl⟩
  exact (q.tdimSig_map y).trans (tdimSig_snoc_unit_append _ _ _ y)

/-- **The faces of a CMD over a one-point base are CMDs of one dimension less** (W
`RegularFibre.cmd_fibre`, `Problem.face_cmd`). -/
theorem isCMDmn_face (e : FrameEnd) {k m : ℕ} (A : LSTower B (0 + 1 + (k + 1)) Bool)
    (hA : A.tower.IsFibOpen) (h : A.IsCMDmn (m + 1)) : (face e (k + 1) A hA).IsCMDmn m := by
  refine ⟨by have := h.1; omega, fun y => ?_, fun y hy => ?_⟩
  · have := h.2.1 (STower.sideIncl e 0 (k + 1) A.tower hA y)
    rw [tdimSig_sideIncl, isTransversal_comp_cast] at this
    exact this.of_cons
  · have := h.2.2 (STower.sideIncl e 0 (k + 1) A.tower hA y) hy
    rw [tdimSig_sideIncl, totalDim_comp_cast, totalDim_cons] at this
    simp at this
    omega

/-- The bottom entry of the signature of a face cell is regular. -/
theorem dimSig_sideIncl_zero (e : FrameEnd) (k : ℕ) (A : LSTower B (0 + 1 + k) C)
    (hA : A.tower.IsFibOpen) (y : (face e k A hA).top) :
    A.tower.dimSig (STower.sideIncl e 0 k A.tower hA y) ⟨0, by omega⟩ = 1 := by
  let q : LowerEmb (⟨_, (STower.snoc (STower.lowerPart k A.tower).lower
      (Bundle.unit (STower.lowerPart k A.tower).lowerTop)).append
        ((STower.upperPart k A.tower).pull (STower.sideSec e 0 k A.tower hA)),
      (STower.sideIncl e 0 k A.tower hA).monotone.functor ⋙ A.label⟩ :
      LSTower B (0 + 1 + k) C) A :=
    ⟨STower.sideIncl e 0 k A.tower hA, STower.isLowerEmbOver_sideUnit e k A.tower hA, rfl⟩
  exact (congrFun (q.dimSig_map y) _).trans (STower.dimSig_snoc_unit_append_zero _ _ y)

/-- **The faces of a `0`-dimensional CMD over a one-point base are unmarked** (W
`zero_face_empty`): a marked cell has zero transverse signature, while face cells are regular
at the bottom level. -/
theorem label_face_eq_false (e : FrameEnd) {k : ℕ} (A : LSTower B (0 + 1 + k) Bool)
    (hA : A.tower.IsFibOpen) (h : A.IsCMDmn 0) (y : (face e k A hA).top) :
    (face e k A hA).label.obj y = false := by
  cases hy : (face e k A hA).label.obj y with
  | false => rfl
  | true =>
    set z := STower.sideIncl e 0 k A.tower hA y
    have h0 : totalDim (A.tdimSig z) ≤ 0 := h.2.2 z hy
    have h1 : (A.tower.dimSig z ⟨0, by omega⟩ : ℕ) ≤ totalDim (A.tower.dimSig z) :=
      Finset.single_le_sum (f := fun i => (A.tower.dimSig z i : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have h2 := totalDim_mono (A.dimSig_le_tdimSig z)
    rw [dimSig_sideIncl_zero] at h1
    simp at h1
    omega

end LSTower

namespace LSTower

/-- **Unmarked towers over the point are generated**: they collapse onto the empty tangle. -/
theorem generated_of_unmarked {n : ℕ} (A : LSTower pointPoset.{0} n Bool)
    (h : ∀ y, A.label.obj y = false) : Generated A :=
  .refine (A.collapse ((Functor.const _).obj false) (CategoryTheory.Functor.ext (fun y => (h y).symm)
    fun _ _ _ => Subsingleton.elim _ _)) (generated_empty n)

end LSTower

end FCT.Truss
