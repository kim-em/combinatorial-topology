module

public import FCT.Tangle.GlobularShift

/-!
# Faces of globular towers are globular (Wei's thesis Thm 4.31)

The upper part of a tower above its bottom level has the level bundles and upper parts of the
tower, one level down (`STower.upper_parts`), so it is globular when the tower is
(`LSTower.Globular.upperPart`).  A face is that upper part pulled back along an end section of the
bottom bundle, which over a one-point base is a lower embedding with a cartesian range
(`STower.range_pullMap`), so globularity passes to it (`LSTower.Globular.face`; TT
`Problem.face_globular`, `GlobularityBaseChange`, `GlobularFibres`, statements only).

## Main declarations

* `STower.topBundle_heq'`, `STower.upper_parts`.
* `LSTower.Globular.upperPart`, `LSTower.Globular.pull`, `LSTower.globular_castHeight_heq`.
* **`LSTower.Globular.face`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace STower

variable {B : PartOrd.{u}}

lemma topBundle_heq' {a b : ℕ} (hab : a = b) {M : PartOrd.{u}} {S : STower B (a + 1) M}
    {S' : STower B (b + 1) M} (h : HEq S S') :
    S.lowerTop = S'.lowerTop ∧ HEq S.topBundle S'.topBundle := by
  subst hab
  cases h
  exact ⟨rfl, HEq.rfl⟩

/-- **The upper part above the bottom levels keeps the cuts of the tower**: cut at level `k`
from the top, the upper part of `T` above its bottom `a` levels has the upper part and the level
bundle of `T`. -/
theorem upper_parts {a j m : ℕ} (hm : a + j = m) : ∀ (k : ℕ) {F : PartOrd.{u}}
    (T : STower B (a + (j + 1 + k)) F) (T' : STower B (m + 1 + k) F), HEq T T' →
    midTop k (upperPart (j + 1 + k) T) = midTop k T' ∧
      HEq (upperPart k (upperPart (j + 1 + k) T)) (upperPart k T') ∧
      (lowerPart k (upperPart (j + 1 + k) T)).lowerTop = (lowerPart k T').lowerTop ∧
      HEq (lowerPart k (upperPart (j + 1 + k) T)).topBundle (lowerPart k T').topBundle
  | 0, _, T, T', h => by
    obtain ⟨h₁, h₂⟩ := topBundle_heq' hm h
    exact ⟨rfl, HEq.rfl, h₁, h₂⟩
  | k + 1, _, .snoc T₁ q, .snoc T₁' q', h => by
    obtain ⟨hE, hT, hq⟩ := snoc_heq_inj (by show a + (j + 1 + k) = m + 1 + k; omega) h
    subst hE
    cases hq
    obtain ⟨hM, hU, hL, hB⟩ := upper_parts hm k T₁ T₁' hT
    exact ⟨hM, snoc_heq_of_base hM hU q, hL, hB⟩

end STower

namespace LSTower

open STower

variable {C : Type*} [Category C] {B : PartOrd.{u}}

/-- **The upper part of a globular tower above its bottom level is globular.** -/
theorem Globular.upperPart {k : ℕ} {A : LSTower B (0 + 1 + k) C} (hg : A.Globular) :
    (LSTower.upperPart k A).Globular := fun n k' h => by
  subst h
  change GlobularAt n k' (LSTower.upperPart (n + 1 + k') A)
  have h' : 0 + 1 + (n + 1 + k') = n + 1 + 1 + k' := by omega
  have hA : GlobularAt (n + 1) k' (A.castHeight h') := hg (n + 1) k' h'
  obtain ⟨hM, hU, hL, hB⟩ := STower.upper_parts (a := 0 + 1) (j := n) (m := n + 1) (by omega) k'
    A.tower _ (castHeight_tower_heq h' A).symm
  have key : GlobularAt (n + 1) k' (A.castHeight h') ↔
      GlobularAt n k' (LSTower.upperPart (n + 1 + k') A) :=
    (globAt_congr hL hM hB hU A.label).symm
  intro x y hx hy hxy
  exact key.1 hA hx hy hxy

/-- **Globularity passes to pullbacks along lower embeddings**: the range of the top map of the
pullback is cartesian at every level. -/
theorem Globular.pull {k : ℕ} {E E' : PartOrd.{u}} {U : LSTower E k C} (hg : U.Globular)
    (s : E' →o E) (hs : ∀ x y, s x ≤ s y → x ≤ y) (hl : IsLowerSet (Set.range s)) :
    (U.pull s).Globular := fun n k' h => by
  subst h
  change GlobularAt n k' (U.pull s)
  refine globularAt_of_lowerEmbOver (STower.isLowerEmbOver_pull s hs hl U.tower) rfl
    (fun (w : U.top) u hw => ?_) (show GlobularAt n k' U from hg n k' rfl)
  have h1 : U.tower.proj w = U.tower.proj (STower.pullMap U.tower s u) := by
    rw [DFunLike.congr_fun (STower.proj_eq_lowerPart_upperPart k' U.tower) w,
      DFunLike.congr_fun (STower.proj_eq_lowerPart_upperPart k' U.tower) (STower.pullMap U.tower s u)]
    exact congrArg (STower.lowerPart k' U.tower).proj hw
  have h2 : w ∈ U.tower.proj ⁻¹' Set.range s := by
    rw [Set.mem_preimage, h1]
    exact ⟨_, (STower.proj_pullMap U.tower s u).symm⟩
  rw [← STower.range_pullMap] at h2
  exact h2

/-- Globularity of towers equal up to the reading of heights. -/
lemma globular_castHeight_heq {N M : ℕ} (h : N = M) {F : PartOrd.{u}} {T : STower B N F}
    {T' : STower B M F} (hT : HEq T T') (lab : F ⥤ C) :
    (⟨F, T, lab⟩ : LSTower B N C).Globular ↔ (⟨F, T', lab⟩ : LSTower B M C).Globular := by
  subst h; cases hT; rfl

end LSTower

namespace LSTower

open STower

variable {C : Type*} [Category C] {B : PartOrd.{0}} [Subsingleton B]

/-- **Faces of globular fibrewise-open towers over a one-point base are globular** (TT
`Problem.face_globular`). -/
theorem Globular.face (fe : FrameEnd) {k : ℕ} {A : LSTower B (0 + 1 + k) C}
    (hA : A.tower.IsFibOpen) (hg : A.Globular) : (face fe k A hA).Globular := by
  have ho : ∀ x, ((STower.lowerPart k A.tower).topBundle.fibre x).IsOpen := by
    have h := hA.lowerPart (k := k)
    rw [← STower.snoc_unsnoc (STower.lowerPart k A.tower)] at h
    exact h.2
  have hs := STower.isLowerEmbOver_unit_endSec (STower.lowerPart k A.tower) ho fe
  have hP := hg.upperPart.pull (STower.sideSec fe 0 k A.tower hA)
    (fun x y h => (hs.le_iff x y).1 h) hs.isLowerSet_range
  change ((⟨_, (STower.lowerPart k A.tower).lower.append
    ((STower.upperPart k A.tower).pull (STower.sideSec fe 0 k A.tower hA)),
    (STower.sideIncl fe 0 k A.tower hA).monotone.functor ⋙ A.label⟩ :
      LSTower B (0 + k) C).castHeight (Nat.zero_add k)).Globular
  rw [globular_castHeight_iff]
  have key : ∀ {L F : PartOrd.{0}} (S₀ : STower B 0 L) (W : STower L k F) (lab : F ⥤ C),
      (⟨F, W, lab⟩ : LSTower L k C).Globular → (⟨F, S₀.append W, lab⟩ : LSTower B (0 + k) C).Globular := by
    intro L F S₀ W lab hW
    cases S₀
    exact (globular_castHeight_heq (Nat.zero_add k).symm (STower.base_append_heq W).symm lab).1 hW
  exact key _ _ _ hP

end LSTower

end FCT.Truss
