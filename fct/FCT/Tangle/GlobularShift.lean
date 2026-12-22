module

public import FCT.Tangle.GlobularPrincipal

/-!
# Globularity under rebasing and shift deletion (Wei's thesis Thm 4.31)

Globularity at a level passes to lower sub-towers that are cartesian at that level: over each
arrow between regular cells, the pulled-back upper parts are then isomorphic
(`LSTower.globularAt_of_lowerEmbOver`).  Rebasing is a lower embedding in both directions with the
identity as top map, so globularity is invariant under rebasing (`LSTower.globular_rebase_iff`).
A bundle underneath shifts the levels by one and keeps the level bundles and upper parts
(`STower.cons_parts`), so globularity of `A.cons p` gives globularity of `A`, and globularity of a
shift gives that of the tower (`LSTower.globular_of_globular_shift`).

## Main declarations

* **`LSTower.globularAt_of_lowerEmbOver`**, `globular_of_lowerEmbOver`.
* `STower.isLowerEmbOver_rebase`, `isLowerEmbOver_unrebase`, **`LSTower.globular_rebase_iff`**.
* `STower.cons_parts`, `LSTower.globularAt_cons_iff`, `globular_of_globular_cons`,
  **`LSTower.globular_of_globular_shift`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u

namespace LSTower

open STower

variable {C : Type*} [Category C] {B B' : PartOrd.{u}}

/-! ### Cartesian lower sub-towers -/

/-- **Globularity at a level passes to lower sub-towers that are cartesian at that level**: if
every cell of `A` over the image of a cell of level `n + 1` of `U` is in the range, then over an
arrow between regular cells of `U` the pulled-back upper part of `U` is isomorphic to that of `A`
over the image arrow. -/
theorem globularAt_of_lowerEmbOver {n k : ℕ} {U : LSTower B (n + 1 + k) C}
    {A : LSTower B' (n + 1 + k) C} {β : B →o B'} {f : U.top →o A.top}
    (hf : U.tower.IsLowerEmbOver A.tower β f) (hl : f.monotone.functor ⋙ A.label = U.label)
    (hcart : ∀ w u, (STower.upperPart k A.tower).proj w = (STower.upperPart k A.tower).proj (f u) →
      w ∈ Set.range f)
    (hA : GlobularAt n k A) : GlobularAt n k U := by
  intro x y hx hy h
  obtain ⟨m, hm, hu⟩ := hf.exists_split k
  have hmi : Function.Injective m := fun a b e =>
    le_antisymm ((hm.le_iff a b).1 e.le) ((hm.le_iff b a).1 e.ge)
  obtain ⟨q, hq⟩ := exists_lowerEmb_pull (W := upperPart k U) (U := upperPart k A)
    hu.isRelEmbOver hl (arrowMap h) (arrowMap (m.monotone h)) (arrowMap_comp m h).symm
  let V := STower.upperPart k U.tower
  let V' := STower.upperPart k A.tower
  have hs : Function.Surjective q.toFun := fun z => by
    obtain ⟨u, hu₀⟩ := V.proj_surjective (arrowMap h ((V'.pull (arrowMap (m.monotone h))).proj z))
    have hz : V'.proj (pullMap V' (arrowMap (m.monotone h)) z) = V'.proj (f u) :=
      (proj_pullMap V' _ z).trans ((DFunLike.congr_fun (arrowMap_comp m h) _).trans
        ((congrArg m hu₀.symm).trans (hu.proj_apply u).symm))
    obtain ⟨u', hu'e⟩ := hcart _ u hz
    have hu' : V.proj u' = arrowMap h ((V'.pull (arrowMap (m.monotone h))).proj z) :=
      (hmi ((hu.proj_apply u').symm.trans ((congrArg V'.proj hu'e).trans
        (hz.trans (hu.proj_apply u))))).trans hu₀
    obtain ⟨v, hv, hv'⟩ := exists_pull V (arrowMap h) _ u' hu'.symm
    exact ⟨v, pull_ext V' _ _ _ ((q.isLowerEmb.proj_apply v).trans hv)
      ((DFunLike.congr_fun hq v).trans ((congrArg f hv').trans hu'e))⟩
  exact (arrowTrivial_iff_of_coarsening ⟨q.toFun, q.isLowerEmb.isCoarsening hs, q.label⟩).2
    (hA ((hm.dim_top x).trans hx) ((hm.dim_top y).trans hy) (m.monotone h))

/-- **Globularity passes to lower sub-towers with a surjective top map.** -/
theorem globular_of_lowerEmbOver {N : ℕ} {U : LSTower B N C} {A : LSTower B' N C}
    {β : B →o B'} {f : U.top →o A.top} (hf : U.tower.IsLowerEmbOver A.tower β f)
    (hs : Function.Surjective f) (hl : f.monotone.functor ⋙ A.label = U.label)
    (hA : A.Globular) : U.Globular := fun n k h => by
  subst h
  exact globularAt_of_lowerEmbOver hf hl (fun w _ _ => hs w) (hA n k rfl)

end LSTower

/-! ### Rebasing -/

namespace STower

variable {E B : PartOrd.{u}}

/-- **A rebased tower is a lower embedding into the tower** over the inverse of the base
isomorphism, with the identity as top map. -/
theorem isLowerEmbOver_rebase (e : E ≃o B) : ∀ {n : ℕ} {F : PartOrd.{u}} (T : STower E (n + 1) F),
    (rebase e T).IsLowerEmbOver T ⟨e.symm, e.symm.monotone⟩ OrderHom.id ∧
      T.IsLowerEmbOver (rebase e T) ⟨e, e.monotone⟩ OrderHom.id
  | 0, _, .snoc .base q => by
    refine ⟨⟨_, ⟨rfl, fun x y h => e.symm.le_iff_le.1 h, ?_⟩,
      ⟨OrderHom.id, fun a => (e.symm_apply_apply _).symm, fun x s t h => (Bundle.rebase_fLE e q).1 h⟩,
      rfl, ⟨fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩, fun a => (Bundle.rebase_dim e q a).symm⟩⟩,
      ⟨_, ⟨rfl, fun x y h => e.le_iff_le.1 h, ?_⟩,
      ⟨OrderHom.id, fun _ => rfl, fun x s t h => (Bundle.rebase_fLE e q).2 ?_⟩,
      rfl, ⟨fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩, fun a => Bundle.rebase_dim e q a⟩⟩⟩
    · rintro _ b - -
      exact ⟨e b, e.symm_apply_apply b⟩
    · rintro _ b - -
      exact ⟨e.symm b, e.apply_symm_apply b⟩
    · exact (q.fLE_congr (e.symm_apply_apply x).symm rfl rfl _ _ _ _).1 h
  | _ + 1, _, .snoc T q => by
    obtain ⟨h₁, h₂⟩ := isLowerEmbOver_rebase e T
    exact ⟨⟨_, h₁, Bundle.HomOver.id q, rfl, ⟨fun _ _ h => h, fun _ b _ _ => ⟨b, rfl⟩,
      fun _ => rfl⟩⟩, ⟨_, h₂, Bundle.HomOver.id q, rfl, ⟨fun _ _ h => h,
      fun _ b _ _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩⟩

end STower

namespace LSTower

variable {C : Type*} [Category C] {E B : PartOrd.{u}}

/-- **Globularity is invariant under rebasing.** -/
theorem globular_rebase_iff (e : E ≃o B) {n : ℕ} (A : LSTower E (n + 1) C) :
    (A.rebase e).Globular ↔ A.Globular := by
  obtain ⟨h₁, h₂⟩ := STower.isLowerEmbOver_rebase e A.tower
  exact ⟨globular_of_lowerEmbOver (U := A) h₂ Function.surjective_id rfl,
    globular_of_lowerEmbOver (A := A) h₁ Function.surjective_id rfl⟩

end LSTower

/-! ### Shift deletion -/

namespace STower

variable {B E : PartOrd.{u}}

lemma snoc_heq_inj {a b : ℕ} (hab : a = b) {E₁ E₂ F : PartOrd.{u}} {T₁ : STower B a E₁}
    {q₁ : Bundle E₁ F} {T₂ : STower B b E₂} {q₂ : Bundle E₂ F}
    (h : HEq (STower.snoc T₁ q₁) (STower.snoc T₂ q₂)) : E₁ = E₂ ∧ HEq T₁ T₂ ∧ HEq q₁ q₂ := by
  subst hab
  have h := eq_of_heq h
  injection h with h₀ h₁ h₂ h₃ h₄
  exact ⟨h₁, h₃, h₄⟩

lemma snoc_heq_of_base {k : ℕ} {M M' F G : PartOrd.{u}} (hM : M = M') {W : STower M k F}
    {W' : STower M' k F} (hW : HEq W W') (q : Bundle F G) :
    HEq (STower.snoc W q) (STower.snoc W' q) := by
  subst hM; cases hW; rfl

/-- **A bundle underneath keeps the upper parts and level bundles**: at level `k` from the top,
the cut of `cons p A` is the cut of `A`, with `p` underneath the lower part. -/
theorem cons_parts (p : Bundle B E) {n : ℕ} : ∀ (k : ℕ) {F : PartOrd.{u}}
    (A' : STower E (n + 1 + k) F) (A : STower B (n + 1 + 1 + k) F), HEq A (cons p A') →
    midTop k A = midTop k A' ∧ HEq (upperPart k A) (upperPart k A') ∧
      HEq (lowerPart k A) (cons p (lowerPart k A'))
  | 0, _, _, _, h => ⟨rfl, HEq.rfl, h⟩
  | k + 1, _, .snoc A'' q, .snoc A₁ q₁, h => by
    obtain ⟨hE, hA, hq⟩ := snoc_heq_inj (by show n + 1 + 1 + k = n + 1 + k + 1; omega) (T₂ := cons p A'') (q₂ := q) h
    subst hE
    cases hq
    obtain ⟨hM, hU, hL⟩ := cons_parts p k A'' A₁ hA
    exact ⟨hM, snoc_heq_of_base hM hU q₁, hL⟩

lemma topBundle_cons (p : Bundle B E) {n : ℕ} {M : PartOrd.{u}} (S : STower E (n + 1) M) :
    (cons p S).lowerTop = S.lowerTop ∧ HEq (cons p S).topBundle S.topBundle := by
  cases S
  exact ⟨rfl, HEq.rfl⟩

lemma topBundle_heq {m : ℕ} {M M' : PartOrd.{u}} (hM : M = M') {S : STower B (m + 1) M}
    {S' : STower B (m + 1) M'} (h : HEq S S') :
    S.lowerTop = S'.lowerTop ∧ HEq S.topBundle S'.topBundle := by
  subst hM
  cases h
  exact ⟨rfl, HEq.rfl⟩

end STower

namespace LSTower

variable {C : Type*} [Category C] {B E : PartOrd.{u}}

lemma castHeight_tower_heq {N M : ℕ} (h : N = M) (A : LSTower B N C) :
    HEq (A.castHeight h).tower A.tower := by
  subst h; rfl

/-- Globularity at a level, read from the level bundle, the upper part and the labelling. -/
def GlobAt {k : ℕ} {L M F : PartOrd.{u}} (q : Bundle L M) (W : STower M k F) (lab : F ⥤ C) :
    Prop :=
  ∀ {x y : M}, q.dim x = 1 → q.dim y = 1 → ∀ h : x ≤ y,
    (⟨F, W, lab⟩ : LSTower M k C).LocallyTrivial h

lemma globAt_congr {k : ℕ} {L L' M M' F : PartOrd.{u}} (hL : L = L') (hM : M = M')
    {q : Bundle L M} {q' : Bundle L' M'} {W : STower M k F} {W' : STower M' k F} (hq : HEq q q')
    (hW : HEq W W') (lab : F ⥤ C) : GlobAt q W lab ↔ GlobAt q' W' lab := by
  subst hL hM
  cases hq
  cases hW
  rfl

/-- **A bundle underneath shifts the levels of globularity by one.** -/
theorem globularAt_cons_iff (p : Bundle B E) {n k : ℕ} (A : LSTower E (n + 1 + k) C)
    (h : n + 1 + k + 1 = n + 1 + 1 + k) :
    GlobularAt (n + 1) k ((A.cons p).castHeight h) ↔ GlobularAt n k A := by
  have hA : HEq ((A.cons p).castHeight h).tower (STower.cons p A.tower) :=
    castHeight_tower_heq h (A.cons p)
  obtain ⟨hM, hU, hL⟩ := STower.cons_parts p k A.tower _ hA
  obtain ⟨hL₁, hq₁⟩ := STower.topBundle_heq hM hL
  obtain ⟨hL₂, hq₂⟩ := STower.topBundle_cons p (STower.lowerPart k A.tower)
  exact globAt_congr (hL₁.trans hL₂) hM (hq₁.trans hq₂) hU A.label

/-- **Globularity of a tower with a bundle underneath gives globularity of the tower.** -/
theorem globular_of_globular_cons (p : Bundle B E) {N : ℕ} (A : LSTower E N C)
    (h : (A.cons p).Globular) : A.Globular := fun n k hN => by
  subst hN
  exact (globularAt_cons_iff p A (by omega)).1 (h (n + 1) k (by omega))

/-- **Shift deletion**: globularity of a shift gives globularity of the tower. -/
theorem globular_of_globular_shift {n : ℕ} (U : LSTower B (n + 1) C) :
    ∀ k : ℕ, (U.shift k).Globular → U.Globular
  | 0, h => h
  | k + 1, h => globular_of_globular_shift U k
      (globular_of_globular_cons (Bundle.unit B) (U.shift k) h)

end LSTower

end FCT.Truss
