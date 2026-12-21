module

public import FCT.Tangle.Identities
public import FCT.Geometry.UnitTower

/-!
# Automatic globularity of combinatorial manifold diagrams (Wei Thm 4.17, Cor 4.18)

For an `(m, N)`-CMD over a point, globularity at level `n + 1` holds automatically at the first
level and at every level above the dimension `m` (Wei's thesis Thm 4.17; TT
`AutomaticGlobularity.lean` `globularAt_first`, `globularAt_above`, `globular_of_dim_le_one`,
`globular_iff_remaining`; statements only).

* At the first level two fibre-regular cells are comparable only if they are equal, and over an
  identity arrow every family is constant (`locallyRawTrivial_refl`).
* Above the dimension, a cell over a regular cell of level `n + 1 > m` is unmarked: its
  dimension signature is regular at index `n`, while a marked cell of a CMD has transverse
  signature `(1, …, 1, 0, …, 0)` with at most `m` ones (`IsCMDmn.dimSig_eq_zero`).  An unmarked
  family collapses to the unmarked unit tower (`isTop_collapse`), which is constant
  (`isConst_empty`).

So only the levels from `2` to `min m (N - 1)` need checking (`globular_iff_remaining`), and the
penultimate one among them is the last clause of Thm 4.17, taken here as a hypothesis.  A CMD of
dimension at most one is globular (`globular_of_dim_le_one`, Cor 4.18).

## Main declarations

* `STower.dimSig_mid`: the dimension signature at index `n` is the dimension in level `n + 1`.
* `LSTower.locallyRawTrivial_refl`, `LSTower.isConst_empty`, `IsCMDmn.dimSig_eq_zero`.
* **`LSTower.globularAt_first`**, **`LSTower.globularAt_above`**,
  **`LSTower.globular_of_dim_le_one`**, **`LSTower.globular_iff_remaining`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory

universe u u₁ v₁

namespace STower

variable {B : PartOrd.{u}}

/-- **The dimension signature at index `n` is the dimension in level `n + 1`.** -/
theorem dimSig_mid : ∀ {n : ℕ} (k : ℕ) {F : PartOrd.{u}} (T : STower B (n + 1 + k) F) (w : F),
    T.dimSig w ⟨n, by omega⟩ = (lowerPart k T).topBundle.dim ((upperPart k T).proj w)
  | n, 0, _, snoc T p, w => by
    change Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj w)) (p.dim w) (Fin.last n) = _
    rw [Fin.snoc_last]
    rfl
  | n, k + 1, _, snoc T p, w => by
    change Fin.snoc (α := fun _ => Fin 2) (T.dimSig (p.proj w)) (p.dim w)
      (Fin.castSucc (⟨n, Nat.lt_of_lt_of_le n.lt_succ_self (Nat.le_add_right _ k)⟩ :
        Fin (n + 1 + k))) = _
    rw [Fin.snoc_castSucc]
    exact dimSig_mid k T (p.proj w)

/-- A tower of height zero over a point has a point as its total poset. -/
lemma subsingleton_of_zero : ∀ {F : PartOrd.{u}}, STower pointPoset.{u} 0 F → Subsingleton F
  | _, base => inferInstanceAs (Subsingleton PUnit)

end STower

namespace LSTower

variable {C : Type u₁} [Category.{v₁} C]

/-- **Over an identity arrow every family is constant** (Wei `rawTrivial_refl`). -/
theorem locallyRawTrivial_refl {k : ℕ} {E : PartOrd.{u}} (U : LSTower E k C) {x : E}
    (h : x ≤ x) : U.LocallyRawTrivial h := by
  have e : arrowMap h = (pointAt x).comp (toPoint arrowPoset.{u}) := by
    ext p
    change (if p.down = 0 then x else x) = x
    split_ifs <;> rfl
  obtain ⟨c, hc⟩ := (show Isom ((U.fibre x).const arrowPoset) (U.pull (arrowMap h)) by
    rw [e]; exact exists_pullComp U _ _).symm
  exact ⟨U.fibre x, c, hc⟩

/-- **Globularity at the first level** (Wei `globularAt_first`): over a point, two fibre-regular
cells of level `1` are comparable only if they are equal. -/
theorem globularAt_first {k : ℕ} (A : LSTower pointPoset.{u} (0 + 1 + k) C) :
    GlobularAt 0 k A := by
  intro x y _ hy h
  have := STower.subsingleton_of_zero (STower.lowerPart k A.tower).lower
  obtain rfl : x = y := by
    by_contra hne
    set p := levelBundle 0 k A
    have hp : p.proj x = p.proj y := Subsingleton.elim _ _
    have hlt : (⟨x, hp⟩ : {e // p.proj e = p.proj y}) < ⟨y, rfl⟩ :=
      lt_of_le_of_ne h fun e => hne (congrArg Subtype.val e)
    have := ((p.fibre (p.proj y)).dim_of_lt hlt).2
    change p.dim y = 0 at this
    rw [hy] at this
    exact absurd this (by decide)
  exact (locallyRawTrivial_refl _ h).locallyTrivial

/-! ### Above the dimension -/

variable {B : PartOrd.{u}} {N : ℕ}

/-- **Marked cells of a CMD are singular above the dimension.** -/
theorem IsCMDmn.dimSig_eq_zero {m : ℕ} {A : LSTower B N Bool} (hA : A.IsCMDmn m) {w : A.top}
    (hw : A.label.obj w = true) (i : Fin N) (hi : m ≤ i) : A.tower.dimSig w i = 0 := by
  have ht : (A.tdimSig w i : ℕ) = 0 := by
    have := hA.2.2 w hw
    rw [hA.2.1 w i]
    split_ifs with h'
    · omega
    · rfl
  have hle := Fin.le_def.1 (A.dimSig_le_tdimSig w i)
  exact Fin.ext (by omega)

/-- **The empty tangle is constant**: it is the collapse of the constant empty family, which is
normal. -/
theorem isConst_empty (E : PartOrd.{u}) (k : ℕ) : (empty E k).IsConst := by
  have hF : (empty pointPoset.{u} k).IsNormal :=
    isNormal_tgt_of_isTop (isTop_collapse (empty pointPoset.{u} k) ((Functor.const _).obj false)
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _))
  have hc := (hF.pull_of_isLowerOpen (isLowerOpen_toPoint E)).isIso
    ⟨_, ((empty pointPoset.{u} k).const E).collapse ((Functor.const _).obj false)
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)⟩
  obtain ⟨d, hd⟩ := hc.exists_inv
  exact ⟨_, d, hd⟩

lemma arrowMap_eq_or {x y : B} (h : x ≤ y) (b : arrowPoset.{u}) :
    arrowMap h b = x ∨ arrowMap h b = y := by
  change (if b.down = 0 then x else y) = x ∨ (if b.down = 0 then x else y) = y
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Globularity above the dimension** (Wei `globularAt_above`): at a level `n + 1 > m` of an
`(m, N)`-CMD, over an arrow between fibre-regular cells all cells are unmarked, so the family
normalises to the constant empty family.  Over any base. -/
theorem globularAt_above {n k m : ℕ} {A : LSTower B (n + 1 + k) Bool} (hA : A.IsCMDmn m)
    (hm : m ≤ n) : GlobularAt n k A := by
  intro x y hx hy hxy
  have hl : ∀ z : STower.pullTop (STower.upperPart k A.tower) (arrowMap hxy),
      ((upperPart k A).pull (arrowMap hxy)).label.obj z = false := fun z => by
    change A.label.obj (STower.pullMap (STower.upperPart k A.tower) (arrowMap hxy) z) = false
    have hw : (levelBundle n k A).dim ((STower.upperPart k A.tower).proj
        (STower.pullMap (STower.upperPart k A.tower) (arrowMap hxy) z)) = 1 := by
      rw [STower.proj_pullMap]
      rcases arrowMap_eq_or hxy ((STower.upperPart k A.tower).pull (arrowMap hxy) |>.proj z)
        with e | e
      · rw [e]; exact hx
      · rw [e]; exact hy
    cases hb : A.label.obj (STower.pullMap (STower.upperPart k A.tower) (arrowMap hxy) z) with
    | false => rfl
    | true =>
      have h0 := hA.dimSig_eq_zero hb ⟨n, by omega⟩ hm
      rw [STower.dimSig_mid] at h0
      rw [h0] at hw
      exact absurd hw (by decide)
  have hK : ((upperPart k A).pull (arrowMap hxy)).tower.proj.monotone.functor ⋙
      (Functor.const _).obj false = ((upperPart k A).pull (arrowMap hxy)).label :=
    CategoryTheory.Functor.ext (fun z => (hl z).symm) fun _ _ _ => Subsingleton.elim _ _
  exact ⟨_, isTop_collapse _ _ hK, isConst_empty _ _⟩

/-! ### Cor 4.18 -/

/-- **A CMD of dimension at most one is globular** (Wei Cor 4.18, `globular_of_dim_le_one`). -/
theorem globular_of_dim_le_one {m : ℕ} {A : LSTower pointPoset.{u} N Bool} (hA : A.IsCMDmn m)
    (hm : m ≤ 1) : A.Globular := by
  intro n k h
  subst h
  rcases n with _ | n
  · exact globularAt_first A
  · exact globularAt_above hA (by omega)

/-- **Only the levels from `2` to `min m (N - 2)` need checking** (Wei Cor 4.18,
`globular_iff_remaining`), given the penultimate level, the last clause of Thm 4.17. -/
theorem globular_iff_remaining {m : ℕ} {A : LSTower pointPoset.{u} N Bool} (hA : A.IsCMDmn m)
    (hp : ∀ n (h : N = n + 1 + 1), GlobularAt n 1 (A.castHeight h)) :
    A.Globular ↔ ∀ n k (h : N = n + 1 + k), 2 ≤ n + 1 → n + 1 ≤ min m (N - 2) →
      GlobularAt n k (A.castHeight h) := by
  refine ⟨fun H n k h _ _ => H n k h, fun H n k h => ?_⟩
  subst h
  rcases n with _ | n
  · exact globularAt_first A
  · by_cases hm : m ≤ n + 1
    · exact globularAt_above hA hm
    · rcases k with _ | _ | k
      · have := hA.1; omega
      · exact hp _ rfl
      · exact H _ _ rfl (by omega) (by omega)

end LSTower

/-! ### Checks -/

/-- The empty tangle of height three is globular. -/
example : (LSTower.empty pointPoset.{0} 3).Globular :=
  LSTower.globular_of_dim_le_one (LSTower.isCMDmn_empty (m := 1) (by decide)) le_rfl

end FCT.Truss
