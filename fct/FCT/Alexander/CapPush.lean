module

public import FCT.Alexander.PetalRelax

/-!
# Pushing a level cap off its level

Blocked pieces of the petal induction (`PetalThinBlockedAt` of `FCT.Alexander.PetalRelax`) are
caused by flat caps lying in the level `ℓ = ℓ p` of the vertex `p`. The classical cure (J. W.
Alexander, *On the subdivision of 3-space by a polyhedron*, Proc. Nat. Acad. Sci. 10 (1924);
E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer (1977), Chapter 13) is to push
such a cap slightly off the level: near `p` as a cone from `p`, elsewhere by a fixed small amount.
This file builds the push as an **ambient** bi-PL automorphism, so the new sphere bounds a ball
exactly when the old one does (`IsPLBallFilling.image_plAuto`), and no separate filling of the thin
region between the old and the new cap is needed.

* `capLiftAmt c u t = max 0 (min u (min ((c + t) / 2) ((c - t) / 2)))`: the amount by which the
  point at height `t` above the level is lifted, for a height `u` and a thickness `c`. The map
  `t ↦ t + capLiftAmt c u t` has slopes `1, 3/2, 1, 1/2, 1`, and its inverse is
  `s ↦ s - capDropAmt c u s` (`capDropAmt_add_capLiftAmt`, `capLiftAmt_sub_capDropAmt`); both
  identities hold for all real `c` and `u`.
* `pushProj ℓ v x = x - ℓ x • v`: the projection onto `ker ℓ` along `v` (`ℓ v = 1`).
* **`levelPush ℓ v hv r hg hφ`**: the ambient automorphism
  `x ↦ x + capLiftAmt (g (pushProj x)) (φ (pushProj x)) (ℓ x - r) • v` for PL functions `g`
  (thickness) and `φ` (height). It moves points along `v` only, keeps `pushProj`, fixes every
  point where `φ ≤ 0` or `|ℓ x - r| ≥ g` (`levelPush_eq_self_of_nonpos`,
  `levelPush_eq_self_of_le_abs`), never lowers (`le_levelPush`), keeps `ℓ < r + g`
  (`levelPush_lt`), and lifts a level point by exactly `φ` when `0 ≤ 2 φ ≤ g`
  (`levelPush_of_level`). Because `g` may vary, the support can be a thin wedge near `p`.
* **`IsCapPushData`**: a cap `E` in the level `ℓ = r`, a disk `E' ⊇ E` of `S` in
  `{r ≤ ℓ < r + ε}` meeting the level in `E`, and `g`, `φ` with `φ > 0` on `E \ {p}`,
  `φ (p) ≤ 0`, `2 φ ≤ g ≤ ε` on `E`, and the push fixing `S \ E'`.
* **`IsCapPushData.image_eq`** etc.: the pushed sphere is `(S \ E') ∪ E⁺` with the **cone cap**
  `E⁺ = levelPush '' E'` (a PL disk when `E'` is one) in `{r ≤ ℓ < r + ε}`, meeting the level only
  in `E ∩ {p}`; the new slice is the old slice minus `E`, plus `E ∩ {p}`
  (`IsCapPushData.image_inter_level`). `IsCapPushData.exists_isPLBallFilling_iff` and
  `IsCapPushData.nonempty_plHomeo_iff` transport fillings and spheres.
* **`PetalCapPushAt`**: the named Prop that every flat cap at the level of `p` in a relaxed thin
  piece with level data has push data (a collar `E'` and `g`, `φ`) of every small size. This is the
  remaining local geometry near the cap; `exists_conePush_of_petalCapPushAt` gives the pushed
  sphere and cone cap from it.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### The fibre profile -/

section Amount

/-- The **lift amount** at height `t` above the level, for height `u` and thickness `c`. -/
noncomputable def capLiftAmt (c u t : ℝ) : ℝ := max 0 (min u (min ((c + t) / 2) ((c - t) / 2)))

/-- The **drop amount** at height `s`: the inverse profile. -/
noncomputable def capDropAmt (c u s : ℝ) : ℝ := max 0 (min u (min ((s + c) / 3) (c - s)))

theorem capDropAmt_add_capLiftAmt (c u t : ℝ) :
    capDropAmt c u (t + capLiftAmt c u t) = capLiftAmt c u t := by
  unfold capDropAmt capLiftAmt
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem capLiftAmt_sub_capDropAmt (c u s : ℝ) :
    capLiftAmt c u (s - capDropAmt c u s) = capDropAmt c u s := by
  unfold capDropAmt capLiftAmt
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem capLiftAmt_nonneg (c u t : ℝ) : 0 ≤ capLiftAmt c u t := le_max_left _ _

theorem capLiftAmt_le_max (c u t : ℝ) : capLiftAmt c u t ≤ max 0 u :=
  max_le_max le_rfl (min_le_left _ _)

theorem capLiftAmt_eq_zero_of_nonpos {c u : ℝ} (hu : u ≤ 0) (t : ℝ) : capLiftAmt c u t = 0 :=
  max_eq_left ((min_le_left _ _).trans hu)

theorem capLiftAmt_eq_zero_of_le_abs {c u t : ℝ} (h : c ≤ |t|) : capLiftAmt c u t = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    exact (min_le_right _ _).trans (by linarith)
  · rw [abs_of_nonpos ht] at h
    exact (min_le_left _ _).trans (by linarith)

theorem capLiftAmt_zero {c u : ℝ} (hu : 0 ≤ u) (huc : 2 * u ≤ c) : capLiftAmt c u 0 = u := by
  unfold capLiftAmt
  rw [add_zero, sub_zero, min_self, min_eq_left (by linarith), max_eq_right hu]

/-- Below the thickness the lift stays below the thickness. -/
theorem add_capLiftAmt_lt {c u t : ℝ} (ht : t < c) : t + capLiftAmt c u t < c := by
  rcases le_total (min u (min ((c + t) / 2) ((c - t) / 2))) 0 with h | h
  · rw [capLiftAmt, max_eq_left h]; linarith
  · rw [capLiftAmt, max_eq_right h]
    have : min u (min ((c + t) / 2) ((c - t) / 2)) ≤ (c - t) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {s : Set E}
  {f g h : E → ℝ}

theorem isPLOn_capLiftAmt (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s)
    (hh : TauCeti.IsPLOn h s) : TauCeti.IsPLOn (fun x => capLiftAmt (f x) (g x) (h x)) s :=
  ((isPLOn_const 0 s).max (hg.min (((hf.add hh).const_mul (1 / 2)).min
    ((hf.sub hh).const_mul (1 / 2))))).congr fun x _ => by
      simp only [capLiftAmt]; congr 3 <;> ring

theorem isPLOn_capDropAmt (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s)
    (hh : TauCeti.IsPLOn h s) : TauCeti.IsPLOn (fun x => capDropAmt (f x) (g x) (h x)) s :=
  ((isPLOn_const 0 s).max (hg.min (((hh.add hf).const_mul (1 / 3)).min (hf.sub hh)))).congr
    fun x _ => by simp only [capDropAmt]; congr 3; ring

end Amount

/-! ### The push along a direction transverse to the levels -/

section Push

variable {n : ℕ} (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ)

/-- The projection onto `ker ℓ` along `v`. -/
def pushProj (x : Fin n → ℝ) : Fin n → ℝ := x - ℓ x • v

variable {ℓ v}

theorem pushProj_add_smul (hv : ℓ v = 1) (x : Fin n → ℝ) (s : ℝ) :
    pushProj ℓ v (x + s • v) = pushProj ℓ v x := by
  simp only [pushProj, map_add, map_smul, hv, smul_eq_mul, mul_one, add_smul]
  abel

theorem pushProj_sub_smul (hv : ℓ v = 1) (x : Fin n → ℝ) (s : ℝ) :
    pushProj ℓ v (x - s • v) = pushProj ℓ v x := by
  rw [sub_eq_add_neg, ← neg_smul, pushProj_add_smul hv]

theorem apply_add_smul_of_eq_one (hv : ℓ v = 1) (x : Fin n → ℝ) (s : ℝ) :
    ℓ (x + s • v) = ℓ x + s := by
  rw [map_add, map_smul, hv, smul_eq_mul, mul_one]

theorem apply_sub_smul_of_eq_one (hv : ℓ v = 1) (x : Fin n → ℝ) (s : ℝ) :
    ℓ (x - s • v) = ℓ x - s := by
  rw [map_sub, map_smul, hv, smul_eq_mul, mul_one]

variable (ℓ v)

theorem isPLOn_pushProj (t : Set (Fin n → ℝ)) : TauCeti.IsPLOn (pushProj ℓ v) t :=
  (TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ) - ℓ.smulRight v).toContinuousAffineMap t).congr
      fun x _ => by simp [pushProj]

/-- A map moving every point along `v` by a PL amount is PL. -/
theorem isPLOn_add_smul {f : (Fin n → ℝ) → ℝ} {t : Set (Fin n → ℝ)} (hf : TauCeti.IsPLOn f t) :
    TauCeti.IsPLOn (fun x => x + f x • v) t :=
  (((TauCeti.isPLOn_id t).prodMk (hf.clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v))).clm_comp
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)).congr fun x _ => by simp

variable (r : ℝ) (g φ : (Fin n → ℝ) → ℝ)

/-- The push: lift by `capLiftAmt (g (pushProj x)) (φ (pushProj x)) (ℓ x - r)` along `v`. -/
noncomputable def levelPushFun (x : Fin n → ℝ) : Fin n → ℝ :=
  x + capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) • v

/-- The inverse push. -/
noncomputable def levelPullFun (x : Fin n → ℝ) : Fin n → ℝ :=
  x - capDropAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) • v

variable {ℓ v r g φ}

theorem levelPullFun_levelPushFun (hv : ℓ v = 1) (x : Fin n → ℝ) :
    levelPullFun ℓ v r g φ (levelPushFun ℓ v r g φ x) = x := by
  simp only [levelPullFun, levelPushFun, pushProj_add_smul hv, apply_add_smul_of_eq_one hv]
  rw [show ℓ x + capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) - r =
    (ℓ x - r) + capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) by ring,
    capDropAmt_add_capLiftAmt, add_sub_cancel_right]

theorem levelPushFun_levelPullFun (hv : ℓ v = 1) (x : Fin n → ℝ) :
    levelPushFun ℓ v r g φ (levelPullFun ℓ v r g φ x) = x := by
  simp only [levelPullFun, levelPushFun, pushProj_sub_smul hv, apply_sub_smul_of_eq_one hv]
  rw [show ℓ x - capDropAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) - r =
    (ℓ x - r) - capDropAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) by ring,
    capLiftAmt_sub_capDropAmt, sub_add_cancel]

theorem isPLOn_levelPushFun (hg : TauCeti.IsPLOn g univ) (hφ : TauCeti.IsPLOn φ univ)
    (t : Set (Fin n → ℝ)) : TauCeti.IsPLOn (levelPushFun ℓ v r g φ) t :=
  isPLOn_add_smul v (isPLOn_capLiftAmt
    ((hg.comp (isPLOn_pushProj ℓ v t) fun _ _ => mem_univ _))
    ((hφ.comp (isPLOn_pushProj ℓ v t) fun _ _ => mem_univ _))
    ((TauCeti.isPLOn_continuousAffineMap ℓ.toContinuousAffineMap t).sub (isPLOn_const r t)))

theorem isPLOn_levelPullFun (hg : TauCeti.IsPLOn g univ) (hφ : TauCeti.IsPLOn φ univ)
    (t : Set (Fin n → ℝ)) : TauCeti.IsPLOn (levelPullFun ℓ v r g φ) t :=
  (isPLOn_add_smul v ((isPLOn_capDropAmt
    ((hg.comp (isPLOn_pushProj ℓ v t) fun _ _ => mem_univ _))
    ((hφ.comp (isPLOn_pushProj ℓ v t) fun _ _ => mem_univ _))
    ((TauCeti.isPLOn_continuousAffineMap ℓ.toContinuousAffineMap t).sub
      (isPLOn_const r t))).neg)).congr fun x _ => by
    simp only [levelPullFun, neg_smul, sub_eq_add_neg]
    rfl

/-- **The level push** as an ambient bi-PL automorphism. -/
noncomputable def levelPush (hv : ℓ v = 1) (r : ℝ) (hg : TauCeti.IsPLOn g univ)
    (hφ : TauCeti.IsPLOn φ univ) : PLAuto (Fin n → ℝ) where
  toEquiv :=
    { toFun := levelPushFun ℓ v r g φ
      invFun := levelPullFun ℓ v r g φ
      left_inv := levelPullFun_levelPushFun hv
      right_inv := levelPushFun_levelPullFun hv }
  isPLOn := isPLOn_levelPushFun hg hφ univ
  isPLOn_symm := isPLOn_levelPullFun hg hφ univ

variable {hv : ℓ v = 1} {hg : TauCeti.IsPLOn g univ} {hφ : TauCeti.IsPLOn φ univ}

theorem levelPush_apply (x : Fin n → ℝ) : levelPush hv r hg hφ x =
    x + capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) • v := rfl

theorem levelPush_symm_apply (x : Fin n → ℝ) : (levelPush hv r hg hφ).symm x =
    x - capDropAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) • v := rfl

theorem pushProj_levelPush (x : Fin n → ℝ) :
    pushProj ℓ v (levelPush hv r hg hφ x) = pushProj ℓ v x :=
  pushProj_add_smul hv x _

theorem apply_levelPush (x : Fin n → ℝ) : ℓ (levelPush hv r hg hφ x) =
    ℓ x + capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) :=
  apply_add_smul_of_eq_one hv x _

/-- The push never lowers. -/
theorem le_levelPush (x : Fin n → ℝ) : ℓ x ≤ ℓ (levelPush hv r hg hφ x) := by
  rw [apply_levelPush]; linarith [capLiftAmt_nonneg (g (pushProj ℓ v x)) (φ (pushProj ℓ v x))
    (ℓ x - r)]

/-- The push lifts by at most the height. -/
theorem levelPush_le (x : Fin n → ℝ) :
    ℓ (levelPush hv r hg hφ x) ≤ ℓ x + max 0 (φ (pushProj ℓ v x)) := by
  rw [apply_levelPush]; linarith [capLiftAmt_le_max (g (pushProj ℓ v x)) (φ (pushProj ℓ v x))
    (ℓ x - r)]

/-- The push keeps the points below `r + g` below `r + g`. -/
theorem levelPush_lt {x : Fin n → ℝ} (hx : ℓ x < r + g (pushProj ℓ v x)) :
    ℓ (levelPush hv r hg hφ x) < r + g (pushProj ℓ v x) := by
  rw [apply_levelPush]
  have := add_capLiftAmt_lt (c := g (pushProj ℓ v x)) (u := φ (pushProj ℓ v x))
    (t := ℓ x - r) (by linarith)
  linarith

theorem levelPush_eq_self {x : Fin n → ℝ}
    (h : capLiftAmt (g (pushProj ℓ v x)) (φ (pushProj ℓ v x)) (ℓ x - r) = 0) :
    levelPush hv r hg hφ x = x := by
  rw [levelPush_apply, h, zero_smul, add_zero]

/-- The push fixes the points where the height is not positive. -/
theorem levelPush_eq_self_of_nonpos {x : Fin n → ℝ} (h : φ (pushProj ℓ v x) ≤ 0) :
    levelPush hv r hg hφ x = x :=
  levelPush_eq_self (capLiftAmt_eq_zero_of_nonpos h _)

/-- The push fixes the points at distance at least the thickness from the level. -/
theorem levelPush_eq_self_of_le_abs {x : Fin n → ℝ} (h : g (pushProj ℓ v x) ≤ |ℓ x - r|) :
    levelPush hv r hg hφ x = x :=
  levelPush_eq_self (capLiftAmt_eq_zero_of_le_abs h)

/-- **On the level** the push lifts by exactly the height, when `0 ≤ 2 φ ≤ g`. -/
theorem levelPush_of_level {x : Fin n → ℝ} (hx : ℓ x = r) (h0 : 0 ≤ φ (pushProj ℓ v x))
    (hc : 2 * φ (pushProj ℓ v x) ≤ g (pushProj ℓ v x)) :
    levelPush hv r hg hφ x = x + φ (pushProj ℓ v x) • v := by
  rw [levelPush_apply, hx, sub_self, capLiftAmt_zero h0 hc]

theorem apply_levelPush_of_level {x : Fin n → ℝ} (hx : ℓ x = r) (h0 : 0 ≤ φ (pushProj ℓ v x))
    (hc : 2 * φ (pushProj ℓ v x) ≤ g (pushProj ℓ v x)) :
    ℓ (levelPush hv r hg hφ x) = r + φ (pushProj ℓ v x) := by
  rw [levelPush_of_level hx h0 hc, apply_add_smul_of_eq_one hv, hx]

/-- The push is supported where the height is positive and the thickness exceeds the distance
to the level. -/
theorem isSupportedIn_levelPush : (levelPush hv r hg hφ).IsSupportedIn
    {x | 0 < φ (pushProj ℓ v x) ∧ |ℓ x - r| < g (pushProj ℓ v x)} := fun x hx => by
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hx
  rcases hx with h | h
  · exact levelPush_eq_self_of_nonpos h
  · exact levelPush_eq_self_of_le_abs h

end Push

/-! ### Pushing a cap -/

section Cap

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {v : Fin 3 → ℝ} {r ε : ℝ} {g φ : (Fin 3 → ℝ) → ℝ}
  {S E E' : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}

/-- **Push data for a cap.** The cap `E` lies in the level `ℓ = r`; `E' ⊇ E` is a disk of `S` in
`{r ≤ ℓ < r + ε}` (a collar of the rim of `E` in `S`, on the side where `S` leaves the level)
meeting the level only in `E`; the height `φ` is positive on `E \ {p}` and not positive at `p`,
`2 φ ≤ g` on `E` and `g ≤ ε`; the push fixes every point of `S \ E'`. -/
structure IsCapPushData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) (r ε : ℝ)
    (g φ : (Fin 3 → ℝ) → ℝ) (S E E' : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Prop where
  subset_collar : E ⊆ E'
  collar_subset : E' ⊆ S
  level : E ⊆ {x | ℓ x = r}
  collar_level : E' ∩ {x | ℓ x = r} ⊆ E
  collar_ge : E' ⊆ {x | r ≤ ℓ x}
  collar_lt : E' ⊆ {x | ℓ x < r + ε}
  le_eps : ∀ y, g y ≤ ε
  pos : ∀ x ∈ E, x ≠ p → 0 < φ (pushProj ℓ v x)
  at_vertex : φ (pushProj ℓ v p) ≤ 0
  half : ∀ x ∈ E, 2 * φ (pushProj ℓ v x) ≤ g (pushProj ℓ v x)
  fix : ∀ x ∈ S, x ∉ E' → φ (pushProj ℓ v x) ≤ 0 ∨ g (pushProj ℓ v x) ≤ |ℓ x - r|

namespace IsCapPushData

variable {hv : ℓ v = 1} {hg : TauCeti.IsPLOn g univ} {hφ : TauCeti.IsPLOn φ univ}

theorem collar_inter_level (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    E' ∩ {x | ℓ x = r} = E :=
  h.collar_level.antisymm fun _ hx => ⟨h.subset_collar hx, h.level hx⟩

theorem apply_eq_self (h : IsCapPushData ℓ v r ε g φ S E E' p) {x : Fin 3 → ℝ} (hx : x ∈ S)
    (hxE : x ∉ E') : levelPush hv r hg hφ x = x := by
  rcases h.fix x hx hxE with h' | h'
  · exact levelPush_eq_self_of_nonpos h'
  · exact levelPush_eq_self_of_le_abs h'

theorem apply_vertex (_h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ p = p :=
  levelPush_eq_self_of_nonpos _h.at_vertex

/-- The points of `E \ {p}` leave the level upwards. -/
theorem level_lt_apply (h : IsCapPushData ℓ v r ε g φ S E E' p) {x : Fin 3 → ℝ} (hx : x ∈ E)
    (hxp : x ≠ p) : r < ℓ (levelPush hv r hg hφ x) := by
  have hpos := h.pos x hx hxp
  rw [apply_levelPush_of_level (h.level hx) hpos.le (h.half x hx)]
  linarith

/-- The cone cap lies in `{r ≤ ℓ < r + ε}`. -/
theorem image_collar_subset (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ '' E' ⊆ {x | r ≤ ℓ x ∧ ℓ x < r + ε} := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(h.collar_ge hx).trans (le_levelPush x), ?_⟩
  by_cases hxg : ℓ x < r + g (pushProj ℓ v x)
  · exact (levelPush_lt hxg).trans_le (by linarith [h.le_eps (pushProj ℓ v x)])
  · have hr : r ≤ ℓ x := h.collar_ge hx
    push Not at hxg
    rw [levelPush_eq_self_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith)]
    exact h.collar_lt hx

/-- **The cone cap meets the level only in `E ∩ {p}`.** -/
theorem image_collar_inter_level (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ '' E' ∩ {x | ℓ x = r} = E ∩ {p} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hy' : ℓ (levelPush hv r hg hφ x) = r := hy
    have hxr : ℓ x = r := le_antisymm (hy' ▸ le_levelPush x) (h.collar_ge hx)
    have hxE : x ∈ E := h.collar_level ⟨hx, hxr⟩
    by_cases hxp : x = p
    · subst hxp
      rw [h.apply_vertex]
      exact ⟨hxE, rfl⟩
    · exact absurd hy' (h.level_lt_apply hxE hxp).ne'
  · rintro ⟨hyE, rfl⟩
    refine ⟨⟨y, h.subset_collar hyE, h.apply_vertex⟩, h.level hyE⟩

/-- **The pushed sphere** is the unmoved part `S \ E'` together with the cone cap. -/
theorem image_eq (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ '' S = (S \ E') ∪ levelPush hv r hg hφ '' E' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxE : x ∈ E'
    · exact Or.inr ⟨x, hxE, rfl⟩
    · rw [h.apply_eq_self hx hxE]
      exact Or.inl ⟨hx, hxE⟩
  · rintro (⟨hy, hyE⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨y, hy, h.apply_eq_self hy hyE⟩
    · exact ⟨x, h.collar_subset hx, rfl⟩

/-- The cone cap misses the unmoved part. -/
theorem disjoint_image_collar (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    Disjoint (S \ E') (levelPush hv r hg hφ '' E') := by
  refine Set.disjoint_left.2 fun y ⟨hy, hyE⟩ ⟨x, hx, hxy⟩ => hyE ?_
  have : levelPush hv r hg hφ x = levelPush hv r hg hφ y := by rw [hxy, h.apply_eq_self hy hyE]
  exact (levelPush hv r hg hφ).injective this ▸ hx

/-- The cap is replaced by the cone cap: the pushed sphere minus the cone cap is `S \ E'`. -/
theorem image_sdiff (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ '' S \ levelPush hv r hg hφ '' E' = S \ E' := by
  rw [h.image_eq, union_sdiff_right, sdiff_eq_left.2 h.disjoint_image_collar]

/-- **The new slice at the level** is the old slice minus `E`, plus `E ∩ {p}`. -/
theorem image_inter_level (h : IsCapPushData ℓ v r ε g φ S E E' p) :
    levelPush hv r hg hφ '' S ∩ {x | ℓ x = r} = ((S ∩ {x | ℓ x = r}) \ E) ∪ (E ∩ {p}) := by
  rw [h.image_eq, union_inter_distrib_right, h.image_collar_inter_level]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, hxE⟩, hxr⟩
    exact ⟨⟨hx, hxr⟩, fun h' => hxE (h.subset_collar h')⟩
  · rintro ⟨⟨hx, hxr⟩, hxE⟩
    exact ⟨⟨hx, fun h' => hxE (h.collar_level ⟨h', hxr⟩)⟩, hxr⟩

/-- The pushed sphere stays in every slab `(a, b)` containing `S` with `a < r`, `r + ε ≤ b`. -/
theorem image_subset_slab (h : IsCapPushData ℓ v r ε g φ S E E' p) {a b : ℝ}
    (hS : S ⊆ {x | a < ℓ x ∧ ℓ x < b}) (ha : a < r) (hb : r + ε ≤ b) :
    levelPush hv r hg hφ '' S ⊆ {x | a < ℓ x ∧ ℓ x < b} := by
  rw [h.image_eq]
  rintro y (⟨hy, _⟩ | hy)
  · exact hS hy
  · obtain ⟨h₁, h₂⟩ := h.image_collar_subset hy
    exact ⟨by linarith, by linarith⟩

/-- **The ball equivalence.** `S` bounds a PL ball iff the pushed sphere does. -/
theorem exists_isPLBallFilling_iff (_h : IsCapPushData ℓ v r ε g φ S E E' p) :
    (∃ B, IsPLBallFilling 3 S B) ↔ ∃ B, IsPLBallFilling 3 (levelPush hv r hg hφ '' S) B := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨_, hB.image_plAuto (levelPush hv r hg hφ)⟩
  · rintro ⟨B, hB⟩
    have := hB.image_plAuto (levelPush hv r hg hφ).symm
    rw [PLAuto.symm_image_image] at this
    exact ⟨_, this⟩

/-- The pushed sphere is a PL sphere iff `S` is. -/
theorem nonempty_plHomeo_iff (_h : IsCapPushData ℓ v r ε g φ S E E' p) {m : ℕ}
    {Y : Set (Fin m → ℝ)} :
    Nonempty (PLHomeo S Y) ↔ Nonempty (PLHomeo (levelPush hv r hg hφ '' S) Y) :=
  ⟨fun ⟨f⟩ => ⟨((levelPush hv r hg hφ).restrict rfl).symm.trans f⟩,
    fun ⟨f⟩ => ⟨((levelPush hv r hg hφ).restrict rfl).trans f⟩⟩

/-- The cone cap is a PL disk iff `E'` is. -/
theorem nonempty_plHomeo_collar_iff (_h : IsCapPushData ℓ v r ε g φ S E E' p) {m : ℕ}
    {Y : Set (Fin m → ℝ)} :
    Nonempty (PLHomeo E' Y) ↔ Nonempty (PLHomeo (levelPush hv r hg hφ '' E') Y) :=
  ⟨fun ⟨f⟩ => ⟨((levelPush hv r hg hφ).restrict rfl).symm.trans f⟩,
    fun ⟨f⟩ => ⟨((levelPush hv r hg hφ).restrict rfl).trans f⟩⟩

end IsCapPushData

end Cap

/-! ### Cone caps -/

section ConeCap

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {ε : ℝ} {S E E' S' C : Set (Fin 3 → ℝ)}

/-- **A cone-cap push** of the flat cap `E ⊆ S` at the level of `p`: the new sphere `S'` is
`S \ E'` (`E'` a collar of `E` in `S`) together with a **cone cap** `C`, a PL disk in a closed
half-slab of width `ε` next to the level meeting the level only in `E ∩ {p}`. `S` bounds a PL ball
iff `S'` does. -/
structure IsConeCapPush (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (ε : ℝ)
    (S E E' S' C : Set (Fin 3 → ℝ)) : Prop where
  filling_iff : (∃ B, IsPLBallFilling 3 S B) ↔ ∃ B, IsPLBallFilling 3 S' B
  sphere_iff : Nonempty (PLHomeo S (diskBoundary 3)) ↔ Nonempty (PLHomeo S' (diskBoundary 3))
  subset_collar : E ⊆ E'
  collar_subset : E' ⊆ S
  cap_subset : C ⊆ S'
  disk_iff : Nonempty (PLHomeo E' (closedDisk 2)) ↔ Nonempty (PLHomeo C (closedDisk 2))
  side : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ E' ∪ C ⊆ {x | 0 ≤ s * (ℓ x - ℓ p) ∧ s * (ℓ x - ℓ p) < ε}
  collar_level : E' ∩ {x | ℓ x = ℓ p} = E
  cap_level : C ∩ {x | ℓ x = ℓ p} = E ∩ {p}
  eq_union : S' = (S \ E') ∪ C
  disjoint : Disjoint (S \ E') C

namespace IsConeCapPush

theorem sdiff_eq (h : IsConeCapPush ℓ p ε S E E' S' C) : S' \ C = S \ E' := by
  rw [h.eq_union, union_sdiff_right, sdiff_eq_left.2 h.disjoint]

/-- **The new slice at the level of `p`**: the old one minus `E`, plus `E ∩ {p}`. -/
theorem inter_level (h : IsConeCapPush ℓ p ε S E E' S' C) :
    S' ∩ {x | ℓ x = ℓ p} = ((S ∩ {x | ℓ x = ℓ p}) \ E) ∪ (E ∩ {p}) := by
  rw [h.eq_union, union_inter_distrib_right, h.cap_level, ← h.collar_level]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq]
  tauto

theorem abs_sub_lt (h : IsConeCapPush ℓ p ε S E E' S' C) {x : Fin 3 → ℝ} (hx : x ∈ E' ∪ C) :
    |ℓ x - ℓ p| < ε := by
  obtain ⟨s, hs, hsub⟩ := h.side
  obtain ⟨h₁, h₂⟩ := hsub hx
  rcases hs with rfl | rfl
  · rw [_root_.abs_lt]; constructor <;> linarith
  · rw [_root_.abs_lt]; constructor <;> linarith

/-- The new sphere stays in every slab around the level of `p` of half-width at least `ε`. -/
theorem subset_slab (h : IsConeCapPush ℓ p ε S E E' S' C) {a b : ℝ}
    (hS : S ⊆ {x | a < ℓ x ∧ ℓ x < b}) (ha : a ≤ ℓ p - ε) (hb : ℓ p + ε ≤ b) :
    S' ⊆ {x | a < ℓ x ∧ ℓ x < b} := by
  rw [h.eq_union]
  rintro y (⟨hy, _⟩ | hy)
  · exact hS hy
  · have := _root_.abs_lt.1 (h.abs_sub_lt (Or.inr hy))
    exact ⟨by linarith, by linarith⟩

/-- A subset of `S` meeting the collar in at most `p` stays in the new sphere off `p`, and meets
the cone cap in at most `p`. -/
theorem sdiff_subset_of_inter_collar (h : IsConeCapPush ℓ p ε S E E' S' C) {X : Set (Fin 3 → ℝ)}
    (hX : X ⊆ S) (hXE : X ∩ E' ⊆ {p}) : X \ {p} ⊆ S' \ C := by
  rw [h.sdiff_eq]
  exact fun x hx => ⟨hX hx.1, fun h' => hx.2 (hXE ⟨hx.1, h'⟩)⟩

theorem inter_cap_subset (h : IsConeCapPush ℓ p ε S E E' S' C) {X : Set (Fin 3 → ℝ)}
    (hX : X ⊆ S) (hXE : X ∩ E' ⊆ {p}) : X ∩ C ⊆ {p} := by
  intro x ⟨hx, hxC⟩
  by_contra hxp
  exact (h.sdiff_subset_of_inter_collar hX hXE ⟨hx, hxp⟩).2 hxC

/-- The roles of the two sides: a cone-cap push for `-ℓ` is one for `ℓ`. -/
theorem of_neg (h : IsConeCapPush (-ℓ) p ε S E E' S' C) : IsConeCapPush ℓ p ε S E E' S' C := by
  have hlev : {x : Fin 3 → ℝ | (-ℓ) x = (-ℓ) p} = {x | ℓ x = ℓ p} := by
    ext x
    change -ℓ x = -ℓ p ↔ ℓ x = ℓ p
    exact neg_inj
  refine ⟨h.filling_iff, h.sphere_iff, h.subset_collar, h.collar_subset, h.cap_subset, h.disk_iff,
    ?_, hlev ▸ h.collar_level, hlev ▸ h.cap_level, h.eq_union, h.disjoint⟩
  obtain ⟨s, hs, hsub⟩ := h.side
  refine ⟨-s, hs.symm.imp (fun h' => by rw [h']; norm_num) (fun h' => by rw [h']), ?_⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := hsub hx
  change 0 ≤ s * (-ℓ x - -ℓ p) at h₁
  change s * (-ℓ x - -ℓ p) < ε at h₂
  constructor <;> nlinarith

end IsConeCapPush

/-- **Push data give a cone-cap push.** -/
theorem IsCapPushData.isConeCapPush {v : Fin 3 → ℝ} {g φ : (Fin 3 → ℝ) → ℝ}
    (h : IsCapPushData ℓ v (ℓ p) ε g φ S E E' p) (hv : ℓ v = 1) (hg : TauCeti.IsPLOn g univ)
    (hφ : TauCeti.IsPLOn φ univ) :
    IsConeCapPush ℓ p ε S E E' (levelPush hv (ℓ p) hg hφ '' S) (levelPush hv (ℓ p) hg hφ '' E') :=
  { filling_iff := h.exists_isPLBallFilling_iff
    sphere_iff := h.nonempty_plHomeo_iff
    subset_collar := h.subset_collar
    collar_subset := h.collar_subset
    cap_subset := image_mono h.collar_subset
    disk_iff := h.nonempty_plHomeo_collar_iff
    side := ⟨1, Or.inl rfl, fun x hx => by
      rcases hx with hx | hx
      · have h₁ : ℓ p ≤ ℓ x := h.collar_ge hx
        have h₂ : ℓ x < ℓ p + ε := h.collar_lt hx
        constructor <;> linarith
      · obtain ⟨h₁, h₂⟩ := h.image_collar_subset hx
        constructor <;> linarith⟩
    collar_level := h.collar_inter_level
    cap_level := h.image_collar_inter_level
    eq_union := h.image_eq
    disjoint := h.disjoint_image_collar }

end ConeCap

/-! ### The named local step -/

section Step

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **Push data for every flat cap at the level of `p`** (the remaining local geometry of the cone
push). In a relaxed thin piece with level data, every cap `E` lying in the level of `p` has, for
every `ε > 0`, push data on one side of the level (for `ℓ` or `-ℓ`): a PL disk `E' ⊇ E` of `S`
(a collar of the rim of `E` on the side where `S` leaves the level), a direction `v`, and PL
functions `g`, `φ` (a cone from `p` near `p`) with `IsCapPushData`. -/
def PetalCapPushAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ε > 0,
      ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
        ∃ (v : Fin 3 → ℝ) (E' : Set (Fin 3 → ℝ)) (g φ : (Fin 3 → ℝ) → ℝ), ℓ' v = 1 ∧
          TauCeti.IsPLOn g univ ∧ TauCeti.IsPLOn φ univ ∧ Nonempty (PLHomeo E' (closedDisk 2)) ∧
          IsCapPushData ℓ' v (ℓ' p) ε g φ S E E' p

/-- **The cone-cap push of a flat cap at the level of `p`.** Given `PetalCapPushAt`, every cap `E`
at the level of `p` of a relaxed thin piece with level data can be replaced, for every small
`ε > 0`, by a cone cap: the new sphere is a PL sphere in the same slab, bounds a ball iff `S` does,
its slice at the level is the old one minus `E` (plus `E ∩ {p}`), the cone cap is a PL disk, and
every other cap of `S` stays in the new sphere off `p` and meets the cone cap in at most `p`. -/
theorem exists_isConeCapPush_of_petalCapPushAt (hpush : PetalCapPushAt K₀ ℓ p δ)
    {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    {L P : Finset (List (Fin 3 → ℝ))} (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) {ε : ℝ} (hε : 0 < ε) (hεa : a ≤ ℓ p - ε) (hεb : ℓ p + ε ≤ b)
    (hεc : c < ℓ p - ε) (hεd : ℓ p + ε < d) :
    ∃ E' S' C, IsConeCapPush ℓ p ε S E E' S' C ∧ Nonempty (PLHomeo S' (diskBoundary 3)) ∧
      Nonempty (PLHomeo C (closedDisk 2)) ∧ S' ⊆ {x | a < ℓ x ∧ ℓ x < b} ∧
      ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ \ {p} ⊆ S' \ C ∧ E₂ ∩ C ⊆ {p} := by
  obtain ⟨ℓ', hℓ', v, E', g, φ, hv, hg, hφ, hE', hd⟩ := hpush H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  have key : ∃ S' C, IsConeCapPush ℓ p ε S E E' S' C := by
    rcases hℓ' with rfl | rfl
    · exact ⟨_, _, hd.isConeCapPush hv hg hφ⟩
    · exact ⟨_, _, (hd.isConeCapPush hv hg hφ).of_neg⟩
  obtain ⟨S', C, hC⟩ := key
  refine ⟨E', S', C, hC, hC.sphere_iff.1 hI.sphere, hC.disk_iff.1 hE',
    hC.subset_slab hI.slab hεa hεb, fun E₂ hE₂ hne => ?_⟩
  have hsub : E₂ ⊆ S := hI.caps.subset E₂ hE₂
  have hinter : E₂ ∩ E' ⊆ {p} := by
    intro x ⟨hx₂, hx'⟩
    obtain ⟨r, hr, hE₂r⟩ := hI.caps.level E₂ hE₂
    have hxr : ℓ x = r := hE₂r hx₂
    have hxa := _root_.abs_lt.1 (hC.abs_sub_lt (Or.inl hx'))
    by_cases hrp : r = ℓ p
    · have hxE : x ∈ E := by
        rw [← hC.collar_level]
        exact ⟨hx', show ℓ x = ℓ p by rw [hxr, hrp]⟩
      rcases hI.caps.touch hE₂ hE hne with hdis | ⟨_, _, hsubp⟩
      · exact absurd hxE (Set.disjoint_left.1 hdis hx₂)
      · exact hsubp ⟨hx₂, hxE⟩
    · exact absurd ⟨by linarith, by linarith⟩ (hI.off r hr hrp)
  exact ⟨hC.sdiff_subset_of_inter_collar hsub hinter, hC.inter_cap_subset hsub hinter⟩

end Step

end FCT.Geometry
