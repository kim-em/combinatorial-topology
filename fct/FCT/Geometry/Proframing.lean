module

public import FCT.Geometry.FramedComplex

/-!
# Proframings of simplicial complexes and their gradient framings

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering), §3.2.  An **`n`-proframing** of an
ordered simplicial complex `K` (Def 3.2.25) is a tower `K = K_n → K_{n-1} → ⋯ → K_0 = [0]` of
ordered simplicial surjections which restricts on every simplex to an `n`-embedded proframe, a
tower of degeneracies each lowering the dimension by at most one (Def 3.2.5).  The **gradient
framing** (Def 3.2.30) frames each simplex by the gradient of its restricted proframe (Def 3.2.15):
a spine vector is labelled by the step of the tower that collapses it.

* `CTower n K`: a tower of `n` ordered simplicial surjections from `K` to a point.
* `CTower.IsProframing`: each step collapses at most one spine vector of each simplex, so that the
  restriction to every simplex is a proframe.
* `CTower.lev`: the step at which two vertices are identified; on the vectors of a simplex it
  composes by the minimum (`CTower.lev_trans`).
* **`CTower.gradFraming`**: the gradient framing of a proframing, an `n`-framing of `K`
  (`CTower.lab_gradFraming`: the label of a vector is the step collapsing it).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Finset

/-! ### Monotone surjections of simplices -/

/-- A monotone surjection of simplices sends a spine vector to a spine vector or a point. -/
lemma succ_le_of_surjective {m l : ℕ} {s : Fin (m + 1) →o Fin (l + 1)} (hs : Function.Surjective s)
    (i : Fin m) : (s i.succ).val ≤ (s i.castSucc).val + 1 := by
  by_contra h
  have hl : (s i.castSucc).val + 1 < l + 1 := by have := (s i.succ).isLt; omega
  obtain ⟨c, hc⟩ := hs ⟨(s i.castSucc).val + 1, hl⟩
  rcases le_or_gt c i.castSucc with hci | hci
  · have := Fin.le_def.1 (s.monotone hci)
    rw [hc] at this
    simp at this
  · have : i.succ ≤ c := Fin.le_def.2 (by have := Fin.lt_def.1 hci; simp at this ⊢; omega)
    have := Fin.le_def.1 (s.monotone this)
    rw [hc] at this
    simp only at this
    omega

/-! ### Towers of complexes -/

/-- A **tower of ordered simplicial surjections** `K = K_n → ⋯ → K_0` ending in a point: each map
is simplicial, and every simplex of its target lifts to a simplex of its source. -/
inductive CTower : ℕ → (V : Type u) → OrdComplex V → Type (u + 1)
  | nil {V : Type u} (K : OrdComplex V) (h : Subsingleton V) : CTower 0 V K
  | cons {n : ℕ} {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} (p : V → W)
      (hp : K.IsMap L p)
      (hs : ∀ ⦃l : ℕ⦄ ⦃y : Fin (l + 1) → W⦄, L.IsSimplex y → ∃ x, K.IsSimplex x ∧ p ∘ x = y)
      (T : CTower n W L) : CTower (n + 1) V K

namespace CTower

variable {n : ℕ} {V : Type u} {K : OrdComplex V}

/-- The tower **restricts to a proframe on every simplex**: no step collapses two spine vectors of
one simplex (Def 3.2.25, with the proframes of simplices of Def 3.2.5). -/
def IsProframing : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → CTower n V K → Prop
  | _, _, _, nil _ _ => True
  | _, _, K, cons p _ _ T => (∀ ⦃m : ℕ⦄ ⦃x : Fin (m + 1) → _⦄, K.IsSimplex x → ∀ i j : Fin m,
      p (x i.castSucc) = p (x i.succ) → p (x j.castSucc) = p (x j.succ) → i = j) ∧ T.IsProframing

/-- The **step identifying two vertices**, counted from the bottom (`Fin.last` for the top step);
`none` for equal vertices. -/
def lev : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → CTower n V K → V → V → Option (Fin n)
  | _, _, _, nil _ _, _, _ => none
  | n + 1, _, _, cons p _ _ T, a, b =>
    haveI := Classical.propDecidable
    if p a = p b then (if a = b then none else some (Fin.last n))
    else (T.lev (p a) (p b)).map Fin.castSucc

lemma lev_cons {W : Type u} {L : OrdComplex W} (p : V → W) (hp hs) (T : CTower n W L) (a b : V) :
    (cons (K := K) p hp hs T).lev a b = haveI := Classical.propDecidable;
      if p a = p b then (if a = b then none else some (Fin.last n))
      else (T.lev (p a) (p b)).map Fin.castSucc := rfl

lemma lev_eq_none_iff : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → (T : CTower n V K) →
    (a b : V) → T.lev a b = none ↔ a = b
  | _, _, _, nil _ h, a, b => ⟨fun _ => Subsingleton.elim a b, fun _ => rfl⟩
  | _, _, _, cons p _ _ T, a, b => by
    rw [lev_cons]
    by_cases h : p a = p b
    · simp only [h, ite_true]
      split_ifs with h' <;> simp [h']
    · simp only [h, ite_false, Option.map_eq_none_iff, lev_eq_none_iff T]
      exact iff_of_false id fun e => h (congrArg p e)

lemma lev_isSome (T : CTower n V K) {a b : V} (h : a ≠ b) : (T.lev a b).isSome :=
  Option.isSome_iff_ne_none.2 fun e => h ((T.lev_eq_none_iff a b).1 e)

/-- The **gradient label** of two distinct vertices: the step identifying them. -/
def glab (T : CTower n V K) {a b : V} (h : a ≠ b) : Fin n := (T.lev a b).get (T.lev_isSome h)

lemma glab_congr (T : CTower n V K) {a b a' b' : V} (h : a ≠ b) (ha : a = a') (hb : b = b') :
    T.glab h = T.glab (ha ▸ hb ▸ h) := by
  subst ha hb; rfl

lemma glab_cons_eq {W : Type u} {L : OrdComplex W} (p : V → W) (hp hs) (T : CTower n W L)
    {a b : V} (h : a ≠ b) (e : p a = p b) :
    (cons (K := K) p hp hs T).glab h = Fin.last n := by
  simp only [glab, lev_cons, e, ite_true, h, ite_false, Option.get_some]

lemma glab_cons_ne {W : Type u} {L : OrdComplex W} (p : V → W) (hp hs) (T : CTower n W L)
    {a b : V} (h : a ≠ b) (e : p a ≠ p b) :
    (cons (K := K) p hp hs T).glab h = (T.glab e).castSucc := by
  simp only [glab, lev_cons, e, ite_false, Option.get_map]

/-- In a simplex, the step identifying the ends of a vector `a → c` is the earlier of those for
`a → b` and `b → c`. -/
theorem glab_trans : {n : ℕ} → {V : Type u} → {K : OrdComplex V} → (T : CTower n V K) →
    T.IsProframing → {m : ℕ} → {x : Fin (m + 1) → V} → (hx : K.IsSimplex x) →
    {a b c : Fin (m + 1)} → (hab : a < b) → (hbc : b < c) →
    T.glab ((K.injective hx).ne (hab.trans hbc).ne) =
      min (T.glab ((K.injective hx).ne hab.ne)) (T.glab ((K.injective hx).ne hbc.ne))
  | _, _, _, nil _ h, _, _, _, hx, _, _, _, hab, _ =>
    absurd (Subsingleton.elim _ _) ((OrdComplex.injective _ hx).ne hab.ne)
  | n + 1, _, K, cons p hp hs T, hT, m, x, hx, a, b, c, hab, hbc => by
    obtain ⟨l, y, s, hy, hsurj, e⟩ := hp hx
    have hpx : ∀ d, p (x d) = y (s d) := fun d => congrFun e d
    /- At most one spine vector of `x` is collapsed, so `p` does not identify three points. -/
    have three : ¬ (p (x a) = p (x b) ∧ p (x b) = p (x c)) := by
      rintro ⟨h₁, h₂⟩
      have hb := Fin.lt_def.1 hbc
      have ha := Fin.lt_def.1 hab
      have hc := c.isLt
      have mono : ∀ d, a ≤ d → d ≤ c → s d = s a := fun d h₁' h₂' => by
        have e₁ : s a = s c := ((OrdComplex.injective _ hy).eq_iff).1 (by
          rw [← hpx, ← hpx, h₁, h₂])
        exact le_antisymm (e₁ ▸ s.monotone h₂') (s.monotone h₁')
      let i : Fin m := ⟨a.val, by omega⟩
      let j : Fin m := ⟨a.val + 1, by omega⟩
      have hm : ∀ d : Fin (m + 1), a.val ≤ d.val → d.val ≤ c.val → s d = s a :=
        fun d h h' => mono d (Fin.le_def.2 h) (Fin.le_def.2 h')
      have hi := hT.1 hx i j
        (by rw [hpx, hpx, hm i.castSucc (by simp [i]) (by simp [i]; omega),
          hm i.succ (by simp [i]) (by simp [i]; omega)])
        (by rw [hpx, hpx, hm j.castSucc (by simp [j]) (by simp [j]; omega),
          hm j.succ (by simp [j]; omega) (by simp [j]; omega)])
      simp [i, j, Fin.ext_iff] at hi
    have hsab : ∀ {d d' : Fin (m + 1)}, d < d' → p (x d) ≠ p (x d') → s d < s d' :=
      fun hdd h => lt_of_le_of_ne (s.monotone hdd.le) fun e' => h (by rw [hpx, hpx, e'])
    have tr : ∀ {d d' : Fin (m + 1)} (h : p (x d) ≠ p (x d')),
        T.glab h = T.glab (hpx d ▸ hpx d' ▸ h) := fun h => T.glab_congr h (hpx _) (hpx _)
    by_cases h₁ : p (x a) = p (x b)
    · have h₂ : p (x b) ≠ p (x c) := fun h₂ => three ⟨h₁, h₂⟩
      have h₃ : p (x a) ≠ p (x c) := h₁ ▸ h₂
      rw [glab_cons_ne _ _ _ _ _ h₃, glab_cons_eq _ _ _ _ _ h₁, glab_cons_ne _ _ _ _ _ h₂,
        min_eq_right (Fin.le_last _)]
      exact congrArg Fin.castSucc (T.glab_congr h₃ h₁ rfl)
    by_cases h₂ : p (x b) = p (x c)
    · have h₃ : p (x a) ≠ p (x c) := h₂ ▸ h₁
      rw [glab_cons_ne _ _ _ _ _ h₃, glab_cons_eq _ _ _ _ _ h₂, glab_cons_ne _ _ _ _ _ h₁,
        min_eq_left (Fin.le_last _)]
      exact congrArg Fin.castSucc (T.glab_congr h₃ rfl h₂.symm)
    have h₃ : p (x a) ≠ p (x c) := fun e' => by
      have l₁ := s.monotone hab.le
      have l₂ := s.monotone hbc.le
      have e'' : s a = s c := ((OrdComplex.injective _ hy).eq_iff).1 (by rw [← hpx, ← hpx, e'])
      exact h₁ (by rw [hpx, hpx, le_antisymm l₁ (e'' ▸ l₂)])
    rw [glab_cons_ne _ _ _ _ _ h₃, glab_cons_ne _ _ _ _ _ h₁, glab_cons_ne _ _ _ _ _ h₂,
      ← (Fin.strictMono_castSucc.monotone).map_min, tr h₃, tr h₁, tr h₂]
    exact congrArg Fin.castSucc (glab_trans T hT.2 hy (hsab hab h₁) (hsab hbc h₂))

/-- **The gradient labels of distinct spine vectors of a simplex are distinct**: each step of a
proframing collapses at most one spine vector. -/
theorem glab_spine_injective : {n : ℕ} → {V : Type u} → {K : OrdComplex V} →
    (T : CTower n V K) → T.IsProframing → {m : ℕ} → {x : Fin (m + 1) → V} →
    (hx : K.IsSimplex x) → {i j : Fin m} →
    T.glab ((K.injective hx).ne (Fin.castSucc_lt_succ (i := i)).ne) =
      T.glab ((K.injective hx).ne (Fin.castSucc_lt_succ (i := j)).ne) → i = j
  | _, _, _, nil _ h, _, _, _, hx, i, _, _ =>
    absurd (Subsingleton.elim _ _) ((OrdComplex.injective _ hx).ne
      (Fin.castSucc_lt_succ (i := i)).ne)
  | n + 1, _, K, cons p hp hs T, hT, m, x, hx, i, j, e => by
    obtain ⟨l, y, s, hy, hsurj, ex⟩ := hp hx
    have hpx : ∀ d, p (x d) = y (s d) := fun d => congrFun ex d
    by_cases hi : p (x i.castSucc) = p (x i.succ) <;> by_cases hj : p (x j.castSucc) = p (x j.succ)
    · exact hT.1 hx i j hi hj
    · rw [glab_cons_eq _ _ _ _ _ hi, glab_cons_ne _ _ _ _ _ hj] at e
      exact absurd e.symm (Fin.castSucc_ne_last _)
    · rw [glab_cons_ne _ _ _ _ _ hi, glab_cons_eq _ _ _ _ _ hj] at e
      exact absurd e (Fin.castSucc_ne_last _)
    rw [glab_cons_ne _ _ _ _ _ hi, glab_cons_ne _ _ _ _ _ hj, Fin.castSucc_inj] at e
    /- A spine vector not collapsed by `p` maps to a spine vector of the image simplex. -/
    have spine : ∀ k : Fin m, p (x k.castSucc) ≠ p (x k.succ) →
        ∃ k' : Fin l, s k.castSucc = k'.castSucc ∧ s k.succ = k'.succ := fun k hk => by
      have h₁ := succ_le_of_surjective hsurj k
      have h₂ : s k.castSucc ≠ s k.succ := fun e' => hk (by rw [hpx, hpx, e'])
      have h₃ := Fin.le_def.1 (s.monotone (Fin.castSucc_lt_succ (i := k)).le)
      have h₄ : (s k.castSucc).val ≠ (s k.succ).val := fun e' => h₂ (Fin.ext e')
      have := (s k.succ).isLt
      exact ⟨⟨(s k.castSucc).val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
    obtain ⟨i', hi₁, hi₂⟩ := spine i hi
    obtain ⟨j', hj₁, hj₂⟩ := spine j hj
    rw [T.glab_congr hi (hpx _) (hpx _), T.glab_congr hj (hpx _) (hpx _),
      T.glab_congr _ (congrArg y hi₁) (congrArg y hi₂),
      T.glab_congr _ (congrArg y hj₁) (congrArg y hj₂)] at e
    have e' : i' = j' := glab_spine_injective T hT.2 hy e
    subst e'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Fin.le_def.1 (s.monotone (Fin.succ_le_castSucc_iff.2 hlt))
      rw [hi₂, hj₁] at this
      simp at this
    · have := Fin.le_def.1 (s.monotone (Fin.succ_le_castSucc_iff.2 hlt))
      rw [hj₂, hi₁] at this
      simp at this

/-- The **gradient frame** of a simplex (Def 3.2.15 for the restricted proframe): each spine vector
is labelled by the step collapsing it. -/
def gradFrame (T : CTower n V K) (hT : T.IsProframing) {m : ℕ} {x : Fin (m + 1) → V}
    (hx : K.IsSimplex x) : EmbFrame n m :=
  ⟨fun i => T.glab ((K.injective hx).ne (Fin.castSucc_lt_succ (i := i)).ne),
    fun _ _ e => T.glab_spine_injective hT hx e⟩

/-- **The gradient label of a vector of a simplex is the step collapsing it.** -/
theorem label_gradFrame (T : CTower n V K) (hT : T.IsProframing) {m : ℕ} {x : Fin (m + 1) → V}
    (hx : K.IsSimplex x) {a b : Fin (m + 1)} (h : a < b) :
    (T.gradFrame hT hx).label h = T.glab ((K.injective hx).ne h.ne) :=
  ((T.gradFrame hT hx).label_eq_of_spine (fun h => T.glab ((K.injective hx).ne h.ne))
    (fun _ => rfl) (fun hab hbc => T.glab_trans hT hx hab hbc)
    (fun h ha hb => by subst ha hb; rfl) h).symm

/-- **The gradient framing of a proframing** (Def 3.2.30). -/
def gradFraming (T : CTower n V K) (hT : T.IsProframing) : Framing K n where
  fr _ hx := T.gradFrame hT hx
  restrict x hx f := EmbFrame.ext_label fun _ _ h => by
    rw [EmbFrame.label_restrict, label_gradFrame, label_gradFrame]

theorem lab_gradFraming (T : CTower n V K) (hT : T.IsProframing) {a b : V}
    (h : K.IsSimplex ![a, b]) : (T.gradFraming hT).lab h = T.glab (K.ne_of_isSimplex_pair h) := by
  simp only [Framing.lab, gradFraming]
  rw [← EmbFrame.label_spine, label_gradFrame]
  rfl

/-! ### Proframed maps -/

/-- A **ladder** over `f` between two towers of the same height: simplicial maps at every level,
commuting with the projections, with `f` on top. -/
def IsLadder : {n : ℕ} → {V W : Type u} → {K : OrdComplex V} → {L : OrdComplex W} →
    CTower n V K → CTower n W L → (V → W) → Prop
  | _, _, _, _, _, nil _ _, nil _ _, _ => True
  | _, _, _, K, L, cons p _ _ T, cons p' _ _ T', f =>
    K.IsMap L f ∧ ∃ f', p' ∘ f = f' ∘ p ∧ IsLadder T T' f'

/-- A **proframed map** of proframed complexes (Def 3.2.27): a ladder which on every simplex
restricts to a proframed map of proframed simplices, that is, keeps the step collapsing each vector
it does not degenerate (Def 3.2.11). -/
def IsProframedMap {W : Type u} {L : OrdComplex W} (T : CTower n V K) (T' : CTower n W L)
    (f : V → W) : Prop :=
  IsLadder T T' f ∧ ∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]), f a = f b ∨
    ∃ h' : f a ≠ f b, T'.glab h' = T.glab (K.ne_of_isSimplex_pair h)

lemma IsLadder.isMap {W : Type u} {L : OrdComplex W} : {n : ℕ} → {T : CTower n V K} →
    {T' : CTower n W L} → {f : V → W} → IsLadder T T' f → n ≠ 0 → K.IsMap L f
  | _, cons _ _ _ _, cons _ _ _ _, _, h, _ => h.1

/-- **The gradient of a proframed map is a framed map** of the gradient framings (Def 3.2.31). -/
theorem isMap_gradFraming {W : Type u} {L : OrdComplex W} (T : CTower n V K) (T' : CTower n W L)
    (hT : T.IsProframing) (hT' : T'.IsProframing) {f : V → W} (hf : IsProframedMap T T' f)
    (hfm : K.IsMap L f) : (T.gradFraming hT).IsMap (T'.gradFraming hT') f := by
  refine ⟨hfm, fun m l x hx y hy s hs e a b h => ?_⟩
  have hpx : ∀ d, f (x d) = y (s d) := fun d => congrFun e d
  rcases eq_or_ne (s a) (s b) with h' | h'
  · exact Or.inl h'
  refine Or.inr ⟨lt_of_le_of_ne (s.monotone h.le) h', ?_⟩
  change (T'.gradFrame hT' hy).label _ = (T.gradFrame hT hx).label h
  rw [label_gradFrame, label_gradFrame]
  have hne : f (x a) ≠ f (x b) := by rw [hpx, hpx]; exact (L.injective hy).ne h'
  rcases hf.2 (K.isSimplex_pair hx h) with e' | ⟨h'', e'⟩
  · exact absurd e' hne
  · rw [← T'.glab_congr hne (hpx a) (hpx b)]
    exact e'

end CTower

end FCT.Geometry
