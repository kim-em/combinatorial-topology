module

public import FCT.Geometry.FlagScaffold
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Frames and proframes on simplices: gradient and integral

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700).  An **`n`-embedded frame** of the
standard simplex `[m]` (Def 1.36) is an injective labelling of its spine vectors `i → i + 1` by
the numerals `1, …, n`; the label of an arbitrary vector `a → b` is the least label of the
spine vectors `i → i + 1` with `a ≤ i < b` (Constr 1.52).  A **framed map** (Def 1.62) is a simplicial map that,
on every vector it does not degenerate, preserves the label.

An **`n`-embedded proframe** of `[m]` (Def 1.82) is a tower
`[m] = [m_n] → [m_{n-1}] → ⋯ → [m_0] = [0]` of surjective simplicial maps, each lowering the
dimension by at most one.  A surjective monotone self-map of `[k]` is the identity, and a surjective
monotone map `[k + 1] → [k]` is a degeneracy `σ_j` for a unique `j` (`surjective_eq_id`,
`existsUnique_predAbove`), so a proframe is the list of its steps (`Proframe`): `keep` (the
identity) or `coll j` (the degeneracy collapsing the spine vector `j → j + 1`).  A **proframed map**
(Def 1.97) is a ladder of simplicial maps commuting with the projections (`IsLadder`) which, on
every vector of the top simplex, preserves the step at which it becomes constant or degenerates it.

The gradient frame (Term 1.107) labels a spine vector by the step of the tower that collapses it,
and the integral proframe (Term 1.108, Constr 1.109) collapses the spine vectors in decreasing
order of their labels.  The main results are the correspondence of frames and proframes on
simplices (Cor 1.120, with Term 1.117):

* **`Proframe.gradEquiv`**: the gradient is a bijection from `n`-embedded proframes of `[m]` to
  `n`-embedded frames of `[m]`, with inverse the integral (`Proframe.grad_int`,
  `Proframe.int_grad`).
* **`Proframe.level_eq_label`**: the step at which a vector of `[m]` becomes constant in the tower
  is the label of the vector in the gradient frame, the least label of its spine components.
* **`Proframe.isProframedMap_iff`**: a simplicial map is proframed exactly when it is framed for
  the gradient frames; the lower maps of the ladder exist (`Proframe.isLadder_of_preservesLevels`)
  and are unique (`Proframe.lower_unique`).  With `IsFramedMap.id` and `IsFramedMap.comp` this is
  the equivalence of the categories of embedded framed and proframed simplices, bijective on
  objects and on morphisms.

Indexing: the spine vector `i → i + 1` of `[m]` is `i : Fin m`, and the label `k : Fin n` stands
for the numeral `k + 1`.  The file depends only on Mathlib and the two lemmas on monotone
surjections of `FCT.Geometry.FlagScaffold`.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

open Finset

/-! ### Two `Fin` computations -/

lemma val_predAbove' {m : ℕ} (j : Fin (m + 1)) (k : Fin (m + 2)) :
    (j.predAbove k).val = if j.val < k.val then k.val - 1 else k.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

lemma val_succAbove' {m : ℕ} (j : Fin (m + 1)) (k : Fin m) :
    (j.succAbove k).val = if k.val < j.val then k.val else k.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-! ### Embedded frames -/

/-- An **`n`-embedded frame** of the standard simplex `[m]`: an injective labelling of its spine
vectors `i → i + 1` (`i : Fin m`) by `Fin n`. -/
abbrev EmbFrame (n m : ℕ) : Type := Fin m ↪ Fin n

/-- The spine vectors `i → i + 1`, `a ≤ i < b`, spanned by the vector `a → b` of `[m]`. -/
def spineOf {m : ℕ} (a b : Fin (m + 1)) : Finset (Fin m) :=
  univ.filter fun i => a ≤ i.castSucc ∧ i.succ ≤ b

variable {n m l : ℕ}

lemma mem_spineOf {a b : Fin (m + 1)} {i : Fin m} :
    i ∈ spineOf a b ↔ a.val ≤ i.val ∧ i.val + 1 ≤ b.val := by
  simp [spineOf, Fin.le_def]

lemma spineOf_nonempty {a b : Fin (m + 1)} (h : a < b) : (spineOf a b).Nonempty := by
  have := Fin.lt_def.1 h
  have := b.isLt
  exact ⟨⟨a.val, by omega⟩, mem_spineOf.2 ⟨le_rfl, by simp only; omega⟩⟩

lemma spineOf_spine (i : Fin m) : spineOf i.castSucc i.succ = {i} := by
  ext k
  rw [mem_spineOf, mem_singleton, Fin.ext_iff]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

lemma spineOf_union {a b c : Fin (m + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    spineOf a c = spineOf a b ∪ spineOf b c := by
  have := Fin.le_def.1 hab
  have := Fin.le_def.1 hbc
  ext k
  rw [mem_union, mem_spineOf, mem_spineOf, mem_spineOf]
  omega

/-- The **frame label of a vector** `a → b`: the least label of the spine vectors it spans (DD's
frame restriction to vectors). -/
def EmbFrame.label (F : EmbFrame n m) {a b : Fin (m + 1)} (h : a < b) : Fin n :=
  (spineOf a b).inf' (spineOf_nonempty h) F

lemma EmbFrame.label_congr (F : EmbFrame n m) {a b a' b' : Fin (m + 1)} (h : a < b)
    (ha : a = a') (hb : b = b') : F.label h = F.label (ha ▸ hb ▸ h) := by
  subst ha hb
  rfl

lemma EmbFrame.label_spine (F : EmbFrame n m) (i : Fin m) :
    F.label (Fin.castSucc_lt_succ (i := i)) = F i := by
  simp only [EmbFrame.label, spineOf_spine, inf'_singleton]

lemma EmbFrame.label_trans (F : EmbFrame n m) {a b c : Fin (m + 1)} (hab : a < b)
    (hbc : b < c) : F.label (hab.trans hbc) = min (F.label hab) (F.label hbc) := by
  simp only [EmbFrame.label, spineOf_union hab.le hbc.le]
  exact inf'_union _ _ _

/-- A **framed map** of embedded framed simplices: a simplicial map preserving the label of every
vector it does not degenerate. -/
def IsFramedMap (F : EmbFrame n l) (G : EmbFrame n m) (f : Fin (l + 1) →o Fin (m + 1)) : Prop :=
  ∀ ⦃a b⦄ (h : a < b), f a = f b ∨ ∃ h' : f a < f b, G.label h' = F.label h

lemma IsFramedMap.id (F : EmbFrame n m) : IsFramedMap F F OrderHom.id :=
  fun _ _ h => Or.inr ⟨h, rfl⟩

lemma IsFramedMap.comp {k : ℕ} {F : EmbFrame n l} {G : EmbFrame n m} {H : EmbFrame n k}
    {f : Fin (l + 1) →o Fin (m + 1)} {g : Fin (m + 1) →o Fin (k + 1)} (hf : IsFramedMap F G f)
    (hg : IsFramedMap G H g) : IsFramedMap F H (g.comp f) := by
  intro a b h
  rcases hf h with e | ⟨h', e⟩
  · exact Or.inl (congrArg g e)
  rcases hg h' with e' | ⟨h'', e'⟩
  · exact Or.inl e'
  · exact Or.inr ⟨h'', e'.trans e⟩

/-- Two labellings of the vectors of `[m]` that agree on the spine and take the least label over a
composite vector agree everywhere. -/
lemma eq_of_spine_of_trans (L L' : ∀ {a b : Fin (m + 1)}, a < b → Fin n)
    (hs : ∀ i : Fin m, L (Fin.castSucc_lt_succ (i := i)) = L' (Fin.castSucc_lt_succ (i := i)))
    (hL : ∀ {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c),
      L (hab.trans hbc) = min (L hab) (L hbc))
    (hL' : ∀ {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c),
      L' (hab.trans hbc) = min (L' hab) (L' hbc))
    (hc : ∀ {a b a' b' : Fin (m + 1)} (h : a < b) (ha : a = a') (hb : b = b'),
      L h = L (ha ▸ hb ▸ h) ∧ L' h = L' (ha ▸ hb ▸ h))
    {a b : Fin (m + 1)} (h : a < b) : L h = L' h := by
  suffices ∀ d, ∀ a b : Fin (m + 1), (h : a < b) → b.val - a.val = d → L h = L' h from
    this _ a b h rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h hd
    have hlt := Fin.lt_def.1 h
    have hb := b.isLt
    by_cases h1 : b.val = a.val + 1
    · let i : Fin m := ⟨a.val, by omega⟩
      have ha : i.castSucc = a := Fin.ext rfl
      have hb' : i.succ = b := Fin.ext (by simp [i, h1])
      have e := hs i
      rw [(hc (Fin.castSucc_lt_succ (i := i)) ha hb').1,
        (hc (Fin.castSucc_lt_succ (i := i)) ha hb').2] at e
      exact e
    · let c : Fin (m + 1) := ⟨a.val + 1, by omega⟩
      have hac : a < c := Fin.lt_def.2 (by simp [c])
      have hcb : c < b := Fin.lt_def.2 (by simp only [c]; omega)
      have e₁ := ih (c.val - a.val) (by simp only [c]; omega) a c hac rfl
      have e₂ := ih (b.val - c.val) (by simp only [c]; omega) c b hcb rfl
      calc L h = L (hac.trans hcb) := rfl
        _ = min (L hac) (L hcb) := hL hac hcb
        _ = min (L' hac) (L' hcb) := by rw [e₁, e₂]
        _ = L' (hac.trans hcb) := (hL' hac hcb).symm

lemma EmbFrame.label_eq_of_spine (F : EmbFrame n m) (L : ∀ {a b : Fin (m + 1)}, a < b → Fin n)
    (hs : ∀ i : Fin m, L (Fin.castSucc_lt_succ (i := i)) = F i)
    (hL : ∀ {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c),
      L (hab.trans hbc) = min (L hab) (L hbc))
    (hc : ∀ {a b a' b' : Fin (m + 1)} (h : a < b) (ha : a = a') (hb : b = b'),
      L h = L (ha ▸ hb ▸ h))
    {a b : Fin (m + 1)} (h : a < b) : L h = F.label h :=
  eq_of_spine_of_trans L (fun h => F.label h) (fun i => (hs i).trans (F.label_spine i).symm) hL
    (fun hab hbc => F.label_trans hab hbc)
    (fun h ha hb => ⟨hc h ha hb, F.label_congr h ha hb⟩) h

/-! ### Embedded proframes -/

/-- An **`n`-embedded proframe** of `[m]`, as the list of its steps from the top: `keep P` is the
identity `[m] → [m]` followed by `P`, and `coll j P` is the degeneracy `σ_j : [m + 1] → [m]`,
collapsing the spine vector `j → j + 1`, followed by `P`. -/
inductive Proframe : ℕ → ℕ → Type
  | nil : Proframe 0 0
  | keep {n m : ℕ} (P : Proframe n m) : Proframe (n + 1) m
  | coll {n m : ℕ} (j : Fin (m + 1)) (P : Proframe n m) : Proframe (n + 1) (m + 1)

namespace Proframe

/-- The dimension of the simplex below the top step. -/
def dimBelow : {n m : ℕ} → Proframe (n + 1) m → ℕ
  | _, m, keep _ => m
  | _, _, coll (m := m) _ _ => m

/-- The proframe below the top step. -/
def tail : {n m : ℕ} → (P : Proframe (n + 1) m) → Proframe n P.dimBelow
  | _, _, keep P => P
  | _, _, coll _ P => P

/-- The top projection `p_n : [m] → [m_{n-1}]`. -/
def proj : {n m : ℕ} → (P : Proframe (n + 1) m) → Fin (m + 1) →o Fin (P.dimBelow + 1)
  | _, _, keep _ => OrderHom.id
  | _, _, coll j _ => ⟨j.predAbove, Fin.predAbove_right_monotone j⟩

@[simp] lemma proj_keep {n m : ℕ} (P : Proframe n m) (k : Fin (m + 1)) : (keep P).proj k = k := rfl

@[simp] lemma proj_coll {n m : ℕ} (j : Fin (m + 1)) (P : Proframe n m) (k : Fin (m + 2)) :
    (coll j P).proj k = j.predAbove k := rfl

lemma proj_coll_castSucc_self {n m : ℕ} (j : Fin (m + 1)) (P : Proframe n m) :
    (coll j P).proj j.castSucc = (coll j P).proj j.succ := by
  rw [proj_coll, proj_coll]
  apply Fin.ext
  rw [val_predAbove', val_predAbove', Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma proj_coll_succAbove_castSucc {n m : ℕ} (j : Fin (m + 1)) (P : Proframe n m) (k : Fin m) :
    (coll j P).proj (j.succAbove k).castSucc = k.castSucc := by
  rw [proj_coll]
  apply Fin.ext
  rw [val_predAbove', Fin.val_castSucc, Fin.val_castSucc, val_succAbove']
  split_ifs <;> omega

lemma proj_coll_succAbove_succ {n m : ℕ} (j : Fin (m + 1)) (P : Proframe n m) (k : Fin m) :
    (coll j P).proj (j.succAbove k).succ = k.succ := by
  rw [proj_coll]
  apply Fin.ext
  rw [val_predAbove', Fin.val_succ, Fin.val_succ, val_succAbove']
  split_ifs <;> omega

lemma proj_surjective : {n m : ℕ} → (P : Proframe (n + 1) m) → Function.Surjective P.proj
  | _, _, keep _ => Function.surjective_id
  | _, _, coll j _ => Fin.predAbove_surjective j

/-- The projection identifies at most the two ends of one spine vector: no three points have the
same image. -/
lemma not_proj_eq_and : {n m : ℕ} → (P : Proframe (n + 1) m) → {a b c : Fin (m + 1)} → a < b →
    b < c → ¬ (P.proj a = P.proj b ∧ P.proj b = P.proj c)
  | _, _, keep _, _, _, _, hab, _ => fun h => hab.ne h.1
  | _, _, coll j _, a, b, c, hab, hbc => fun ⟨h₁, h₂⟩ => by
      have h₁' := congrArg Fin.val h₁
      have h₂' := congrArg Fin.val h₂
      rw [proj_coll, proj_coll, val_predAbove', val_predAbove'] at h₁' h₂'
      have := Fin.lt_def.1 hab
      have := Fin.lt_def.1 hbc
      split_ifs at h₁' h₂' <;> omega

/-! ### The level of a vector -/

/-- The **level** of a vector `a → b` of `[m]`: the step of the tower at which it becomes
constant, counted from the bottom (`Fin.last` for the top step). -/
def level : {n m : ℕ} → Proframe n m → {a b : Fin (m + 1)} → a < b → Fin n
  | 0, _, nil, a, b, h =>
    (by have := a.2; have := b.2; have := Fin.lt_def.1 h; omega : False).elim
  | n + 1, _, P, a, b, h =>
    if he : P.proj a = P.proj b then Fin.last n
    else (P.tail.level (lt_of_le_of_ne (P.proj.monotone h.le) he)).castSucc

lemma level_congr {n m : ℕ} (P : Proframe n m) {a b a' b' : Fin (m + 1)} (h : a < b)
    (ha : a = a') (hb : b = b') : P.level h = P.level (ha ▸ hb ▸ h) := by
  subst ha hb
  rfl

lemma level_of_proj_eq {n m : ℕ} (P : Proframe (n + 1) m) {a b : Fin (m + 1)} (h : a < b)
    (he : P.proj a = P.proj b) : P.level h = Fin.last n := by
  simp only [level, dite_eq_left he]

lemma level_of_proj_ne {n m : ℕ} (P : Proframe (n + 1) m) {a b : Fin (m + 1)} (h : a < b)
    (he : P.proj a ≠ P.proj b) :
    P.level h = (P.tail.level (lt_of_le_of_ne (P.proj.monotone h.le) he)).castSucc := by
  simp only [level, dite_eq_right he]

lemma proj_eq_iff_level {n m : ℕ} (P : Proframe (n + 1) m) {a b : Fin (m + 1)} (h : a < b) :
    P.proj a = P.proj b ↔ P.level h = Fin.last n := by
  refine ⟨P.level_of_proj_eq h, fun e => ?_⟩
  by_contra he
  rw [P.level_of_proj_ne h he] at e
  exact Fin.castSucc_ne_last _ e

/-- **Levels compose by the minimum.** -/
lemma level_trans : {n m : ℕ} → (P : Proframe n m) → {a b c : Fin (m + 1)} → (hab : a < b) →
    (hbc : b < c) → P.level (hab.trans hbc) = min (P.level hab) (P.level hbc)
  | 0, _, nil, a, b, _, hab, _ =>
    (by have := a.2; have := b.2; have := Fin.lt_def.1 hab; omega : False).elim
  | n + 1, _, P, a, b, c, hab, hbc => by
    by_cases h₁ : P.proj a = P.proj b
    · have h₂ : P.proj b ≠ P.proj c := fun h₂ => P.not_proj_eq_and hab hbc ⟨h₁, h₂⟩
      have h₃ : P.proj a ≠ P.proj c := h₁ ▸ h₂
      rw [P.level_of_proj_eq hab h₁, P.level_of_proj_ne hbc h₂, P.level_of_proj_ne _ h₃,
        min_eq_right (Fin.le_last _)]
      congr 1
      exact P.tail.level_congr _ h₁ rfl
    by_cases h₂ : P.proj b = P.proj c
    · have h₃ : P.proj a ≠ P.proj c := h₂ ▸ h₁
      rw [P.level_of_proj_eq hbc h₂, P.level_of_proj_ne hab h₁, P.level_of_proj_ne _ h₃,
        min_eq_left (Fin.le_last _)]
      congr 1
      exact (P.tail.level_congr _ rfl h₂).symm
    have h₃ : P.proj a ≠ P.proj c := fun e => by
      have := P.proj.monotone hab.le
      have := P.proj.monotone hbc.le
      exact h₁ (le_antisymm ‹_› (e ▸ ‹P.proj b ≤ P.proj c›))
    rw [P.level_of_proj_ne hab h₁, P.level_of_proj_ne hbc h₂, P.level_of_proj_ne _ h₃,
      ← (Fin.strictMono_castSucc.monotone).map_min]
    congr 1
    exact level_trans P.tail _ _

/-! ### The gradient frame -/

lemma insertNth_injective {j : Fin (m + 1)} {g : Fin m → Fin n} (hg : Function.Injective g) :
    Function.Injective (Fin.insertNth j (Fin.last n) (fun k => (g k).castSucc)) := by
  intro x y e
  induction x using Fin.succAboveCases j with
  | x =>
    induction y using Fin.succAboveCases j with
    | x => rfl
    | p y =>
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
      exact absurd e.symm (Fin.castSucc_ne_last _)
  | p x =>
    induction y using Fin.succAboveCases j with
    | x =>
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at e
      exact absurd e (Fin.castSucc_ne_last _)
    | p y =>
      simp only [Fin.insertNth_apply_succAbove, Fin.castSucc_inj] at e
      rw [hg e]

/-- The **gradient frame** of a proframe: each spine vector is labelled by the step that
collapses it. -/
def grad : {n m : ℕ} → Proframe n m → EmbFrame n m
  | _, _, nil => ⟨Fin.elim0, fun a => a.elim0⟩
  | _, _, keep P => (grad P).trans Fin.castSuccEmb
  | n + 1, _, coll j P =>
    ⟨Fin.insertNth j (Fin.last n) (fun k => (grad P k).castSucc),
      insertNth_injective (grad P).injective⟩

@[simp] lemma grad_keep {n m : ℕ} (P : Proframe n m) (i : Fin m) :
    (keep P).grad i = (P.grad i).castSucc := rfl

@[simp] lemma grad_coll_same {n m : ℕ} (P : Proframe n m) (j : Fin (m + 1)) :
    (coll j P).grad j = Fin.last n := by
  simp [grad]

@[simp] lemma grad_coll_succAbove {n m : ℕ} (P : Proframe n m) (j : Fin (m + 1)) (k : Fin m) :
    (coll j P).grad (j.succAbove k) = (P.grad k).castSucc := by
  simp [grad]

/-- The level of a spine vector is its gradient label. -/
lemma level_spine : {n m : ℕ} → (P : Proframe n m) → (i : Fin m) →
    P.level (Fin.castSucc_lt_succ (i := i)) = P.grad i
  | _, _, nil, i => i.elim0
  | _, _, keep P, i => by
    rw [level_of_proj_ne _ _ (Fin.castSucc_lt_succ (i := i)).ne, grad_keep]
    exact congrArg Fin.castSucc (level_spine P i)
  | _, _, coll j P, i => by
    induction i using Fin.succAboveCases j with
    | x =>
      rw [grad_coll_same, level_of_proj_eq _ _ (proj_coll_castSucc_self j P)]
    | p k =>
      have h₁ := proj_coll_succAbove_castSucc j P k
      have h₂ := proj_coll_succAbove_succ j P k
      have hne : (coll j P).proj (j.succAbove k).castSucc ≠ (coll j P).proj (j.succAbove k).succ :=
        by rw [h₁, h₂]; exact (Fin.castSucc_lt_succ (i := k)).ne
      rw [level_of_proj_ne _ _ hne, grad_coll_succAbove]
      congr 1
      rw [level_congr _ _ h₁ h₂]
      exact level_spine P k

/-- **The level of a vector is its gradient label**: the least gradient label of its spine
components (DD's frame restriction to vectors). -/
theorem level_eq_label {n m : ℕ} (P : Proframe n m) {a b : Fin (m + 1)} (h : a < b) :
    P.level h = P.grad.label h :=
  P.grad.label_eq_of_spine (fun h => P.level h) (level_spine P) (fun hab hbc => level_trans P hab hbc)
    (fun h ha hb => level_congr P h ha hb) h

/-! ### The integral proframe -/

/-- Drop a frame avoiding the top label to the labels below it. -/
def dropLast (F : EmbFrame (n + 1) m) (h : ¬ ∃ j, F j = Fin.last n) : EmbFrame n m :=
  ⟨fun i => (F i).castPred fun e => h ⟨i, e⟩, fun i i' e => F.injective (by
    simpa using congrArg Fin.castSucc e)⟩

/-- Remove the spine vector `j` labelled by the top label. -/
def dropAt (F : EmbFrame (n + 1) (m + 1)) (j : Fin (m + 1)) (hj : F j = Fin.last n) :
    EmbFrame n m :=
  ⟨fun k => (F (j.succAbove k)).castPred fun e =>
      Fin.succAbove_ne j k (F.injective (e.trans hj.symm)),
    fun k k' e => (Fin.strictMono_succAbove j).injective (F.injective (by
      simpa using congrArg Fin.castSucc e))⟩

/-- The **integral proframe** of an embedded frame: collapse the spine vector with the top label,
if any, and integrate the rest. -/
def int : {n m : ℕ} → EmbFrame n m → Proframe n m
  | 0, 0, _ => nil
  | 0, _ + 1, F => (F 0).elim0
  | _ + 1, 0, F => keep (int (dropLast F fun ⟨i, _⟩ => i.elim0))
  | n + 1, _ + 1, F =>
    if h : ∃ j, F j = Fin.last n then coll h.choose (int (dropAt F h.choose h.choose_spec))
    else keep (int (dropLast F h))

/-- **The gradient of the integral is the frame.** -/
theorem grad_int : {n m : ℕ} → (F : EmbFrame n m) → (int F).grad = F
  | 0, 0, _ => Function.Embedding.ext fun i => i.elim0
  | 0, _ + 1, F => (F 0).elim0
  | _ + 1, 0, _ => Function.Embedding.ext fun i => i.elim0
  | n + 1, _ + 1, F => by
    by_cases h : ∃ j, F j = Fin.last n
    · rw [int, dite_eq_left h]
      refine Function.Embedding.ext fun i => ?_
      induction i using Fin.succAboveCases h.choose with
      | x => rw [grad_coll_same, h.choose_spec]
      | p k =>
        rw [grad_coll_succAbove, grad_int]
        exact Fin.ext rfl
    · rw [int, dite_eq_right h]
      refine Function.Embedding.ext fun i => ?_
      rw [grad_keep, grad_int]
      exact Fin.ext rfl

/-- **The integral of the gradient is the proframe.** -/
theorem int_grad : {n m : ℕ} → (P : Proframe n m) → int P.grad = P
  | _, _, nil => rfl
  | _, 0, keep P => by
    have e : dropLast (keep P).grad (fun ⟨i, _⟩ => i.elim0) = P.grad :=
      Function.Embedding.ext fun i => i.elim0
    rw [int, e, int_grad P]
  | n + 1, _ + 1, keep P => by
    have h : ¬ ∃ j, (keep P).grad j = Fin.last n := fun ⟨j, e⟩ =>
      Fin.castSucc_ne_last _ (by rw [← grad_keep]; exact e)
    have e : dropLast (keep P).grad h = P.grad :=
      Function.Embedding.ext fun i => Fin.ext rfl
    rw [int, dite_eq_right h, e, int_grad P]
  | n + 1, _ + 1, coll j P => by
    have h : ∃ j', (coll j P).grad j' = Fin.last n := ⟨j, grad_coll_same P j⟩
    rw [int, dite_eq_left h]
    have key : ∀ j' (hj' : (coll j P).grad j' = Fin.last n),
        coll j' (int (dropAt (coll j P).grad j' hj')) = coll j P := by
      intro j' hj'
      obtain rfl : j' = j := (coll j P).grad.injective (hj'.trans (grad_coll_same P j).symm)
      have e : dropAt (coll j' P).grad j' hj' = P.grad :=
        Function.Embedding.ext fun k => by simp [dropAt]
      rw [e, int_grad P]
    exact key _ h.choose_spec

/-- **Gradient and integral are inverse** (DD, correspondence of frames and proframes on
simplices). -/
def gradEquiv (n m : ℕ) : Proframe n m ≃ EmbFrame n m where
  toFun := grad
  invFun := int
  left_inv := int_grad
  right_inv := grad_int

/-! ### Proframed maps -/

/-- The vector condition of a proframed map: every vector that is not degenerated keeps its
level. -/
def PreservesLevels {n l m : ℕ} (P : Proframe n l) (Q : Proframe n m)
    (f : Fin (l + 1) →o Fin (m + 1)) : Prop :=
  ∀ ⦃a b⦄ (h : a < b), f a = f b ∨ ∃ h' : f a < f b, Q.level h' = P.level h

/-- A **ladder** over `f`: simplicial maps between the simplices of the two towers, commuting with
the projections, with `f` on top. -/
def IsLadder : {n l m : ℕ} → Proframe n l → Proframe n m → (Fin (l + 1) →o Fin (m + 1)) → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, P, Q, f => ∃ f' : Fin (P.dimBelow + 1) →o Fin (Q.dimBelow + 1),
      Q.proj.comp f = f'.comp P.proj ∧ IsLadder P.tail Q.tail f'

/-- A **proframed map** (DD, proframed maps of proframed simplices): a ladder preserving the
level of every vector of the top simplex that it does not degenerate. -/
def IsProframedMap {n l m : ℕ} (P : Proframe n l) (Q : Proframe n m)
    (f : Fin (l + 1) →o Fin (m + 1)) : Prop :=
  IsLadder P Q f ∧ PreservesLevels P Q f

/-- The lower maps of a ladder are determined by the top map. -/
lemma lower_unique {n l m : ℕ} (P : Proframe (n + 1) l) (Q : Proframe (n + 1) m)
    (f : Fin (l + 1) →o Fin (m + 1)) {f' f'' : Fin (P.dimBelow + 1) →o Fin (Q.dimBelow + 1)}
    (h' : Q.proj.comp f = f'.comp P.proj) (h'' : Q.proj.comp f = f''.comp P.proj) : f' = f'' := by
  ext x
  obtain ⟨a, rfl⟩ := P.proj_surjective x
  have := congrArg (fun g => g a) (h'.symm.trans h'')
  simp only [OrderHom.comp_coe, Function.comp_apply] at this
  rw [this]

/-- A level-preserving map descends through the top projections, to a level-preserving map of
the tails. -/
lemma exists_descend {n l m : ℕ} (P : Proframe (n + 1) l) (Q : Proframe (n + 1) m)
    (f : Fin (l + 1) →o Fin (m + 1)) (hf : PreservesLevels P Q f) :
    ∃ f' : Fin (P.dimBelow + 1) →o Fin (Q.dimBelow + 1),
      Q.proj.comp f = f'.comp P.proj ∧ PreservesLevels P.tail Q.tail f' := by
  have hwd : ∀ a b, P.proj a = P.proj b → Q.proj (f a) = Q.proj (f b) := by
    intro a b e
    rcases lt_trichotomy a b with h | rfl | h
    · rcases hf h with e' | ⟨h', e'⟩
      · rw [e']
      · exact (Q.proj_eq_iff_level h').2 (e'.trans ((P.proj_eq_iff_level h).1 e))
    · rfl
    · rcases hf h with e' | ⟨h', e'⟩
      · rw [e']
      · exact ((Q.proj_eq_iff_level h').2 (e'.trans ((P.proj_eq_iff_level h).1 e.symm))).symm
  let s := Function.surjInv P.proj_surjective
  have hs : ∀ x, P.proj (s x) = x := Function.surjInv_eq P.proj_surjective
  refine ⟨⟨fun x => Q.proj (f (s x)), fun x y hxy => ?_⟩, ?_, ?_⟩
  · rcases le_total (s x) (s y) with h | h
    · exact Q.proj.monotone (f.monotone h)
    · have := P.proj.monotone h
      rw [hs, hs] at this
      rw [le_antisymm hxy this]
  · refine OrderHom.ext _ _ (funext fun a => ?_)
    exact hwd _ _ (hs _).symm
  · intro x y hxy
    have hsxy : s x < s y := by
      by_contra h'
      have := P.proj.monotone (not_lt.1 h')
      rw [hs, hs] at this
      exact absurd this (not_le.2 hxy)
    have hne : P.proj (s x) ≠ P.proj (s y) := by rw [hs, hs]; exact hxy.ne
    rcases hf hsxy with e | ⟨h', e⟩
    · exact Or.inl (show Q.proj (f (s x)) = Q.proj (f (s y)) by rw [e])
    · have hne' : Q.proj (f (s x)) ≠ Q.proj (f (s y)) := fun e' => by
        have := (Q.proj_eq_iff_level h').1 e'
        rw [e, P.level_of_proj_ne hsxy hne] at this
        exact Fin.castSucc_ne_last _ this
      refine Or.inr ⟨show Q.proj (f (s x)) < Q.proj (f (s y)) from
        lt_of_le_of_ne (Q.proj.monotone h'.le) hne', ?_⟩
      rw [Q.level_of_proj_ne h' hne', P.level_of_proj_ne hsxy hne, Fin.castSucc_inj] at e
      rw [e]
      exact (P.tail.level_congr _ (hs x) (hs y))

/-- **The ladder of a level-preserving map exists.** -/
theorem isLadder_of_preservesLevels : {n l m : ℕ} → (P : Proframe n l) → (Q : Proframe n m) →
    (f : Fin (l + 1) →o Fin (m + 1)) → PreservesLevels P Q f → IsLadder P Q f
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, P, Q, f, hf => by
    obtain ⟨f', h₁, h₂⟩ := exists_descend P Q f hf
    exact ⟨f', h₁, isLadder_of_preservesLevels P.tail Q.tail f' h₂⟩

/-- **Proframed maps are the framed maps of the gradients** (DD, correspondence of frames and
proframes, on morphisms). -/
theorem isProframedMap_iff {n l m : ℕ} (P : Proframe n l) (Q : Proframe n m)
    (f : Fin (l + 1) →o Fin (m + 1)) : IsProframedMap P Q f ↔ IsFramedMap P.grad Q.grad f := by
  have : PreservesLevels P Q f ↔ IsFramedMap P.grad Q.grad f := by
    simp only [PreservesLevels, IsFramedMap, level_eq_label]
  rw [IsProframedMap, ← this]
  exact ⟨And.right, fun h => ⟨isLadder_of_preservesLevels P Q f h, h⟩⟩

/-- **Framed maps are the proframed maps of the integrals.** -/
theorem isFramedMap_iff {n l m : ℕ} (F : EmbFrame n l) (G : EmbFrame n m)
    (f : Fin (l + 1) →o Fin (m + 1)) : IsFramedMap F G f ↔ IsProframedMap (int F) (int G) f := by
  rw [isProframedMap_iff, grad_int, grad_int]

/-! ### Steps are the surjective simplicial maps -/

/-- A surjective simplicial self-map of `[m]` is the identity: the step `keep`. -/
theorem surjective_eq_id (g : Fin (m + 1) →o Fin (m + 1)) (hg : Function.Surjective g) :
    g = OrderHom.id :=
  OrderHom.ext _ _ (FCT.Truss.eq_id_of_monotone_surjective g g.monotone hg)

/-- A surjective simplicial map `[m + 1] → [m]` is the degeneracy of exactly one spine vector: the
projection of the step `coll j` (`proj_coll`). -/
theorem existsUnique_predAbove (g : Fin (m + 2) →o Fin (m + 1)) (hg : Function.Surjective g) :
    ∃! j : Fin (m + 1), ∀ k, g k = j.predAbove k := by
  obtain ⟨j, hj⟩ := FCT.Truss.exists_eq_predAbove g g.monotone hg
  refine ⟨j, hj, fun j' hj' => ?_⟩
  have e : j.predAbove j'.castSucc = j.predAbove j'.succ := by
    rw [← hj, ← hj, hj', hj']
    simp only [Fin.ext_iff, val_predAbove', Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  simp only [Fin.ext_iff, val_predAbove', Fin.val_castSucc, Fin.val_succ] at e
  ext
  split_ifs at e <;> omega

end Proframe

/-! ### The categories of framed and proframed simplices -/

open CategoryTheory

/-- An `n`-embedded framed simplex. -/
structure FramedSimplex (n : ℕ) where
  /-- The dimension `m` of the simplex `[m]`. -/
  dim : ℕ
  /-- The embedded frame. -/
  fr : EmbFrame n dim

/-- An `n`-embedded proframed simplex. -/
structure ProframedSimplex (n : ℕ) where
  /-- The dimension `m` of the top simplex `[m]`. -/
  dim : ℕ
  /-- The embedded proframe. -/
  pf : Proframe n dim

/-- **The category of `n`-embedded framed simplices** and framed maps. -/
instance (n : ℕ) : Category (FramedSimplex n) where
  Hom X Y := {f : Fin (X.dim + 1) →o Fin (Y.dim + 1) // IsFramedMap X.fr Y.fr f}
  id X := ⟨OrderHom.id, IsFramedMap.id _⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩

namespace Proframe

lemma IsProframedMap.id {n m : ℕ} (P : Proframe n m) : IsProframedMap P P OrderHom.id :=
  (isProframedMap_iff _ _ _).2 (IsFramedMap.id _)

lemma IsProframedMap.comp {n k l m : ℕ} {P : Proframe n l} {Q : Proframe n m} {R : Proframe n k}
    {f : Fin (l + 1) →o Fin (m + 1)} {g : Fin (m + 1) →o Fin (k + 1)} (hf : IsProframedMap P Q f)
    (hg : IsProframedMap Q R g) : IsProframedMap P R (g.comp f) :=
  (isProframedMap_iff _ _ _).2
    (((isProframedMap_iff _ _ _).1 hf).comp ((isProframedMap_iff _ _ _).1 hg))

end Proframe

/-- **The category of `n`-embedded proframed simplices** and proframed maps. -/
instance (n : ℕ) : Category (ProframedSimplex n) where
  Hom X Y := {f : Fin (X.dim + 1) →o Fin (Y.dim + 1) // Proframe.IsProframedMap X.pf Y.pf f}
  id X := ⟨OrderHom.id, Proframe.IsProframedMap.id _⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩

/-- **The gradient functor** from proframed to framed simplices. -/
def gradFunctor (n : ℕ) : ProframedSimplex n ⥤ FramedSimplex n where
  obj X := ⟨X.dim, X.pf.grad⟩
  map f := ⟨f.1, (Proframe.isProframedMap_iff _ _ _).1 f.2⟩

instance (n : ℕ) : (gradFunctor n).Full :=
  ⟨fun g => ⟨⟨g.1, (Proframe.isProframedMap_iff _ _ _).2 g.2⟩, rfl⟩⟩

instance (n : ℕ) : (gradFunctor n).Faithful :=
  ⟨fun {X Y} _ _ e => Subtype.ext
    (congrArg (fun g : (gradFunctor n).obj X ⟶ (gradFunctor n).obj Y => g.1) e)⟩

instance (n : ℕ) : (gradFunctor n).EssSurj :=
  ⟨fun Y => ⟨⟨Y.dim, Proframe.int Y.fr⟩, ⟨eqToIso (by
    change (⟨Y.dim, (Proframe.int Y.fr).grad⟩ : FramedSimplex n) = Y
    rw [Proframe.grad_int])⟩⟩⟩

instance (n : ℕ) : (gradFunctor n).IsEquivalence where

/-- **The correspondence of frames and proframes** (DD Cor 1.120): the gradient is an equivalence
of the categories of `n`-embedded proframed and framed simplices, with the integral as inverse on
objects. -/
def gradEquivalence (n : ℕ) : ProframedSimplex n ≌ FramedSimplex n :=
  (gradFunctor n).asEquivalence

/-! ### Checks -/

/-- The proframed `2`-simplex collapsing the spine vector `0 → 1` first: its gradient frame gives
`0 → 1` the top label and `1 → 2` the bottom one. -/
example : (Proframe.coll 0 (Proframe.coll 0 .nil) : Proframe 2 2).grad 0 = 1 ∧
    (Proframe.coll 0 (Proframe.coll 0 .nil) : Proframe 2 2).grad 1 = 0 := by
  decide

/-- The long vector `0 → 2` of that simplex becomes constant at the bottom step, with the least
label of its two spine vectors. -/
example : (Proframe.coll 0 (Proframe.coll 0 .nil) : Proframe 2 2).level
    (show (0 : Fin 3) < 2 by decide) = 0 := by
  rw [Proframe.level_eq_label]
  decide

end FCT.Geometry
