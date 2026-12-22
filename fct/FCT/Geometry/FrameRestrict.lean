module

public import FCT.Geometry.Proframe

/-!
# Restriction of frames and proframes to faces

Dorn–Douglas, *Framed combinatorial topology* (AMS numbering).  An `n`-embedded frame `F` of the
standard simplex `[m]` restricts along a face `f : [j] ↪ [m]` to the frame of `[j]` labelling each
spine vector of `[j]` by the label of its image vector (Constr 1.1.57; the label of a vector is the
least label of its spine components, Constr 1.1.55).  An `n`-embedded proframe of `[m]` restricts
along `f` by image factorization at each step of the tower (Notn 1.1.58): the composite of the face
with the top projection either stays injective, giving an identity step over the induced face, or
identifies exactly one spine vector of `[j]`, giving the degeneracy of that vector over the induced
face.

The main results:

* **`EmbFrame.label_restrict`**: the label of a vector of the face is the label of its image vector;
  restriction is functorial (`EmbFrame.restrict_refl`, `EmbFrame.restrict_trans`).
* **`Proframe.level_restrict`**: the level of a vector in the restricted tower is the level of its
  image vector.
* **`Proframe.grad_restrict`** and **`Proframe.int_restrict`** (DD Obs 3.2.20): gradients and
  integrals respect restriction; restriction of proframes is functorial
  (`Proframe.restrict_refl`, `Proframe.restrict_trans`).
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

open Finset

variable {n m j k : ℕ}

/-! ### Restriction of frames -/

/-- A face maps vectors to vectors. -/
lemma face_lt (f : Fin (j + 1) ↪o Fin (m + 1)) {a b : Fin (j + 1)} (h : a < b) : f a < f b :=
  f.lt_iff_lt.2 h

/-- The **restriction of a frame to a face** (Constr 1.1.57): each spine vector of the face gets the
label of its image vector. -/
def EmbFrame.restrict (F : EmbFrame n m) (f : Fin (j + 1) ↪o Fin (m + 1)) : EmbFrame n j :=
  ⟨fun i => F.label (face_lt f (Fin.castSucc_lt_succ (i := i))), by
    intro i i' e
    by_contra hne
    wlog hlt : i < i' generalizing i i'
    · exact this e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨k, hk, ek⟩ := (spineOf (f i.castSucc) (f i.succ)).exists_mem_eq_inf'
      (spineOf_nonempty (face_lt f (Fin.castSucc_lt_succ (i := i)))) F
    obtain ⟨k', hk', ek'⟩ := (spineOf (f i'.castSucc) (f i'.succ)).exists_mem_eq_inf'
      (spineOf_nonempty (face_lt f (Fin.castSucc_lt_succ (i := i')))) F
    have hkk : k = k' := F.injective (by
      simp only [EmbFrame.label] at e
      rw [← ek, ← ek', e])
    subst hkk
    have h₁ : f i.succ ≤ f i'.castSucc := f.monotone (Fin.succ_le_castSucc_iff.2 hlt)
    rw [mem_spineOf] at hk hk'
    have := Fin.le_def.1 h₁
    omega⟩

lemma EmbFrame.restrict_apply (F : EmbFrame n m) (f : Fin (j + 1) ↪o Fin (m + 1)) (i : Fin j) :
    F.restrict f i = F.label (face_lt f (Fin.castSucc_lt_succ (i := i))) := rfl

/-- **The label of a vector of a face is the label of its image vector.** -/
theorem EmbFrame.label_restrict (F : EmbFrame n m) (f : Fin (j + 1) ↪o Fin (m + 1))
    {a b : Fin (j + 1)} (h : a < b) : (F.restrict f).label h = F.label (face_lt f h) :=
  ((F.restrict f).label_eq_of_spine (fun h => F.label (face_lt f h)) (fun _ => rfl)
    (fun hab hbc => F.label_trans (face_lt f hab) (face_lt f hbc))
    (fun h ha hb => by subst ha hb; rfl) h).symm

lemma EmbFrame.ext_label {F G : EmbFrame n m}
    (h : ∀ ⦃a b : Fin (m + 1)⦄ (h : a < b), F.label h = G.label h) : F = G :=
  Function.Embedding.ext fun i => by
    rw [← F.label_spine, ← G.label_spine]
    exact h _

@[simp] lemma EmbFrame.restrict_refl (F : EmbFrame n m) :
    F.restrict (RelEmbedding.refl _) = F :=
  EmbFrame.ext_label fun _ _ h => F.label_restrict _ h

lemma EmbFrame.restrict_trans (F : EmbFrame n m) (f : Fin (j + 1) ↪o Fin (m + 1))
    (g : Fin (k + 1) ↪o Fin (j + 1)) : (F.restrict f).restrict g = F.restrict (g.trans f) :=
  EmbFrame.ext_label fun _ _ h => by
    rw [label_restrict, label_restrict, label_restrict]
    rfl

/-! ### Collapsing a vector by a degeneracy -/

lemma predAbove_eq_iff {c : Fin (m + 1)} {x y : Fin (m + 2)} (h : x < y) :
    c.predAbove x = c.predAbove y ↔ x = c.castSucc ∧ y = c.succ := by
  have := Fin.lt_def.1 h
  simp only [Fin.ext_iff, val_predAbove', Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma predAbove_lt_of_lt {c : Fin (m + 1)} {x y : Fin (m + 2)} (h : x < y)
    (h' : ¬ (x = c.castSucc ∧ y = c.succ)) : c.predAbove x < c.predAbove y :=
  lt_of_le_of_ne (Fin.predAbove_right_monotone c h.le) fun e => h' ((predAbove_eq_iff h).1 e)

/-- If a face `f` of `[m + 1]` contains both ends of the spine vector `c` they are the ends of a
spine vector of the face. -/
lemma exists_spine_of_eq {c : Fin (m + 1)} (f : Fin (j + 1) ↪o Fin (m + 2)) {a b : Fin (j + 1)}
    (h : a < b) (ha : f a = c.castSucc) (hb : f b = c.succ) :
    ∃ i : Fin j, f i.castSucc = c.castSucc ∧ f i.succ = c.succ := by
  have hab := Fin.lt_def.1 h
  have hbj := b.isLt
  refine ⟨⟨a.val, by omega⟩, ?_, ?_⟩
  · rw [← ha]; rfl
  · rw [← hb]
    congr 1
    by_contra hne
    have hlt : (⟨a.val, by omega⟩ : Fin j).succ < b :=
      lt_of_le_of_ne (Fin.le_def.2 (by simp only [Fin.val_succ]; omega)) hne
    have h₁ := face_lt f (show a < (⟨a.val, by omega⟩ : Fin j).succ from
      Fin.lt_def.2 (by simp only [Fin.val_succ]; omega))
    have h₂ := face_lt f hlt
    rw [ha] at h₁
    rw [hb] at h₂
    have := Fin.lt_def.1 h₁
    have := Fin.lt_def.1 h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

/-- The face induced by `f` along the degeneracy `σ_c` when `f` does not contain the spine vector
`c`. -/
def keepFace (c : Fin (m + 1)) (f : Fin (j + 1) ↪o Fin (m + 2))
    (h : ¬ ∃ i : Fin j, f i.castSucc = c.castSucc ∧ f i.succ = c.succ) :
    Fin (j + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (fun a => c.predAbove (f a)) fun _ _ hab =>
    predAbove_lt_of_lt (face_lt f hab) fun ⟨ha, hb⟩ => h (exists_spine_of_eq f hab ha hb)

@[simp] lemma keepFace_apply (c : Fin (m + 1)) (f : Fin (j + 1) ↪o Fin (m + 2)) (h) (a) :
    keepFace c f h a = c.predAbove (f a) := rfl

/-- The section `[j] → [j + 1]` of the degeneracy `σ_i` skipping the point `i + 1`. -/
lemma predAbove_succAbove_succ (i : Fin (j + 1)) (k : Fin (j + 1)) :
    i.predAbove (i.succ.succAbove k) = k := by
  apply Fin.ext
  rw [val_predAbove', val_succAbove']
  simp only [Fin.val_succ]
  split_ifs <;> omega

/-- The face induced by `f` along the degeneracy `σ_c` when `f` contains the spine vector `c` as its
spine vector `i`. -/
def collFace (c : Fin (m + 1)) (f : Fin (j + 2) ↪o Fin (m + 2)) (i : Fin (j + 1))
    (hi : f i.castSucc = c.castSucc ∧ f i.succ = c.succ) : Fin (j + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono (fun a => c.predAbove (f (i.succ.succAbove a))) fun a b hab => by
    refine predAbove_lt_of_lt (face_lt f ((Fin.strictMono_succAbove _) hab)) fun ⟨ha, hb⟩ => ?_
    rw [← hi.2] at hb
    exact Fin.succAbove_ne _ _ (f.injective hb)

@[simp] lemma collFace_apply (c : Fin (m + 1)) (f : Fin (j + 2) ↪o Fin (m + 2)) (i) (hi) (a) :
    collFace c f i hi a = c.predAbove (f (i.succ.succAbove a)) := rfl

/-- **Image factorization** along a degeneracy: `σ_c ∘ f = f' ∘ σ_i` when `f` contains the spine
vector `c` as its spine vector `i`. -/
lemma predAbove_comp_eq (c : Fin (m + 1)) (f : Fin (j + 2) ↪o Fin (m + 2)) (i : Fin (j + 1))
    (hi : f i.castSucc = c.castSucc ∧ f i.succ = c.succ) (a : Fin (j + 2)) :
    c.predAbove (f a) = collFace c f i hi (i.predAbove a) := by
  rw [collFace_apply]
  by_cases ha : a = i.succ
  · subst ha
    have e : i.succ.succAbove (i.predAbove i.succ) = i.castSucc := by
      apply Fin.ext
      rw [val_succAbove', val_predAbove']
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    rw [e, hi.1, hi.2]
    exact ((predAbove_eq_iff Fin.castSucc_lt_succ).2 ⟨rfl, rfl⟩).symm
  · congr 2
    apply Fin.ext
    have : a.val ≠ i.val + 1 := fun e => ha (Fin.ext (by simp [e]))
    rw [val_succAbove', val_predAbove' i a]
    simp only [Fin.val_succ]
    split_ifs <;> omega

/-! ### Restriction of proframes -/

namespace Proframe

/-- A face of `[0]` is `[0]`. -/
lemma eq_zero_of_face (f : Fin (j + 1) ↪o Fin 1) : j = 0 := by
  have := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at this
  omega

/-- The **restriction of a proframe to a face** (DD's restriction of proframes, Notn 1.1.58): image
factorization of the face along each step of the tower. -/
def restrict : {n m j : ℕ} → Proframe n m → (Fin (j + 1) ↪o Fin (m + 1)) → Proframe n j
  | _, _, _, nil, f => (eq_zero_of_face f).symm ▸ nil
  | _, _, _, keep P, f => keep (P.restrict f)
  | _, _, 0, coll c P, f =>
    keep (P.restrict (keepFace c f fun ⟨i, _⟩ => i.elim0))
  | _, _, _ + 1, coll c P, f =>
    if h : ∃ i, f (Fin.castSucc i) = c.castSucc ∧ f i.succ = c.succ then
      coll h.choose (P.restrict (collFace c f h.choose h.choose_spec))
    else keep (P.restrict (keepFace c f h))

lemma restrict_keep (P : Proframe n m) (f : Fin (j + 1) ↪o Fin (m + 1)) :
    (keep P).restrict f = keep (P.restrict f) := by
  cases j <;> rfl

lemma restrict_coll_keep (c : Fin (m + 1)) (P : Proframe n m) (f : Fin (j + 1) ↪o Fin (m + 2))
    (h : ¬ ∃ i : Fin j, f i.castSucc = c.castSucc ∧ f i.succ = c.succ) :
    (coll c P).restrict f = keep (P.restrict (keepFace c f h)) := by
  cases j with
  | zero => rfl
  | succ j => simp only [restrict, dite_eq_right h]

lemma restrict_coll_coll (c : Fin (m + 1)) (P : Proframe n m) (f : Fin (j + 2) ↪o Fin (m + 2))
    (i : Fin (j + 1)) (hi : f i.castSucc = c.castSucc ∧ f i.succ = c.succ) :
    (coll c P).restrict f = coll i (P.restrict (collFace c f i hi)) := by
  have h : ∃ i, f (Fin.castSucc i) = c.castSucc ∧ f i.succ = c.succ := ⟨i, hi⟩
  obtain rfl : h.choose = i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := f.monotone (Fin.succ_le_castSucc_iff.2 hlt)
      rw [h.choose_spec.2, hi.1] at this
      exact absurd this (not_le.2 Fin.castSucc_lt_succ)
    · have := f.monotone (Fin.succ_le_castSucc_iff.2 hlt)
      rw [hi.2, h.choose_spec.1] at this
      exact absurd this (not_le.2 Fin.castSucc_lt_succ)
  simp only [restrict, dite_eq_left h]

/-- **The level of a vector in the restricted tower is the level of its image vector.** -/
theorem level_restrict : {n m j : ℕ} → (P : Proframe n m) → (f : Fin (j + 1) ↪o Fin (m + 1)) →
    {a b : Fin (j + 1)} → (h : a < b) → (P.restrict f).level h = P.level (face_lt f h)
  | 0, _, _, nil, f, a, b, h => by
    obtain rfl := eq_zero_of_face f
    exact (by have := a.2; have := b.2; have := Fin.lt_def.1 h; omega : False).elim
  | _ + 1, _, _, keep P, f, a, b, h => by
    rw [restrict_keep, level_of_proj_ne _ h (by rw [proj_keep, proj_keep]; exact h.ne),
      level_of_proj_ne _ (face_lt f h) (by
        rw [proj_keep, proj_keep]; exact (face_lt f h).ne)]
    exact congrArg Fin.castSucc (level_restrict P f h)
  | _ + 1, _, j, coll c P, f, a, b, h => by
    by_cases hc : ∃ i : Fin j, f i.castSucc = c.castSucc ∧ f i.succ = c.succ
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by
        obtain ⟨i, _⟩ := hc; have := i.isLt; omega⟩
      obtain ⟨i, hi⟩ := hc
      rw [restrict_coll_coll c P f i hi]
      have key : ∀ x, (coll c P).proj (f x) = collFace c f i hi ((coll i (P.restrict
          (collFace c f i hi))).proj x) := fun x => predAbove_comp_eq c f i hi x
      by_cases he : (coll i (P.restrict (collFace c f i hi))).proj a =
          (coll i (P.restrict (collFace c f i hi))).proj b
      · have he' : (coll c P).proj (f a) = (coll c P).proj (f b) := by rw [key, key, he]
        rw [level_of_proj_eq _ h he, level_of_proj_eq _ _ he']
      · have he' : (coll c P).proj (f a) ≠ (coll c P).proj (f b) := by
          rw [key, key]; exact fun e => he ((collFace c f i hi).injective e)
        rw [level_of_proj_ne _ h he, level_of_proj_ne _ _ he']
        congr 1
        exact (level_restrict P (collFace c f i hi) _).trans
          (P.level_congr _ (key a) (key b)).symm
    · rw [restrict_coll_keep c P f hc]
      have he' : (coll c P).proj (f a) ≠ (coll c P).proj (f b) := fun e =>
        ((keepFace c f hc).lt_iff_lt.2 h).ne e
      rw [level_of_proj_ne _ h (by rw [proj_keep, proj_keep]; exact h.ne),
        level_of_proj_ne _ _ he']
      exact congrArg Fin.castSucc (level_restrict P (keepFace c f hc) h)

/-- **Gradients respect restriction** (DD Obs 3.2.20). -/
theorem grad_restrict (P : Proframe n m) (f : Fin (j + 1) ↪o Fin (m + 1)) :
    (P.restrict f).grad = P.grad.restrict f :=
  EmbFrame.ext_label fun _ _ h => by
    rw [← level_eq_label, level_restrict, level_eq_label, EmbFrame.label_restrict]

/-- **Integrals respect restriction** (DD Obs 3.2.20). -/
theorem int_restrict (F : EmbFrame n m) (f : Fin (j + 1) ↪o Fin (m + 1)) :
    int (F.restrict f) = (int F).restrict f := by
  rw [← grad_int F, int_grad, ← grad_restrict, int_grad]

@[simp] lemma restrict_refl (P : Proframe n m) : P.restrict (RelEmbedding.refl _) = P := by
  rw [← int_grad (P.restrict _), grad_restrict, EmbFrame.restrict_refl, int_grad]

lemma restrict_trans (P : Proframe n m) (f : Fin (j + 1) ↪o Fin (m + 1))
    (g : Fin (k + 1) ↪o Fin (j + 1)) : (P.restrict f).restrict g = P.restrict (g.trans f) := by
  rw [← int_grad ((P.restrict f).restrict g), grad_restrict, grad_restrict,
    EmbFrame.restrict_trans, ← grad_restrict, int_grad]

end Proframe

/-! ### Checks -/

/-- The face `{0, 2}` of the proframed `2`-simplex collapsing `0 → 1` first: the long vector keeps
the bottom label. -/
example : ((Proframe.coll 0 (Proframe.coll 0 .nil) : Proframe 2 2).restrict
    (OrderEmbedding.ofStrictMono (fun a : Fin 2 => (⟨2 * a.val, by omega⟩ : Fin 3)) (by decide))).grad 0 = 0 := by
  rw [Proframe.grad_restrict, EmbFrame.restrict_apply, ← Proframe.level_eq_label]
  decide

end FCT.Geometry
