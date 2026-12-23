module

public import FCT.Geometry.FramedComplex
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Framed edge contractions and combinatorially flat framings

Compare Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.3.  DD defines
flat framings (Def 1.168) by framed bounded realizations; this file sets up a combinatorial
condition of our own in their place.  An edge contraction of a simplicial complex contracts a `1`-simplex
satisfying the link condition, one whose link is the intersection of the links of its ends.  A framed
edge contraction contracts a final frame vector (a `1`-simplex of top label).  A framed
complex is **combinatorially flat** when either it is a point, or for its top frame label `k` it admits a sequence of
framed `k`-contractions onto a combinatorially flat complex of lower top frame label,
satisfying the lifting condition (every simplex of the contracted complex lifts through every vertex over
it) and spacer uniqueness (at most one positive and at most one negative spacer over every
simplex without final frame vectors).

* `Framing.IsBelow`, `Framing.HasTop`: bounds on frame labels and the top frame label.
  A final frame vector of a simplex is a spine vector (`Framing.succ_of_top`).
* `OrdComplex.LinkCond`: the link condition, in the form `lk u ∩ lk w ⊆ lk (u w)` (the other
  inclusion always holds).
* `IsContraction`, `IsFramedContraction`: an edge contraction of ordered complexes, a quotient map
  identifying exactly the two ends of a `1`-simplex satisfying the link condition, onto the complex of images of
  simplices; framed when the `1`-simplex is a final frame vector.
* **`exists_isFramedContraction`**: every final frame vector satisfying the link condition has a framed edge
  contraction; the ordering descends to the quotient.
* **`IsFramedContraction.existsUnique_framing`**: there is a unique framing of the
  quotient making the contraction a framed map.
* `IsKContraction`, `LiftExists`, `SpacerUnique`, **`IsCombFlat`** (in place of DD's flatness, Def 1.168), and
  the full subcategory `FlFrComplex n` of combinatorially flat framed complexes (compare DD Notn 1.169).
* Checks: a point, and the framed `1`-simplex, contracting onto a point.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u v

open Finset

/-! ### A section of a degeneracy -/

lemma succAbove_predAbove {j : ℕ} (i : Fin (j + 1)) (a : Fin (j + 2)) (ha : a ≠ i.succ) :
    i.succ.succAbove (i.predAbove a) = a := by
  apply Fin.ext
  have : a.val ≠ i.val + 1 := fun e => ha (Fin.ext (by simp [e]))
  rw [val_succAbove', val_predAbove' i a]
  simp only [Fin.val_succ]
  split_ifs <;> omega

lemma succAbove_predAbove_succ {j : ℕ} (i : Fin (j + 1)) :
    i.succ.succAbove (i.predAbove i.succ) = i.castSucc := by
  apply Fin.ext
  rw [val_succAbove', val_predAbove']
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-! ### Bounds on frame labels -/

namespace OrdComplex

variable {V : Type u} (K : OrdComplex V)

/-- A set of vertices **spans a simplex**. -/
def IsFace (σ : Set V) : Prop :=
  ∃ (m : ℕ) (x : Fin (m + 1) → V), K.IsSimplex x ∧ Set.range x = σ

lemma range_pair (u w : V) : Set.range ![u, w] = {u, w} := by
  ext v
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_insert_iff]

/-- A **`1`-simplex satisfying the link condition** `u → w` (the link of the `1`-simplex is the
intersection of the links of its ends): a set of vertices avoiding `u` and `w`, which spans a
simplex together with `u` and together with `w`, spans one together with both. -/
def LinkCond (u w : V) : Prop :=
  ∀ σ : Set V, u ∉ σ → w ∉ σ → K.IsFace (insert u σ) → K.IsFace (insert w σ) →
    K.IsFace (insert u (insert w σ))

end OrdComplex

namespace Framing

variable {V : Type u} {W : Type v} {K : OrdComplex V} {n : ℕ} (F : Framing K n)

/-- Every frame label is at most `k`. -/
def IsBelow (k : Fin n) : Prop := ∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]), F.lab h ≤ k

/-- The **top frame label** is `k`. -/
def HasTop (k : Fin n) : Prop := F.IsBelow k ∧ ∃ (a b : V) (h : K.IsSimplex ![a, b]), F.lab h = k

/-- **A final frame vector of a simplex is a spine vector.** -/
theorem succ_of_top {k : Fin n} (hk : F.IsBelow k) {m : ℕ} {x : Fin (m + 1) → V}
    (hx : K.IsSimplex x) {a b : Fin (m + 1)} (h : a < b)
    (e : F.lab (K.isSimplex_pair hx h) = k) : b.val = a.val + 1 := by
  have hall : ∀ i ∈ spineOf a b, F.fr x hx i = k := fun i _ => by
    refine le_antisymm ?_ ?_
    · rw [← EmbFrame.label_spine, label_eq_lab]; exact hk _
    · rw [← e, ← F.label_eq_lab hx h]; exact inf'_le _ ‹_›
  by_contra hne
  have hab := Fin.lt_def.1 h
  have hb := b.isLt
  have h₀ : (⟨a.val, by omega⟩ : Fin m) ∈ spineOf a b := mem_spineOf.2 ⟨le_rfl, by simp only; omega⟩
  have h₁ : (⟨a.val + 1, by omega⟩ : Fin m) ∈ spineOf a b :=
    mem_spineOf.2 ⟨by simp, by simp only; omega⟩
  have := congrArg Fin.val ((F.fr x hx).injective ((hall _ h₀).trans (hall _ h₁).symm))
  simp at this

/-- Across a top-label `1`-simplex `u → w` satisfying the link condition, the vectors from `u` and from `w` to a third
vertex have the same label. -/
theorem lab_eq_of_top {k : Fin n} (hk : F.IsBelow k) {u w : V} (he : K.IsSimplex ![u, w])
    (hl : F.lab he = k) (ha : K.LinkCond u w) {c : V} (h₁ : K.IsSimplex ![u, c])
    (h₂ : K.IsSimplex ![w, c]) : F.lab h₁ = F.lab h₂ := by
  have hcu : u ∉ ({c} : Set V) := fun e => K.ne_of_isSimplex_pair h₁ e
  have hcw : w ∉ ({c} : Set V) := fun e => K.ne_of_isSimplex_pair h₂ e
  obtain ⟨p, z, hz, hr⟩ := ha {c} hcu hcw ⟨1, _, h₁, OrdComplex.range_pair u c⟩ ⟨1, _, h₂, OrdComplex.range_pair w c⟩
  obtain ⟨iu, hu⟩ : u ∈ Set.range z := hr ▸ Set.mem_insert _ _
  obtain ⟨iw, hw⟩ : w ∈ Set.range z := hr ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  obtain ⟨ic, hc⟩ : c ∈ Set.range z :=
    hr ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have ne : ∀ {i j : Fin (p + 1)} {a b : V}, z i = a → z j = b → a ≠ b → i ≠ j :=
    fun hi hj hab e => hab (hi ▸ hj ▸ e ▸ rfl)
  have l₁ : iu < iw := K.lt_of_isSimplex_pair hz (hu ▸ hw ▸ he) (ne hu hw (K.ne_of_isSimplex_pair he))
  have l₂ : iw < ic := K.lt_of_isSimplex_pair hz (hw ▸ hc ▸ h₂) (ne hw hc (K.ne_of_isSimplex_pair h₂))
  have e := F.lab_trans hz l₁ l₂
  rw [F.lab_congr _ hu hc, F.lab_congr (K.isSimplex_pair hz l₁) hu hw,
    F.lab_congr (K.isSimplex_pair hz l₂) hw hc, hl] at e
  exact e.trans (min_eq_right (hk _))

/-- Across a top-label `1`-simplex `u → w` satisfying the link condition, the vectors to `u` and to `w` from a third
vertex have the same label. -/
theorem lab_eq_of_top' {k : Fin n} (hk : F.IsBelow k) {u w : V} (he : K.IsSimplex ![u, w])
    (hl : F.lab he = k) (ha : K.LinkCond u w) {c : V} (h₁ : K.IsSimplex ![c, u])
    (h₂ : K.IsSimplex ![c, w]) : F.lab h₁ = F.lab h₂ := by
  have hcu : u ∉ ({c} : Set V) := fun e => K.ne_of_isSimplex_pair h₁ e.symm
  have hcw : w ∉ ({c} : Set V) := fun e => K.ne_of_isSimplex_pair h₂ e.symm
  have r₁ : Set.range ![c, u] = insert u {c} := by rw [OrdComplex.range_pair]; exact Set.pair_comm _ _
  have r₂ : Set.range ![c, w] = insert w {c} := by rw [OrdComplex.range_pair]; exact Set.pair_comm _ _
  obtain ⟨p, z, hz, hr⟩ := ha {c} hcu hcw ⟨1, _, h₁, r₁⟩ ⟨1, _, h₂, r₂⟩
  obtain ⟨iu, hu⟩ : u ∈ Set.range z := hr ▸ Set.mem_insert _ _
  obtain ⟨iw, hw⟩ : w ∈ Set.range z := hr ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  obtain ⟨ic, hc⟩ : c ∈ Set.range z :=
    hr ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have ne : ∀ {i j : Fin (p + 1)} {a b : V}, z i = a → z j = b → a ≠ b → i ≠ j :=
    fun hi hj hab e => hab (hi ▸ hj ▸ e ▸ rfl)
  have l₁ : iu < iw := K.lt_of_isSimplex_pair hz (hu ▸ hw ▸ he) (ne hu hw (K.ne_of_isSimplex_pair he))
  have l₂ : ic < iu := K.lt_of_isSimplex_pair hz (hc ▸ hu ▸ h₁) (ne hc hu (K.ne_of_isSimplex_pair h₁))
  have e := F.lab_trans hz l₂ l₁
  rw [F.lab_congr _ hc hw, F.lab_congr (K.isSimplex_pair hz l₂) hc hu,
    F.lab_congr (K.isSimplex_pair hz l₁) hu hw, hl] at e
  exact (e.trans (min_eq_left (hk _))).symm

end Framing

/-! ### Edge contractions -/

variable {V : Type u} {W : Type v} {n : ℕ}

/-- An **edge contraction** of ordered complexes: the quotient map `q : K → L` contracting a `1`-simplex
satisfying the link condition `u → w`, identifying exactly its two ends, onto the complex whose simplices
are the injective images of simplices of `K`. -/
structure IsContraction (K : OrdComplex V) (L : OrdComplex W) (q : V → W) (u w : V) : Prop where
  edge : K.IsSimplex ![u, w]
  linkCond : K.LinkCond u w
  surjective : Function.Surjective q
  eq : q u = q w
  rel : ∀ ⦃a b : V⦄, q a = q b → a = b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
  isSimplex_iff : ∀ {l : ℕ} (y : Fin (l + 1) → W),
    L.IsSimplex y ↔ Function.Injective y ∧ ∃ x, K.IsSimplex x ∧ q ∘ x = y

/-- A **framed edge contraction**: an edge contraction of a final frame vector. -/
structure IsFramedContraction {K : OrdComplex V} (F : Framing K n) (k : Fin n) (L : OrdComplex W)
    (q : V → W) (u w : V) : Prop extends IsContraction K L q u w where
  below : F.IsBelow k
  top : F.lab edge = k

namespace IsFramedContraction

variable {K : OrdComplex V} {F : Framing K n} {k : Fin n} {L : OrdComplex W} {q : V → W}
  {u w : V} (hc : IsFramedContraction F k L q u w)
include hc

lemma eq_of_ne_w {a b : V} (ha : a ≠ w) (hb : b ≠ w) (e : q a = q b) : a = b := by
  rcases hc.rel e with h | h | h
  · exact h
  · exact absurd h.2 hb
  · exact absurd h.1 ha

/-- In a simplex containing both ends of the contracted vector they are adjacent, `u` first. -/
lemma adjacent {m : ℕ} {x : Fin (m + 1) → V} (hx : K.IsSimplex x) {i j : Fin (m + 1)}
    (hi : x i = u) (hj : x j = w) : i < j ∧ j.val = i.val + 1 := by
  have hij : i < j := K.lt_of_isSimplex_pair hx (hi ▸ hj ▸ hc.edge) fun e =>
    K.ne_of_isSimplex_pair hc.edge (hi ▸ hj ▸ e ▸ rfl)
  refine ⟨hij, F.succ_of_top hc.below hx hij ?_⟩
  rw [F.lab_congr _ hi hj]
  exact hc.top

/-- **Two `1`-simplices with the same distinct images have the same label.** -/
theorem lab_eq {a b a' b' : V} (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![a', b'])
    (ea : q a = q a') (eb : q b = q b') (hne : q a ≠ q b) : F.lab h = F.lab h' := by
  have T : ∀ {c : V} (h₁ : K.IsSimplex ![u, c]) (h₂ : K.IsSimplex ![w, c]), F.lab h₁ = F.lab h₂ :=
    fun h₁ h₂ => F.lab_eq_of_top hc.below hc.edge hc.top hc.linkCond h₁ h₂
  have T' : ∀ {c : V} (h₁ : K.IsSimplex ![c, u]) (h₂ : K.IsSimplex ![c, w]),
      F.lab h₁ = F.lab h₂ :=
    fun h₁ h₂ => F.lab_eq_of_top' hc.below hc.edge hc.top hc.linkCond h₁ h₂
  rcases hc.rel ea with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc.rel eb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact T' h h'
  · exact (T' h' h).symm
  · exact T h h'
  all_goals first
    | exact absurd rfl hne | exact absurd hc.eq hne | exact absurd hc.eq.symm hne
    | exact (T h' h).symm

/-- **The contraction is a simplicial map.** -/
theorem isMap : K.IsMap L q := by
  intro m x hx
  by_cases hs : ∃ i j, x i = u ∧ x j = w
  · obtain ⟨i, j, hi, hj⟩ := hs
    obtain ⟨hij, hji⟩ := hc.adjacent hx hi hj
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := j.isLt; omega⟩
    let i' : Fin (m + 1) := ⟨i.val, by have := j.isLt; omega⟩
    have hi' : i'.castSucc = i := rfl
    have hj' : i'.succ = j := Fin.ext (by simp [i', hji])
    let t : Fin (m + 1) ↪o Fin (m + 2) := Fin.succAboveOrderEmb i'.succ
    have ht : ∀ a, x (t a) ≠ w := fun a e => Fin.succAbove_ne i'.succ a
      (K.injective hx (e.trans (hj' ▸ hj).symm))
    refine ⟨m, q ∘ x ∘ t, ⟨i'.predAbove, Fin.predAbove_right_monotone _⟩, ?_,
      Fin.predAbove_surjective _, ?_⟩
    · refine (hc.isSimplex_iff _).2 ⟨fun a b e => ?_, x ∘ t, K.face hx t, rfl⟩
      exact t.injective (K.injective hx (hc.eq_of_ne_w (ht a) (ht b) e))
    · funext a
      simp only [Function.comp_apply, OrderHom.coe_mk, t, Fin.coe_succAboveOrderEmb]
      by_cases ha : a = i'.succ
      · subst ha
        rw [succAbove_predAbove_succ, hi', hi, hj', hj, hc.eq]
      · rw [succAbove_predAbove _ _ ha]
  · refine ⟨m, q ∘ x, OrderHom.id, (hc.isSimplex_iff _).2 ⟨fun a b e => ?_, x, hx, rfl⟩,
      Function.surjective_id, rfl⟩
    rcases hc.rel e with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact K.injective hx h
    · exact absurd ⟨a, b, h₁, h₂⟩ hs
    · exact absurd ⟨b, a, h₂, h₁⟩ hs

/-- A chosen lift of a simplex of the quotient. -/
def lift {l : ℕ} {y : Fin (l + 1) → W} (hy : L.IsSimplex y) : Fin (l + 1) → V :=
  ((hc.isSimplex_iff y).1 hy).2.choose

lemma isSimplex_lift {l : ℕ} {y : Fin (l + 1) → W} (hy : L.IsSimplex y) :
    K.IsSimplex (hc.lift hy) :=
  ((hc.isSimplex_iff y).1 hy).2.choose_spec.1

lemma comp_lift {l : ℕ} {y : Fin (l + 1) → W} (hy : L.IsSimplex y) : q ∘ hc.lift hy = y :=
  ((hc.isSimplex_iff y).1 hy).2.choose_spec.2

/-- **Any two lifts of a simplex of the quotient have the same frame.** -/
theorem fr_eq_of_lift {l : ℕ} {y : Fin (l + 1) → W} (hy : L.IsSimplex y) {x x' : Fin (l + 1) → V}
    (hx : K.IsSimplex x) (hx' : K.IsSimplex x') (e : q ∘ x = y) (e' : q ∘ x' = y) :
    F.fr x hx = F.fr x' hx' :=
  EmbFrame.ext_label fun a b h => by
    rw [F.label_eq_lab, F.label_eq_lab]
    have hyi := ((hc.isSimplex_iff y).1 hy).1
    refine hc.lab_eq _ _ (congrFun (e.trans e'.symm) a) (congrFun (e.trans e'.symm) b) ?_
    change (q ∘ x) a ≠ (q ∘ x) b
    rw [e]
    exact hyi.ne h.ne

/-- The **induced framing** of the quotient: the frame of a simplex is the frame of a lift. -/
def framing : Framing L n where
  fr y hy := F.fr (hc.lift hy) (hc.isSimplex_lift hy)
  restrict y hy f := by
    refine (hc.fr_eq_of_lift (L.face hy f) (hc.isSimplex_lift _) (K.face (hc.isSimplex_lift hy) f)
      (hc.comp_lift _) ?_).trans (F.restrict _ _ f)
    rw [← Function.comp_assoc, hc.comp_lift hy]

/-- The contraction is a framed map to the induced framing. -/
theorem isMap_framing : F.IsMap hc.framing q := by
  refine ⟨hc.isMap, fun m l x hx y hy s hs e => ?_⟩
  intro a b h
  rcases eq_or_ne (s a) (s b) with h' | h'
  · exact Or.inl h'
  refine Or.inr ⟨lt_of_le_of_ne (s.monotone h.le) h', ?_⟩
  change (F.fr _ _).label _ = _
  rw [F.label_eq_lab, F.label_eq_lab]
  have hyi := ((hc.isSimplex_iff y).1 hy).1
  have hl := hc.comp_lift hy
  refine hc.lab_eq _ _ ?_ ?_ ?_
  · change (q ∘ hc.lift hy) (s a) = (q ∘ x) a; rw [hl, e]; rfl
  · change (q ∘ hc.lift hy) (s b) = (q ∘ x) b; rw [hl, e]; rfl
  · change (q ∘ hc.lift hy) (s a) ≠ (q ∘ hc.lift hy) (s b)
    rw [hl]
    exact hyi.ne h'

/-- **Framed edge contractions are framed maps**: there is a unique framing of
the quotient for which the contraction is a framed map. -/
theorem existsUnique_framing : ∃! G : Framing L n, F.IsMap G q := by
  refine ⟨hc.framing, hc.isMap_framing, fun G hG => G.ext' fun y hy => ?_⟩
  have hl := hc.comp_lift hy
  have hf := hG.2 (hc.isSimplex_lift hy) hy OrderHom.id Function.surjective_id hl
  refine Function.Embedding.ext fun i => ?_
  rcases hf (Fin.castSucc_lt_succ (i := i)) with h | ⟨_, h⟩
  · exact absurd h (Fin.castSucc_lt_succ (i := i)).ne
  · rw [← EmbFrame.label_spine, ← EmbFrame.label_spine]
    exact h

end IsFramedContraction

/-! ### Existence of framed edge contractions -/

namespace OrdComplex

variable (K : OrdComplex V)

/-- The quotient map contracting `w` onto `u`. -/
def contract {u w : V} (huw : u ≠ w) (v : V) : {v : V // v ≠ w} :=
  haveI := Classical.propDecidable (v = w)
  if h : v = w then ⟨u, huw⟩ else ⟨v, h⟩

lemma contract_of_ne {u w : V} (huw : u ≠ w) {v : V} (h : v ≠ w) : contract huw v = ⟨v, h⟩ := by
  simp [contract, h]

lemma contract_w {u w : V} (huw : u ≠ w) : contract huw w = ⟨u, huw⟩ := by simp [contract]

lemma contract_rel {u w : V} (huw : u ≠ w) {a b : V} (e : contract huw a = contract huw b) :
    a = b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
  by_cases ha : a = w <;> by_cases hb : b = w
  · exact Or.inl (ha.trans hb.symm)
  · rw [ha, contract_w, contract_of_ne huw hb] at e
    exact Or.inr (Or.inr ⟨ha, (congrArg Subtype.val e).symm⟩)
  · rw [hb, contract_w, contract_of_ne huw ha] at e
    exact Or.inr (Or.inl ⟨congrArg Subtype.val e, hb⟩)
  · rw [contract_of_ne huw ha, contract_of_ne huw hb] at e
    exact Or.inl (congrArg Subtype.val e)

end OrdComplex

namespace Contract

variable {K : OrdComplex V} {u w : V} (huw : u ≠ w)

local notation "q" => OrdComplex.contract huw

lemma eq_of_ne {a b : V} (ha : a ≠ w) (hb : b ≠ w) (e : q a = q b) : a = b := by
  rcases OrdComplex.contract_rel huw e with h | h | h
  · exact h
  · exact absurd h.2 hb
  · exact absurd h.1 ha

lemma eq_u_w : q u = q w := by
  rw [OrdComplex.contract_w, OrdComplex.contract_of_ne huw huw]

/-- A simplex with injective image does not contain both `u` and `w`. -/
lemma not_both {m : ℕ} {x : Fin (m + 1) → V} (hinj : Function.Injective (q ∘ x))
    (hu : u ∈ Set.range x) : w ∉ Set.range x := by
  rintro ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hu
  have : i = j := hinj (by simp only [Function.comp_apply, hi, hj, eq_u_w huw])
  subst this
  exact huw (hi.symm.trans hj)

lemma range_subset_of_not_cross {m : ℕ} {x x' : Fin (m + 1) → V}
    (hr : Set.range (q ∘ x) ⊆ Set.range (q ∘ x')) (h₁ : ¬ (u ∈ Set.range x ∧ w ∈ Set.range x'))
    (h₂ : ¬ (w ∈ Set.range x ∧ u ∈ Set.range x')) : Set.range x ⊆ Set.range x' := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hr ⟨i, rfl⟩
  rcases OrdComplex.contract_rel huw hj with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨j, h⟩
  · exact absurd ⟨⟨i, h'⟩, ⟨j, h⟩⟩ h₂
  · exact absurd ⟨⟨i, h'⟩, ⟨j, h⟩⟩ h₁

variable (F : Framing K n) {k : Fin n} (hk : F.IsBelow k) (he : K.IsSimplex ![u, w])
  (hl : F.lab he = k) (ha : K.LinkCond u w)
include hk hl ha

/-- Two lifts of simplices with the same image, one through `u` and the other through `w`, have
the same image as ordered simplices: both are faces of a simplex in which `u` and `w` are
adjacent. -/
lemma eq_of_cross {m : ℕ} {x x' : Fin (m + 1) → V} (hx : K.IsSimplex x) (hx' : K.IsSimplex x')
    (hinj : Function.Injective (q ∘ x)) (hinj' : Function.Injective (q ∘ x'))
    (hr : Set.range (q ∘ x) = Set.range (q ∘ x')) (hu : u ∈ Set.range x)
    (hw : w ∈ Set.range x') : q ∘ x = q ∘ x' := by
  have hwx := not_both huw hinj hu
  have hux' : u ∉ Set.range x' := fun h => not_both huw hinj' h hw
  let σ := Set.range x \ {u}
  have h₁ : insert u σ = Set.range x := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hu]
  have h₂ : insert w σ = Set.range x' := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, σ]
    constructor
    · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
      · exact hw
      · have hm : q (x i) ∈ Set.range (q ∘ x') := by rw [← hr]; exact ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hm
        rcases OrdComplex.contract_rel huw hj with h | ⟨h, _⟩ | ⟨_, h⟩
        · exact ⟨j, h⟩
        · exact absurd ⟨j, h⟩ hux'
        · exact absurd h hne
    · rintro ⟨j, rfl⟩
      by_cases hv : x' j = w
      · exact Or.inl hv
      refine Or.inr ⟨?_, fun e => hux' ⟨j, e⟩⟩
      have hm : q (x' j) ∈ Set.range (q ∘ x) := by rw [hr]; exact ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hm
      exact ⟨i, eq_of_ne huw (fun e => hwx ⟨i, e⟩) hv hi⟩
  have huσ : u ∉ σ := fun h => h.2 rfl
  have hwσ : w ∉ σ := fun h => hwx h.1
  obtain ⟨M, z, hz, hrz⟩ := ha σ huσ hwσ ⟨m, x, hx, h₁.symm⟩ ⟨m, x', hx', h₂.symm⟩
  obtain ⟨f, rfl⟩ := K.exists_face_of_range_subset hx hz (by
    rw [hrz, ← h₁]; exact Set.insert_subset_insert (Set.subset_insert _ _))
  obtain ⟨f', rfl⟩ := K.exists_face_of_range_subset hx' hz (by
    rw [hrz, ← h₂]; exact Set.insert_subset_iff.2 ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
      fun _ hv => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hv)⟩)
  obtain ⟨p, hp⟩ : u ∈ Set.range z := hrz ▸ Set.mem_insert _ _
  obtain ⟨p', hp'⟩ : w ∈ Set.range z := hrz ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hpp : p < p' := K.lt_of_isSimplex_pair hz (hp ▸ hp' ▸ he) fun e =>
    huw (hp.symm.trans (e ▸ hp'))
  have hsucc : p'.val = p.val + 1 := F.succ_of_top hk hz hpp (by rw [F.lab_congr _ hp hp']; exact hl)
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by have := p'.isLt; omega⟩
  let p₀ : Fin (M + 1) := ⟨p.val, by have := p'.isLt; omega⟩
  have hp₀ : p₀.castSucc = p := rfl
  have hp₀' : p₀.succ = p' := Fin.ext (by simp [p₀, hsucc])
  let t : Fin (M + 1) → {v : V // v ≠ w} := q ∘ z ∘ p₀.succ.succAbove
  have hzt : ∀ a, z (p₀.succ.succAbove a) ≠ w := fun a e => Fin.succAbove_ne p₀.succ a
    (K.injective hz (e.trans (hp₀' ▸ hp').symm))
  have ht : Function.Injective t := fun a b e =>
    Fin.succAbove_right_injective (K.injective hz (eq_of_ne huw (hzt a) (hzt b) e))
  have hfac : ∀ a, q (z a) = t (p₀.predAbove a) := fun a => by
    simp only [t, Function.comp_apply]
    by_cases h : a = p₀.succ
    · subst h
      rw [succAbove_predAbove_succ, hp₀, hp, hp₀', hp', eq_u_w huw]
    · rw [succAbove_predAbove _ _ h]
  have hf : ∀ a, f a ≠ p₀.succ := fun a e => hwx ⟨a, by
    simp only [Function.comp_apply, e, hp₀', hp']⟩
  have hf' : ∀ a, f' a ≠ p₀.castSucc := fun a e => hux' ⟨a, by
    simp only [Function.comp_apply, e, hp₀, hp]⟩
  have hg : StrictMono fun a => p₀.predAbove (f a) := fun a b hab =>
    predAbove_lt_of_lt (face_lt f hab) fun h => hf b h.2
  have hg' : StrictMono fun a => p₀.predAbove (f' a) := fun a b hab =>
    predAbove_lt_of_lt (face_lt f' hab) fun h => hf' a h.1
  have e₁ : q ∘ (z ∘ f) = t ∘ fun a => p₀.predAbove (f a) := funext fun a => hfac (f a)
  have e₂ : q ∘ (z ∘ f') = t ∘ fun a => p₀.predAbove (f' a) := funext fun a => hfac (f' a)
  rw [e₁, e₂] at hr ⊢
  rw [Set.range_comp, Set.range_comp] at hr
  rw [(hg.range_inj_of_wellFoundedLT hg').1 (Set.image_injective.2 ht hr)]

end Contract

/-- **Every final frame vector satisfying the link condition has a framed edge contraction**: the ordering of the
complex descends to the quotient. -/
theorem exists_isFramedContraction {K : OrdComplex V} (F : Framing K n) {k : Fin n} (hk : F.IsBelow k)
    {u w : V} (he : K.IsSimplex ![u, w]) (hl : F.lab he = k) (ha : K.LinkCond u w) :
    ∃ (L : OrdComplex {v : V // v ≠ w}) (q : V → {v : V // v ≠ w}),
      IsFramedContraction F k L q u w := by
  have huw := K.ne_of_isSimplex_pair he
  let q := OrdComplex.contract huw
  refine ⟨{
    IsSimplex := fun y => Function.Injective y ∧ ∃ x, K.IsSimplex x ∧ q ∘ x = y
    injective := fun h => h.1
    face := fun {m j y} hy f => ⟨hy.1.comp f.injective, by
      obtain ⟨x, hx, rfl⟩ := hy.2
      exact ⟨x ∘ f, K.face hx f, rfl⟩⟩
    vertex := fun v => ⟨fun a b _ => by rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b],
      fun _ => v.1, K.vertex v.1, funext fun _ => OrdComplex.contract_of_ne huw v.2⟩
    ordered := by
      rintro m _ _ ⟨hy, x, hx, rfl⟩ ⟨hy', x', hx', rfl⟩ hr
      by_cases h₁ : u ∈ Set.range x ∧ w ∈ Set.range x'
      · exact Contract.eq_of_cross huw F hk he hl ha hx hx' hy hy' hr h₁.1 h₁.2
      by_cases h₂ : w ∈ Set.range x ∧ u ∈ Set.range x'
      · exact (Contract.eq_of_cross huw F hk he hl ha hx' hx hy' hy hr.symm h₂.2 h₂.1).symm
      rw [K.ordered hx hx' (Set.Subset.antisymm
        (Contract.range_subset_of_not_cross huw hr.subset h₁ h₂)
        (Contract.range_subset_of_not_cross huw hr.symm.subset (fun h => h₂ ⟨h.2, h.1⟩)
          (fun h => h₁ ⟨h.2, h.1⟩)))] }, q,
    { edge := he
      linkCond := ha
      surjective := fun v => ⟨v.1, OrdComplex.contract_of_ne huw v.2⟩
      eq := Contract.eq_u_w huw
      rel := fun _ _ e => OrdComplex.contract_rel huw e
      isSimplex_iff := fun _ => Iff.rfl
      below := hk
      top := hl }⟩

/-! ### Framed combinatorial flatness -/

/-- A **framed `k`-contraction**: a finite sequence of framed `k`-contractions, each target
carrying the induced framing. -/
inductive IsKContraction {n : ℕ} (k : Fin n) : {V W : Type u} → {K : OrdComplex V} →
    Framing K n → {L : OrdComplex W} → Framing L n → (V → W) → Prop
  | refl {V : Type u} {K : OrdComplex V} (F : Framing K n) : IsKContraction k F F id
  | cons {V U W : Type u} {K : OrdComplex V} {M : OrdComplex U} {L : OrdComplex W}
      {F : Framing K n} {H : Framing M n} {G : Framing L n} {q : V → U} {r : U → W} {u w : V} :
      IsFramedContraction F k M q u w → F.IsMap H q → IsKContraction k H G r →
      IsKContraction k F G (r ∘ q)

/-- A framed `k`-contraction is a framed map. -/
theorem IsKContraction.isMap {n : ℕ} {k : Fin n} {V W : Type u} {K : OrdComplex V} {F : Framing K n}
    {L : OrdComplex W} {G : Framing L n} {q : V → W} (h : IsKContraction k F G q) : F.IsMap G q := by
  induction h with
  | refl F => exact F.isMap_id
  | cons _ hH _ ih => exact hH.comp _ ih

/-- **The lifting condition**: every simplex of the contracted complex has a lift, a lifting section, through
every vertex over it. -/
def LiftExists {K : OrdComplex V} {L : OrdComplex W} (q : V → W) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → W⦄, L.IsSimplex y → ∀ a : V, q a ∈ Set.range y →
    ∃ x : Fin (m + 1) → V, K.IsSimplex x ∧ q ∘ x = y ∧ a ∈ Set.range x

/-- A **positive spacer** of `y`: a simplex extending `y` by one vertex, joined to a vertex of
`y` by a frame `k`-vector out of `y`. -/
def IsPosSpacer {K : OrdComplex V} (F : Framing K n) (k : Fin n) {m : ℕ} (y : Fin (m + 1) → V)
    (z : Fin (m + 2) → V) : Prop :=
  ∃ hz : K.IsSimplex z, Set.range y ⊆ Set.range z ∧ ∃ (i j : Fin (m + 2)) (h : i < j),
    z i ∈ Set.range y ∧ z j ∉ Set.range y ∧ (F.fr z hz).label h = k

/-- A **negative spacer** of `y`: a simplex extending `y` by one vertex, joined to a vertex of
`y` by a frame `k`-vector into `y`. -/
def IsNegSpacer {K : OrdComplex V} (F : Framing K n) (k : Fin n) {m : ℕ} (y : Fin (m + 1) → V)
    (z : Fin (m + 2) → V) : Prop :=
  ∃ hz : K.IsSimplex z, Set.range y ⊆ Set.range z ∧ ∃ (i j : Fin (m + 2)) (h : i < j),
    z i ∉ Set.range y ∧ z j ∈ Set.range y ∧ (F.fr z hz).label h = k

/-- **Spacer uniqueness**: a simplex without frame `k`-vectors has at most one positive and at most
one negative spacer. -/
def SpacerUnique {K : OrdComplex V} (F : Framing K n) (k : Fin n) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → V⦄ (hy : K.IsSimplex y),
    (∀ ⦃a b : Fin (m + 1)⦄ (h : a < b), (F.fr y hy).label h ≠ k) →
    (∀ z z', IsPosSpacer F k y z → IsPosSpacer F k y z' → z = z') ∧
    (∀ z z', IsNegSpacer F k y z → IsNegSpacer F k y z' → z = z')

/-- **Combinatorially flat complexes** (our combinatorial counterpart of DD's flat framings,
Def 1.168): a point, or, for the top frame label
`k`, a framed `k`-contraction onto a combinatorially flat complex all of whose labels are below `k`,
with the lifting condition and spacer uniqueness. -/
inductive IsCombFlat {n : ℕ} : {V : Type u} → {K : OrdComplex V} → Framing K n → Prop
  | point {V : Type u} {K : OrdComplex V} (F : Framing K n) (h : Subsingleton V)
      (h' : Nonempty V) : IsCombFlat F
  | step {V W : Type u} {K : OrdComplex V} {L : OrdComplex W} (F : Framing K n)
      (G : Framing L n) (q : V → W) (k : Fin n) : F.HasTop k → IsKContraction k F G q →
      (∀ ⦃a b : W⦄ (h : L.IsSimplex ![a, b]), G.lab h < k) → IsCombFlat G →
      LiftExists (K := K) (L := L) q → SpacerUnique F k → IsCombFlat F

open CategoryTheory

/-- **The category of combinatorially flat `n`-framed simplicial complexes** (compare DD Notn 1.169), a full
subcategory of framed simplicial complexes. -/
abbrev FlFrComplex (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : FrComplex.{u} n => IsCombFlat X.F

/-! ### Checks -/

/-- A point is combinatorially flat. -/
example (n : ℕ) (F : Framing (OrdComplex.nerve PUnit.{u + 1}) n) : IsCombFlat F :=
  .point F inferInstance inferInstance

namespace Tests

/-- The `1`-framing of the nerve of `Fin 2`, the `1`-simplex with one frame `1`-vector. -/
def intervalFraming : Framing (OrdComplex.nerve (Fin 2)) 1 where
  fr {m} x hx := ⟨fun _ => 0, fun i j _ => by
    have := Fintype.card_le_of_injective x hx.injective
    simp only [Fintype.card_fin] at this
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
  restrict _ _ _ := Function.Embedding.ext fun i => Subsingleton.elim _ _

end Tests

/-- **The framed `1`-simplex is combinatorially flat**: one framed edge contraction onto a point. -/
example : IsCombFlat Tests.intervalFraming := by
  let F := Tests.intervalFraming
  have he : (OrdComplex.nerve (Fin 2)).IsSimplex ![0, 1] := fun a b h => by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | decide
  have hk : F.IsBelow 0 := fun _ _ _ => le_of_eq (Subsingleton.elim _ _)
  have ha : (OrdComplex.nerve (Fin 2)).LinkCond 0 1 := by
    intro σ h₀ h₁ _ _
    have : σ = ∅ := Set.eq_empty_of_forall_notMem fun v hv => by
      fin_cases v
      · exact h₀ hv
      · exact h₁ hv
    subst this
    exact ⟨1, _, he, by rw [OrdComplex.range_pair]; simp⟩
  obtain ⟨L, q, hc⟩ := exists_isFramedContraction F hk he (Subsingleton.elim _ _) ha
  have hsub : Subsingleton {v : Fin 2 // v ≠ 1} := ⟨fun a b => Subtype.ext (by
    have := a.2; have := b.2; omega)⟩
  refine .step F hc.framing (id ∘ q) 0 ⟨hk, 0, 1, he, Subsingleton.elim _ _⟩
    (.cons (r := id) hc hc.isMap_framing (.refl _)) (fun a b h => absurd (Subsingleton.elim a b)
      (L.ne_of_isSimplex_pair h)) (.point _ hsub ⟨⟨0, by decide⟩⟩) ?_ ?_
  · intro m y hy a _
    obtain ⟨hyi, -⟩ := (hc.isSimplex_iff y).1 hy
    obtain rfl : m = 0 := by
      have := Fintype.card_le_of_injective y hyi
      simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique] at this
      have : Fintype.card {v : Fin 2 // v ≠ 1} ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
      omega
    refine ⟨fun _ => a, (OrdComplex.nerve _).vertex a, funext fun i => ?_, ⟨0, rfl⟩⟩
    exact Subsingleton.elim _ _
  · intro m y hy _
    have uniq : ∀ z z' : Fin (m + 2) → Fin 2, StrictMono z → StrictMono z' → z = z' :=
      fun z z' hz hz' => by
        have h₁ := Fintype.card_le_of_injective z hz.injective
        simp only [Fintype.card_fin] at h₁
        obtain rfl : m = 0 := by omega
        have s₁ := (Finite.injective_iff_surjective.1 hz.injective).range_eq
        have s₂ := (Finite.injective_iff_surjective.1 hz'.injective).range_eq
        exact (hz.range_inj_of_wellFoundedLT hz').1 (s₁.trans s₂.symm)
    exact ⟨fun z z' h h' => uniq z z' h.1 h'.1, fun z z' h h' => uniq z z' h.1 h'.1⟩

end FCT.Geometry
