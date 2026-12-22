module

public import FCT.Geometry.ThinShellable

/-!
# Shelling lists of chains

A shelling of the order complex of a subset `S` of a poset `P`, written as a list of finite chains
of `P` contained in `S` (`IsFacetList`), so that facets of different shapes can be concatenated
before being enumerated.  Each facet has `c` vertices; every chain in `S` lies in a listed facet
(coverage); and every listed facet meets the earlier ones in a union of its own ridges
(`IsShellingList`, read off the prefix before each facet).  The empty complex is the list `[∅]`
with `c = 0`.

* `ShellsAfter c l σ`: every facet of `l` meets `σ` inside a ridge of `σ` cut out by a facet of
  `l`.
* `IsShellingList c L`, with `isShellingList_append` and `isShellingList_flatMap` for
  concatenation.
* **`IsFacetList.isShelling`**, **`IsFacetList.isPure`**: a facet list with `d + 1` vertices is
  a shelling of the order complex of the subtype `S` in dimension `d`, which is pure.
* `IsFacetList.map_orderIso`: transport along an order isomorphism.
* `IsFacetList.cone`: the cone on a facet list of `Ioi x₀` is a facet list of `Ici x₀`.

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.ThinShellable`, which
defines `IsShelling`): this file is written to move to Tau Ceti.
-/

@[expose] public section

noncomputable section

open Finset

namespace FCT.Geometry

open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open AbstractSimplicialComplex (mem_toPreAbstractSimplicialComplex)
open PreAbstractSimplicialComplex (IsPure)

variable {P : Type*} [DecidableEq P]

/-- `σ` meets each facet of `l` inside a ridge of `σ` (a face with `c - 1` of its `c` vertices)
that some facet of `l` cuts out. -/
def ShellsAfter (c : ℕ) (l : List (Finset P)) (σ : Finset P) : Prop :=
  ∀ τ ∈ l, ∃ ρ ∈ l, τ ∩ σ ⊆ ρ ∩ σ ∧ (ρ ∩ σ).card + 1 = c

/-- A **shelling list** with facets of `c` vertices: each facet meets the union of the earlier
ones in a union of its own ridges. -/
def IsShellingList (c : ℕ) (L : List (Finset P)) : Prop :=
  ∀ i (h : i < L.length), ShellsAfter c (L.take i) L[i]

lemma isShellingList_nil (c : ℕ) : IsShellingList c ([] : List (Finset P)) :=
  fun _ h => absurd h (by simp)

lemma isShellingList_singleton (c : ℕ) (σ : Finset P) : IsShellingList c [σ] := by
  intro i h τ hτ
  obtain rfl : i = 0 := by simpa using h
  simp at hτ

/-- A concatenation is a shelling list when the first part is, and each facet of the second part
shells after the first part and the earlier facets of the second. -/
lemma isShellingList_append {c : ℕ} {L₁ L₂ : List (Finset P)} (h₁ : IsShellingList c L₁)
    (h₂ : ∀ i (h : i < L₂.length), ShellsAfter c (L₁ ++ L₂.take i) L₂[i]) :
    IsShellingList c (L₁ ++ L₂) := by
  intro i hi
  by_cases hi₁ : i < L₁.length
  · rw [List.take_append_of_le_length hi₁.le, List.getElem_append_left hi₁]
    exact h₁ i hi₁
  · push Not at hi₁
    have hi₂ : i - L₁.length < L₂.length := by
      rw [List.length_append] at hi; omega
    rw [List.getElem_append_right hi₁, List.take_append, List.take_of_length_le hi₁]
    exact h₂ _ hi₂

/-- A facet shells after `l₁ ++ l₂` when it shells after `l₂` and each facet of `l₁` meets it
inside a ridge cut out by `l₁ ++ l₂`. -/
lemma shellsAfter_append {c : ℕ} {l₁ l₂ : List (Finset P)} {σ : Finset P}
    (h₁ : ∀ τ ∈ l₁, ∃ ρ ∈ l₁ ++ l₂, τ ∩ σ ⊆ ρ ∩ σ ∧ (ρ ∩ σ).card + 1 = c)
    (h₂ : ShellsAfter c l₂ σ) : ShellsAfter c (l₁ ++ l₂) σ := by
  intro τ hτ
  rcases List.mem_append.1 hτ with h | h
  · exact h₁ τ h
  · obtain ⟨ρ, hρ, h1, h2⟩ := h₂ τ h
    exact ⟨ρ, List.mem_append_right _ hρ, h1, h2⟩

/-- A flattened family of lists, after a prefix `L₀`, shells when each block shells after `L₀`,
the earlier blocks and its own earlier facets. -/
lemma shellsAfter_flatMap {c : ℕ} {α : Type*} (f : α → List (Finset P)) :
    ∀ (l : List α) (L₀ : List (Finset P)),
      (∀ a (ha : a < l.length) s (hs : s < (f l[a]).length),
        ShellsAfter c (L₀ ++ (l.take a).flatMap f ++ (f l[a]).take s) (f l[a])[s]) →
      ∀ i (h : i < (l.flatMap f).length), ShellsAfter c (L₀ ++ (l.flatMap f).take i)
        (l.flatMap f)[i]
  | [], _, _ => fun _ h => absurd h (by simp)
  | x :: l, L₀, H => by
    intro i hi
    simp only [List.flatMap_cons] at hi ⊢
    by_cases hx : i < (f x).length
    · rw [List.take_append_of_le_length hx.le, List.getElem_append_left hx]
      have := H 0 (by simp) i (by simpa using hx)
      simpa using this
    · push Not at hx
      have hi' : i - (f x).length < (l.flatMap f).length := by
        rw [List.length_append] at hi; omega
      rw [List.getElem_append_right hx, List.take_append, List.take_of_length_le hx,
        ← List.append_assoc]
      refine shellsAfter_flatMap f l (L₀ ++ f x) (fun a ha s hs => ?_) _ hi'
      have := H (a + 1) (by simpa using ha) s (by simpa using hs)
      simpa [List.append_assoc] using this

variable [PartialOrder P]

/-- A **facet list** of the order complex of `S` with facets of `c` vertices: distinct chains in
`S` with `c` elements, covering every chain in `S`, in shelling order. -/
structure IsFacetList (S : Set P) (c : ℕ) (L : List (Finset P)) : Prop where
  nodup : L.Nodup
  isChain : ∀ σ ∈ L, IsChain (· ≤ ·) (σ : Set P)
  subset : ∀ σ ∈ L, (σ : Set P) ⊆ S
  card : ∀ σ ∈ L, σ.card = c
  cover : ∀ τ : Finset P, IsChain (· ≤ ·) (τ : Set P) → (τ : Set P) ⊆ S → ∃ σ ∈ L, τ ⊆ σ
  shell : IsShellingList c L

/-- The empty set has the facet list `[∅]`, with no vertices. -/
lemma isFacetList_empty : IsFacetList (∅ : Set P) 0 [∅] where
  nodup := by simp
  isChain := by simp
  subset := by simp
  card := by simp
  cover τ _ hτ := ⟨∅, by simp, fun x hx => (hτ (by exact_mod_cast hx)).elim⟩
  shell := isShellingList_singleton 0 ∅

namespace IsFacetList

variable {S : Set P} {c : ℕ} {L : List (Finset P)}

omit [PartialOrder P] in
/-- A chain of `P` inside `S`, as a face of the order complex of the subtype. -/
def toSub (S : Set P) [DecidablePred (· ∈ S)] (σ : Finset P) : Finset S := σ.subtype (· ∈ S)

omit [DecidableEq P] [PartialOrder P] in
lemma map_toSub (S : Set P) [DecidablePred (· ∈ S)] {σ : Finset P} (h : (σ : Set P) ⊆ S) :
    (toSub S σ).map (Function.Embedding.subtype _) = σ := by
  ext x
  simp only [toSub, mem_map, mem_subtype, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, h hx⟩, hx, rfl⟩⟩

omit [DecidableEq P] [PartialOrder P] in
lemma card_toSub (S : Set P) [DecidablePred (· ∈ S)] {σ : Finset P} (h : (σ : Set P) ⊆ S) :
    (toSub S σ).card = σ.card := by
  rw [← card_map (Function.Embedding.subtype _), map_toSub S h]

omit [PartialOrder P] in
lemma toSub_inter (S : Set P) [DecidablePred (· ∈ S)] (σ τ : Finset P) :
    toSub S (σ ∩ τ) = toSub S σ ∩ toSub S τ := by
  ext; simp [toSub]

omit [DecidableEq P] in
lemma mem_orderComplex_toSub (S : Set P) [DecidablePred (· ∈ S)] {σ : Finset P}
    (hσ : σ.Nonempty) (hc : IsChain (· ≤ ·) (σ : Set P)) (h : (σ : Set P) ⊆ S) :
    toSub S σ ∈ (orderComplex S).toPreAbstractSimplicialComplex := by
  rw [mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hσ
    exact ⟨⟨x, h hx⟩, by simpa [toSub] using hx⟩
  · intro a ha b hb hab
    have ha' : (a : P) ∈ σ := by simpa [toSub] using ha
    have hb' : (b : P) ∈ σ := by simpa [toSub] using hb
    exact hc ha' hb' (fun e => hab (Subtype.ext e))

/-- **A facet list is a shelling** of the order complex of the subtype `S`. -/
theorem isShelling [DecidablePred (· ∈ S)] {d : ℕ} (h : IsFacetList S (d + 1) L) :
    IsShelling (orderComplex S).toPreAbstractSimplicialComplex d
      (fun j : Fin L.length => toSub S L[(j : ℕ)]) := by
  refine ⟨fun i j hij => ?_, fun j => ⟨?_, ?_⟩, fun σ hσ => ?_, fun i j hij => ?_⟩
  · have e := congrArg (Finset.map (Function.Embedding.subtype (· ∈ S))) hij
    simp only at e
    rw [map_toSub S (h.subset _ (List.getElem_mem i.2)),
      map_toSub S (h.subset _ (List.getElem_mem j.2))] at e
    exact Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 e)
  · have hc := h.card _ (List.getElem_mem (l := L) j.2)
    exact mem_orderComplex_toSub S (Finset.card_pos.1 (by rw [hc]; omega))
      (h.isChain _ (List.getElem_mem _)) (h.subset _ (List.getElem_mem _))
  · rw [card_toSub S (h.subset _ (List.getElem_mem _)), h.card _ (List.getElem_mem _)]
  · rw [mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hσ
    set τ := σ.map (Function.Embedding.subtype (· ∈ S))
    have hτc : IsChain (· ≤ ·) (τ : Set P) := by
      intro a ha b hb hab
      simp only [τ, coe_map, Set.mem_image, Function.Embedding.coe_subtype] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact hσ.2 ha hb (fun e => hab (by rw [e]))
    have hτS : (τ : Set P) ⊆ S := by
      intro a ha
      simp only [τ, coe_map, Set.mem_image, Function.Embedding.coe_subtype] at ha
      obtain ⟨a, -, rfl⟩ := ha
      exact a.2
    obtain ⟨ρ, hρ, hτρ⟩ := h.cover τ hτc hτS
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hρ
    refine ⟨⟨j, hj⟩, fun x hx => ?_⟩
    have : (x : P) ∈ τ := mem_map_of_mem _ hx
    simpa [toSub] using hτρ this
  · obtain ⟨ρ, hρ, hsub, hcard⟩ := h.shell j j.2 L[(i : ℕ)] (List.mem_take_iff_getElem.2 ⟨i, by
      simp; omega, by simp⟩)
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 hρ
    have hk' : k < (j : ℕ) := (lt_min_iff.1 hk).1
    refine ⟨⟨k, by omega⟩, Fin.lt_def.2 hk', ?_, ?_⟩
    · rw [← toSub_inter, ← toSub_inter]
      intro x hx
      simp only [toSub, mem_subtype] at hx ⊢
      exact hsub hx
    · rw [← toSub_inter, card_toSub S (fun x hx => h.subset _ (List.getElem_mem _)
        (mem_of_mem_inter_right hx))]
      exact (by omega : (L[k] ∩ L[(j : ℕ)]).card = d)

/-- **A facet list is pure**: every face of the order complex of `S` lies in a face with `d + 1`
vertices. -/
theorem isPure [DecidablePred (· ∈ S)] {d : ℕ} (h : IsFacetList S (d + 1) L) :
    IsPure (orderComplex S).toPreAbstractSimplicialComplex d := by
  refine PreAbstractSimplicialComplex.isPure_iff.2 fun σ hσ => ?_
  obtain ⟨-, -, hcov, -⟩ := h.isShelling
  obtain ⟨j, hj⟩ := hcov σ hσ
  exact ⟨toSub S L[(j : ℕ)], (h.isShelling.2.1 j).1, hj, (h.isShelling.2.1 j).2⟩

/-- **A facet list gives a shellable pure complex.** -/
theorem isShellable {d : ℕ} (h : IsFacetList S (d + 1) L) :
    IsPure (orderComplex S).toPreAbstractSimplicialComplex d ∧
      IsShellable (orderComplex S).toPreAbstractSimplicialComplex d := by
  classical
  exact ⟨h.isPure, ⟨_, _, h.isShelling⟩⟩

/-- Facets have exactly `c` vertices and every chain in `S` has at most `c`. -/
lemma card_le (h : IsFacetList S c L) {τ : Finset P} (hτ : IsChain (· ≤ ·) (τ : Set P))
    (hτS : (τ : Set P) ⊆ S) : τ.card ≤ c := by
  obtain ⟨σ, hσ, hτσ⟩ := h.cover τ hτ hτS
  exact (h.card σ hσ) ▸ card_le_card hτσ

/-- The list of a facet list is nonempty (it covers the empty chain). -/
lemma ne_nil (h : IsFacetList S c L) : L ≠ [] := by
  obtain ⟨σ, hσ, -⟩ := h.cover ∅ (by simp) (by simp)
  rintro rfl
  simp at hσ

variable {Q : Type*} [PartialOrder Q] [DecidableEq Q]

/-- **Transport along an order isomorphism.** -/
theorem map_orderIso (h : IsFacetList S c L) (e : P ≃o Q) :
    IsFacetList (e '' S) c (L.map (Finset.map e.toEquiv.toEmbedding)) := by
  have hmap (σ τ : Finset P) : σ.map e.toEquiv.toEmbedding ∩ τ.map e.toEquiv.toEmbedding =
      (σ ∩ τ).map e.toEquiv.toEmbedding := (map_inter _ _).symm
  refine ⟨h.nodup.map (map_injective _), ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [coe_map]
    exact e.monotone.isChain_image (h.isChain σ₀ hσ₀)
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [coe_map]
    exact Set.image_mono (h.subset σ₀ hσ₀)
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [card_map]
    exact h.card σ₀ hσ₀
  · intro τ hτ hτS
    obtain ⟨σ, hσ, hsub⟩ := h.cover (τ.map e.symm.toEquiv.toEmbedding)
      (by rw [coe_map]; exact e.symm.monotone.isChain_image hτ)
      (by
        rw [coe_map]
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hτS hy
        simpa using hx)
    refine ⟨σ.map e.toEquiv.toEmbedding, List.mem_map_of_mem hσ, fun y hy => ?_⟩
    have := hsub (mem_map_of_mem e.symm.toEquiv.toEmbedding hy)
    rw [mem_map]
    exact ⟨_, this, by simp⟩
  · intro i hi τ hτ
    rw [List.length_map] at hi
    rw [← List.map_take] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨ρ, hρ, hsub, hcard⟩ := h.shell i hi τ₀ hτ₀
    refine ⟨ρ.map e.toEquiv.toEmbedding, List.mem_map_of_mem hρ, ?_, ?_⟩
    · rw [List.getElem_map, hmap, hmap]
      exact map_subset_map.2 hsub
    · rw [List.getElem_map, hmap, card_map]
      exact hcard

omit [DecidableEq Q] in
/-- **The cone on a facet list**: adding `x₀` to every facet of a facet list of `Ioi x₀` gives a
facet list of `Ici x₀`, with one vertex more. -/
theorem cone {x₀ : P} (h : IsFacetList (Set.Ioi x₀) c L) :
    IsFacetList (Set.Ici x₀) (c + 1) (L.map (insert x₀)) := by
  have hx : ∀ σ ∈ L, x₀ ∉ σ := fun σ hσ hx => lt_irrefl x₀ (h.subset σ hσ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h.nodup.map_on fun σ hσ τ hτ e => ?_
    rw [← erase_insert (hx σ hσ), e, erase_insert (hx τ hτ)]
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [coe_insert]
    exact (h.isChain σ₀ hσ₀).insert fun b hb _ => Or.inl (h.subset σ₀ hσ₀ hb).le
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [coe_insert]
    exact Set.insert_subset le_rfl fun b hb => (h.subset σ₀ hσ₀ hb).le
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ
    rw [card_insert_of_notMem (hx σ₀ hσ₀), h.card σ₀ hσ₀]
  · intro τ hτ hτS
    obtain ⟨σ, hσ, hsub⟩ := h.cover (τ.erase x₀) (hτ.mono (by simp))
      fun b hb => lt_of_le_of_ne (hτS (mem_of_mem_erase hb)) (Ne.symm (ne_of_mem_erase hb))
    refine ⟨insert x₀ σ, List.mem_map_of_mem hσ, fun b hb => ?_⟩
    by_cases e : b = x₀
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hsub (mem_erase.2 ⟨e, hb⟩))
  · intro i hi τ hτ
    rw [List.length_map] at hi
    rw [← List.map_take] at hτ ⊢
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨ρ, hρ, hsub, hcard⟩ := h.shell i hi τ₀ hτ₀
    have hρx : x₀ ∉ ρ ∩ L[i] := fun hm =>
      hx _ (List.getElem_mem _) (mem_of_mem_inter_right hm)
    refine ⟨insert x₀ ρ, List.mem_map_of_mem hρ, ?_, ?_⟩
    · rw [List.getElem_map, ← insert_inter_distrib, ← insert_inter_distrib]
      exact insert_subset_insert _ hsub
    · rw [List.getElem_map, ← insert_inter_distrib, card_insert_of_notMem hρx, hcard]

end IsFacetList

end FCT.Geometry
